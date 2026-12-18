"""公開Leanモデルの条項・点数を登録版のローカル索引と比較する。"""

from collections import Counter, defaultdict
import csv
from datetime import date
from decimal import Decimal
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .draft_fee import DOCUMENT, EDITION, LOCAL, SHA256
from .fee_coverage import clause_paths, coverage_for, source_modules
from .procedure_master import ARCHIVE_SHA256, INDEX_COLUMNS, Record, load_registered

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = LOCAL / "inventory"


def load_lean() -> dict:
    return json.loads(subprocess.check_output(
        ["lake", "env", "lean", "tools/FeeLedger.lean"], cwd=ROOT, text=True,
    ))


def clause_coverage(index: dict, rules: list[dict]) -> dict:
    modules = source_modules(rules)
    represented = defaultdict(lambda: defaultdict(set))
    unclassified = []
    distinct_paths = set()
    for rule in rules:
        paths = clause_paths(rule)
        distinct_paths.update(paths)
        if not paths:
            unclassified.append(rule)
        for path in paths:
            if path[0] in {"primary", "notice"} and path[1][0].isupper():
                represented[path[1]][path[0]].add("/".join(path[2:]))
    rows = []
    by_part = defaultdict(Counter)
    for heading in index["rows"]:
        if heading["status"] != "listed":
            continue
        code, chapter = heading["code"], heading["chapter"]
        coverage = coverage_for(code, chapter, modules)
        status = {"source": "出典付き制約あり", "model": "旧来の計算モデルのみ",
                  "reference": "未着手", "new": "未着手"}[coverage.status]
        paths = represented.get(code, {}) if (chapter, code) in modules else {}
        modeled = sorted(paths.get("primary", ()))
        # 項・注の抽出に疑義が残る区分では分母を設定しない。
        indexed = heading.get("item_note_paths")
        counts = by_part[(chapter, heading.get("part"))]
        counts["total"] += 1
        counts["indexed"] += indexed is not None
        rows.append({
            "chapter": chapter, "division": code, "status": status, "module": coverage.module,
            "item_note_issues": heading.get("clause_issues", []),
            "primary_paths": modeled, "notice_paths": sorted(paths.get("notice", ())),
            "item_note_total": None if indexed is None else len(set(indexed)),
            "item_note_matched": None if indexed is None else len(set(indexed) & set(modeled)),
        })
    return {
        "division_counts": dict(Counter(row["status"] for row in rows)),
        "clause_paths_by_kind": dict(Counter(
            path[0] for path in sorted(distinct_paths)
        )),
        "divisions_with_item_note_total": sum(row["item_note_total"] is not None for row in rows),
        "item_note_totals_by_part": [{"chapter": chapter, "part": part, **counts}
                                     for (chapter, part), counts in by_part.items()],
        "divisions": rows,
        "paths_without_division": ["/".join(path) for path in sorted(distinct_paths)
                                   if path[0] == "clarification" or not path[1][0].isupper()],
        "unclassified": unclassified,
    }


# 登録全件版・基準日有効行で確認した加算の項番から本文の注番号へ。
_NOTE_NUMBERS = {
    "D206": {3: 1, 4: 2, 5: 3, 6: 4, 7: 5, 8: 6, 9: 10},
    "D215": {6: 1, 7: 2, 8: 7}, "D230": {3: 1}, "D235": {0: 1}, "D250": {7: 0},
    "D256": {4: 2}, "D261": {4: 0}, "D264": {1: 0},
    "D310": {5: 2}, "D325": {0: 1},
    "D207": {3: 1}, "D210": {3: 2}, "D211": {0: 3},
}


def primary_key(row: dict, kind: str) -> tuple[str, int, str]:
    """原行を保持し、点数に依存せず比較先だけを決める。"""
    division, number = row["区分"], int(row["項番"])
    if (division, number) == ("D295", 0):
        if kind == "base" and "内視鏡写真診断" in row["省略漢字名称"] and "他医" in row["省略漢字名称"]:
            return division, 3, "scopeGeneral"
        if kind == "note" and "超音波内視鏡" in row["省略漢字名称"]:
            return division, 1, "scopeGeneral"
    if kind == "note":
        if number == 0 and division in {"D306", "D308"}:
            labels = {"D306": {"粘膜点墨": 1, "狭帯域光": 2}, "D308": {"造影法": 1, "膵管鏡": 3}}
            for label, note in labels[division].items():
                if label in row["省略漢字名称"]:
                    return division, note, kind
        number = _NOTE_NUMBERS.get(division, {}).get(number, number)
    elif (division, number) == ("D241", 0):
        group = row["検査等実施判断グループ区分"]
        name = row["省略漢字名称"]
        if group == "14" and "筋電図検査" in name:
            return division, 1, kind
        if group == "18" and "その他" in name:
            return division, 2, kind
    elif (division, number) == ("D235", 0) and "他医描写" in row["省略漢字名称"]:
        return division, 2, "note"
    elif (division, number) == ("D238", 3) and "遠隔" in row["省略漢字名称"]:
        return division, 3, "note"
    elif (division, number) in {("D208", 5), ("D209", 3)}:
        # D208の同じ本体項番には通常の検査もある。
        name = row["省略漢字名称"]
        if "診断" in name and "他医" in name:
            return division, 0 if division == "D208" else 1, "note"
    return division, number, kind


# 同じ加算の別区分収載を参照する。元の区分での非収載は集計から消さない。
_SCOPE_SHARED = {
    ("D308", 2): ("D306", 1), ("D310", 3): ("D306", 1), ("D312", 0): ("D306", 1),
    ("D313", 1): ("D306", 1), ("D308", 4): ("D306", 2), ("D313", 2): ("D306", 2),
    ("D317", 0): ("D306", 2), ("D317-2", 0): ("D306", 2), ("D313", 4): ("D310", 2),
}


def compare_points(points: list[dict], master: list[dict]) -> dict:
    """比較単位は区分・項番・種別内の点数集合。コードや枝・検査種類の同一性は別途確認する。"""
    divisions = {row["division"] for row in points}
    lean_groups = defaultdict(list)
    master_groups = defaultdict(list)
    separate = defaultdict(list)
    for row in points:
        if row["kind"] in {"reference", "remote", "general"}:
            separate[f"lean_{row['kind']}"].append(row)
        else:
            lean_groups[row["division"], row["number"], row["kind"]].append(row)

    for row in master:
        if row["区分"] not in divisions or row["基準日に使用可能"] != "1":
            continue
        if row["準用元区分"]:
            separate["master_reference"].append(row)
            continue
        if row["点数識別"] != "3":
            separate["master_non_point"].append(row)
            continue
        if row["告示等識別区分1"] in {"7", "9"} or row["告示等識別区分2"] == "7":
            kind = "note"
        elif row["告示等識別区分1"] == "1" and row["告示等識別区分2"] == "1":
            kind = "base"
        else:
            separate["master_other"].append(row)
            continue
        master_groups[primary_key(row, kind)].append(row)

    rows = []
    counts = defaultdict(Counter)
    for key in sorted(lean_groups.keys() | master_groups.keys()):
        lean_rows, master_rows = lean_groups.get(key, []), master_groups.get(key, [])
        left = {Decimal(row["points"]) for row in lean_rows if row["points"] is not None}
        right = {Decimal(row["新又は現点数"]) for row in master_rows}
        if not lean_rows:
            status = "master_only"
        elif not master_rows:
            status = "lean_only"
        elif any(row["points"] is None for row in lean_rows):
            status = "unknown_points"
        elif left == right:
            status = "match"
        else:
            status = "mismatch"
        counts[key[2]][status] += 1
        rows.append({
            "division": key[0], "number": key[1], "kind": key[2], "status": status,
            "matched_points": [format(price.normalize(), "f") for price in sorted(left & right)],
            "lean_only_points": [format(price.normalize(), "f") for price in sorted(left - right)],
            "master_only_points": [format(price.normalize(), "f") for price in sorted(right - left)],
            "lean": lean_rows, "master": master_rows,
        })
    for row in rows:
        source = _SCOPE_SHARED.get((row["division"], row["number"]))
        if row["kind"] == "note" and row["status"] == "lean_only" and source:
            candidates = master_groups.get((*source, "note"), [])
            prices = {Decimal(r["新又は現点数"]) for r in candidates}
            row["shared_reference"] = {
                "division": source[0], "number": source[1],
                "matched": bool(prices) and all(r["points"] is not None for r in row["lean"])
                and prices == {Decimal(p) for p in row["lean_only_points"]},
            }
    return {"counts": {kind: dict(stat) for kind, stat in counts.items()},
            "separate_counts": {kind: len(group) for kind, group in separate.items()},
            "comparisons": rows, "separate": dict(separate)}


def nerve_step(points: list[dict], records: list[Record], day: date) -> dict:
    """D239注1の増分単価。独立の加算行を合成せず、本体項2のきざみ欄を別に比較。"""
    expected = {Decimal(r["points"]) for r in points
                if (r["division"], r["kind"], r["number"]) == ("D239", "note", 1)}
    steps = [r.step for r in records if r.division == "D239" and r.item == 2 and r.usable_on(day)]
    supported = all((flag, lower, upper, interval, handling) == (1, 1, 8, 1, 1)
                    for flag, lower, upper, interval, _, handling in steps)
    return {"steps": steps, "matched": bool(expected) and supported and
            expected == {Decimal(step[4]) for step in steps}}


def read_index(name: str) -> dict:
    return json.loads((INVENTORY / name).read_text(encoding="utf-8"))


def main() -> None:
    if INVENTORY.resolve() != INVENTORY:
        raise ValueError("入出力は tensuhyo/inventory 内に限ります。")
    index = read_index("fee-index.json")
    source = index["source"]
    if (source["id"], source["edition"], source["sha256"]) != (DOCUMENT, EDITION, SHA256):
        raise ValueError("本文索引が登録版と異なります。")
    master_source = read_index("master-coverage.json")
    if (master_source["as_of"] != "2026-10-22" or
            master_source["source"]["archive_sha256"] != ARCHIVE_SHA256):
        raise ValueError("診療行為マスター索引が対象の版・基準日と異なります。")
    with (INVENTORY / "master-index.tsv").open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if tuple(reader.fieldnames or ()) != INDEX_COLUMNS:
            raise ValueError("診療行為マスター索引の列が異なります。")
        master = list(reader)
    day = date.fromisoformat(master_source["as_of"]).strftime("%Y%m%d")
    if any(row["基準日に使用可能"] != str(int(row["変更年月日"] <= day <= row["廃止年月日"]))
           for row in master):
        raise ValueError("診療行為マスター索引の使用可否が基準日と異なります。")
    lean = load_lean()
    clauses = clause_coverage(index, lean["rules"])
    prices = compare_points(lean["points"], master)
    prices["nerve_step"] = nerve_step(lean["points"], load_registered(), date.fromisoformat(master_source["as_of"]))
    report = {"fee_source": source, "master_source": master_source["source"],
              "as_of": master_source["as_of"], "clauses": clauses, "points": prices}
    path = INVENTORY / "clause-ledger.json"
    with TemporaryDirectory(dir=INVENTORY) as directory:
        temporary = Path(directory) / path.name
        temporary.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        temporary.replace(path)
    print(path)
    print(clauses["division_counts"], clauses["clause_paths_by_kind"])
    print(f"項・注の分母を取得できる区分 {clauses['divisions_with_item_note_total']} / {len(clauses['divisions'])}")
    print(prices["counts"], prices["separate_counts"])


if __name__ == "__main__":
    main()
