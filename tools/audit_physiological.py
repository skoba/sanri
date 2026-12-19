"""第3節の基準日照合。公開するのは比較規則だけで、結果はローカルに置く。"""

from collections import Counter, defaultdict
from dataclasses import asdict
import json
from itertools import combinations, product

from .audit_specimen import DAY, code_kind, registered_snapshot, table_rows
from .fee_ledger import load_lean, primary_key, read_index
from .r08_inventory import compact, notice_spans
from .pdf_sources import LOCAL, PRIMARY_SOURCE, NOTICE_SOURCE, NOTICE_PDF
from .local_pdf import verified_pdf_pages
from .procedure_master import load_registered, require, _write

OUT = LOCAL / "audits" / "physiological"
UNKNOWN = "範囲内未判定"
OUTSIDE = "範囲外"
DIFF = "表現の差"
MATCH = "一致"

# 登録版の同一区分・項/注・定額内でのみ使う検査種類の識別語。
# 告示194–197、202–203、205–206頁。枝番号は選択した単価行に保持する。
TYPES = {
    "D201": "コンプライアンス:compliance 気道抵抗:airwayResistance 肺粘性:pulmonaryViscousResistance 吸気分布:singleBreathDistribution",
    "D203": "死腔:deadSpace シャント:pulmonaryShunt",
    "D206": "卵円孔:foramenOrDefect 欠損孔:foramenOrDefect 伝導機能:conduction 期外刺激:prematureStimulation ヒス束:hisBundle ペーシング:pacing 冠攣縮:coronarySpasmDrugLoad",
    "D207": "体液量:bodyFluidVolume 細胞外液:extracellularFluidVolume 血流量測定:bloodFlow 皮弁:flapBloodFlow 皮膚灌流:skinPerfusionPressure 循環血流量:dyeCirculatingFlow インジケーター:indicatorSkinTemperature 心拍出:cardiacOutput 循環時間:circulationTime 循環血液量:circulatingBloodVolume 脳循環:dyeCerebralCirculation",
    "D208": "ＶＣＧ:vectorEcg 体表ヒス:surfaceHisEcg",
    "D210-2": "体表面:bodySurfaceEcg 心外膜:epicardialExcitationMap",
    "D211": "トレッドミル:treadmillCardiopulmonary サイクル:cycleCardiopulmonary",
    "D215": "胎児心音:fetalDoppler 末梢血管血行:peripheralDoppler",
    "D244": "標準純音:pure 自記:automatic 標準語音:speech ききとり:listening 内耳:inner 耳鳴:tinnitus",
    "D258-3": "黄斑:macular 全視野:fullField",
    "D285": "（簡易）:screening （その他）:otherEasy",
    "D287": "ＧＨ:gh ＴＳＨ:tsh ＰＲＬ:prl ＡＣＴＨ:acth 鉱質:mineral 糖質:glucocorticoid",
    "D288": "耐糖能:detailed グルカゴン:glucagon",
    "D289": "胃液:gastric 胆道:bile",
}


def section(r):
    if not r or not r.division:
        return "所属不明"
    d = r.division[:4]
    if "D200" <= d <= "D325":
        return "第3節"
    if "D000" <= d <= "D027":
        return "第1節"
    if "D400" <= d <= "D419":
        return "第4節"
    return "他節" if r.alpha == "D" else "他部"


def identify(r, points):
    if r.in_out == "1":
        return None, "入院のみ"
    if r.point_kind != "3":
        return None, "非単価"
    if r.ref_division:
        return None, "準用の由来"
    if not code_kind(r):
        return None, "種類・方式・単位"
    key = primary_key({"区分": r.division, "項番": r.item, "省略漢字名称": r.name,
                       "検査等実施判断グループ区分": str(r.judgment_group)}, code_kind(r))
    choices = [p for p in points[key] if p["points"] == r.points]
    if len(choices) == 1:
        return choices[0], "構造・点数"
    if not choices:
        return None, "情報不足"
    items = set()
    for pair in TYPES.get(r.division, "").split():
        term, item = pair.split(":")
        if (r.name.startswith(term) if term == "血流量測定" else term in r.name):
            items.add(item)
    hits = [p for p in choices if p["item"] in items]
    return (hits[0], "種類確認") if len(hits) == 1 else (None, "種類・方式・単位")


def cap(p):
    return 2 if p["item"] == "gh" else 1


def attributes(r, p, records):
    # 比較しない欄も原値を master に保存。年齢は通則の通常本体だけ。
    d = p["division"]
    result = dict.fromkeys(["age", "facility", "count", "handling", "bundle"], UNKNOWN)
    result["outpatient"] = MATCH if r.in_out in ("0", "2") else UNKNOWN
    if p["kind"] == "base" and d not in {
        "D205", "D206", "D220", "D222", "D222-2", "D228", "D229", "D238",
        "D241", "D261", "D294", "D296-3", "D325",
    }:
        expected = [("00", "AA", 100), ("AA", "03", 70)]
        if d[:4] <= "D242" or d in {"D306", "D308", "D310", "D312", "D313", "D317"}:
            expected.append(("03", "06", 40))
        actual = []
        for lo, hi, code in r.age_additions:
            if code:
                target = records.get(str(code))
                if target and target.point_kind == "5":
                    actual.append((lo, hi, target.points))
                else:
                    actual.append(None)
        if expected == actual:
            result["age"] = MATCH
    if d == "D258-3" and any(r.facility_codes):
        result["facility"] = "施設指定あり（注、203頁。適合・届出は別）"
    if d in WALK and any(r.facility_codes):
        result["facility"] = "施設指定あり（注1、196頁。適合・届出は別）"
    if d in WALK and r.max_count == 4:
        result["count"] = "数字のみ一致（共有年枠とは別）"
    if d in WALK or d == "D287":
        result["handling"] = "確認" if r.max_count_handling == "0" else "上限による算定"
    if d == "D287":
        if r.max_count == cap(p):
            result["count"] = "上限数一致（通知(1)、436頁）"
    return result


WALK = ("D211-3", "D211-4")
DAY_RULE = "primary/D285/note/unnumbered/1"
MONTH_RULE = "notice/D287/paragraph/1"
INCLUDE_RULE = "primary/D211/note/2"
SERIES_RULE = "notice/D211/paragraph/1"


def assess(table, row, points):
    """各比較は全端点が直接対応し、特例がない場合に限る。"""
    if not all(points) or row["special"]:
        return UNKNOWN, (), "端点未対応又は特例条件未確定"
    ds = [p["division"] for p in points]
    if table == "frequency" and ds[0] in WALK and row["unit"] == "147" and row["limit"] == 4:
        refs = tuple(f"notice/{d}/paragraph/1" for d in WALK if d == ds[0] or d == "D211-4")
        return DIFF, refs, "コード単位の12月と両試験共有の年枠。期間の同値も未確認"
    if (table == "inclusion" and ds[0] in WALK and row["unit"] == "1"
            and (ds[1] == "D200" or "D220" <= ds[1] <= "D223-2")
            and all(p["kind"] == "base" for p in points)):
        return MATCH, (f"primary/{ds[0]}/note/2",), "同日、歩行試験に帰属する検査・監視の別算定なし"
    if table == "exclusion_day" and ds == ["D285", "D285"] and row["direction"] == "3":
        return DIFF, (DAY_RULE,), "同日二種類の排他。主たる検査の指定は表にない"
    if table == "frequency" and ds == ["D287"] and row["unit"] == "131" and row["limit"] == cap(points[0]):
        return MATCH, (MONTH_RULE,), "一患者・一施設・同枝一コード・一連確定後の暦月回数のみ"
    if (table == "inclusion" and ds[0] == "D211" and ds[1] in {"D200", "D208"}
            and all(p["kind"] == "base" for p in points) and row["unit"] == "1"):
        return MATCH, (INCLUDE_RULE, SERIES_RULE), "同一患者・同日・負荷の一環で子の別算定なし"
    return UNKNOWN, (), "発動条項又は時間・採否の対応未確認"


def december(snapshot, lines):
    """10月の関係に使用した原行について、変更区分以外（期間込み）の存続を調べる。"""
    import csv
    import hashlib
    import io
    import zipfile
    from datetime import date
    from .audit_residual_urine import FILES, validate_row, active

    data = (LOCAL / "ika/2026-12-01/tensuhyo_02.zip").read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "5b17c4654b3d3b61239e431b5ed03b6b850a61a2f0f8cfa0ba67684e83e2f5aa", "12月版が異なる")
    result = {}
    with zipfile.ZipFile(io.BytesIO(data), metadata_encoding="cp932") as archive:
        for table, selected in lines.items():
            name, width = FILES[table]
            member, = [x for x in archive.namelist() if x.split("/")[-1] == name]
            pending = defaultdict(list)
            for e in snapshot["evidence"][table]:
                if e["line"] in selected:
                    pending[tuple(e["fields"][1:])].append(e["line"])
            for row in csv.reader(io.StringIO(archive.read(member).decode("cp932")), strict=True):
                require(len(row) == width, "12月版列数")
                validate_row(table, row)
                key = tuple(row[1:])
                if pending.get(key) and active(row, date(2026, 12, 1)):
                    pending[key].pop()
            result[table] = dict(total=len(selected), unresolved=sorted(i for v in pending.values() for i in v))
    return result


def save(name, value):
    _write(OUT / name, json.dumps(value, ensure_ascii=False, indent=2, default=str) + "\n")


def reverse(ledger, index, confirmed, notice):
    # 取りこぼしを避けるため規則ID全体を残す。区分だけのヒットは対応と数えない。
    from .fee_coverage import clause_paths
    modules = {r["module"] for r in ledger["rules"] if any(
        "D200" <= path[1][:4] <= "D325" for path in clause_paths(r))}
    raw = notice_spans(notice, read_index("notice-index.json"), "paragraph")
    paragraphs = {(d, str(n)): body for (d, n), body in raw.items()}
    terms = {"併施": ("併せ", "同時", "併用", "併算定", "同一日"),
             "選択": ("主たる", "いずれか"), "期間": ("月", "年", "一連", "回に限"),
             "包括": ("含まれる", "含む", "別に算定", "別途算定")}
    rows = {}
    for r in ledger["rules"]:
        if r["module"] not in modules:
            continue
        entry = rows.setdefault(r["id"], dict(locations=[], candidates={}, reviewed=confirmed[r["id"]]))
        if r["location"] not in entry["locations"]:
            entry["locations"].append(r["location"])
        for kind, d, *tail in clause_paths(r):
            if kind == "notice" and tail[0] == "paragraph":
                for start, end, text in paragraphs.get((d, tail[1]), []):
                    hits = [k for k, words in terms.items() if any(w in text for w in words)]
                    if hits:
                        entry.setdefault("notice_candidates", {})["/".join((d, tail[1]))] = (
                            start, end, hits)
            if d in index:
                entry["candidates"][d] = index[d]
    return rows


def reverse_cases(mapped, tables):
    """表の有無に依存せず、確認した条項から期待する端点を生成する。"""
    base = defaultdict(list)
    for code, p in mapped.items():
        if p["kind"] == "base":
            base[p["division"]].append(code)
    children = base["D200"] + base["D208"]
    monitors = [c for d, codes in base.items() if "D220" <= d <= "D223-2" for c in codes]
    searches = [
        (DAY_RULE, "exclusion_day", combinations(sorted(base["D285"]), 2)),
        (MONTH_RULE, "frequency", product(base["D287"])),
        (INCLUDE_RULE, "inclusion", product(base["D211"], children)),
        (SERIES_RULE, "inclusion", product(base["D211"], children)),
        ("notice/D211-2/paragraph/2", "inclusion", product(base["D211-2"], children)),
    ]
    for d in WALK:
        searches.append((f"primary/{d}/note/2", "inclusion", product(base[d], base["D200"] + monitors)))
        searches.append((f"notice/{d}/paragraph/1", "frequency", product(base[d])))
    hits = defaultdict(list)
    for table in ("exclusion_day", "frequency", "inclusion"):
        for i, row in enumerate(tables[table], 1):
            if all(c in mapped for c in row["codes"]):
                hits[table, tuple(row["codes"])].append(i)
    result = []
    for ref, table, pairs in searches:
        for pair in pairs:
            found = hits[table, pair]
            result.append(dict(clause=ref, codes=pair, table=table, lines=found,
                               status="判定は行別報告参照" if found else UNKNOWN,
                               reason="" if found else "一連への帰属・収載意図を表から確定できない"))
    return result


def main():
    records = {r.code: r for r in load_registered() if r.usable_on(DAY)}
    bio = {c: r for c, r in records.items() if section(r) == "第3節"}
    ledger = load_lean()
    points = defaultdict(list)
    for p in ledger["points"]:
        points[p["division"], p["number"], p["kind"]].append(p)
    pages = verified_pdf_pages(LOCAL / "mhlw/r08/ika-primary.pdf", PRIMARY_SOURCE["sha256"])
    notice = verified_pdf_pages(NOTICE_PDF, NOTICE_SOURCE["sha256"])
    require("主たるもの1種類" in compact(pages[205]) and "D211" in compact(pages[195])
            and "月2回" in compact(notice[435]) and "D200" in compact(notice[406]), "原本の位置が異なる")
    require(all((r.chapter, r.part) == (2, 3) for r in bio.values()), "第3部以外の区分")
    mapped = {}
    report = {}
    stats = defaultdict(Counter)
    for c, r in bio.items():
        p, method = identify(r, points)
        stats["mapping"][method] += 1
        report[c] = dict(master=asdict(r), method=method, point=p)
        if p:
            mapped[c] = p
            report[c]["attributes"] = attributes(r, p, records)
            for field, label in report[c]["attributes"].items():
                stats[field][label] += 1
            stats["master_count"][f"{r.max_count}/{r.max_count_handling}"] += 1
            stats["master_group"][r.bundle_group] += 1
            stats["master_facility"][bool(any(r.facility_codes))] += 1
            stats["master_in_out"][r.in_out] += 1

    # 番号を使って区分を決めず、対応済み集合に制限して群の外延を比較。
    endocrine = {c for c, p in mapped.items() if p["division"] == "D287"}
    group = {c for c in mapped if bio[c].bundle_group == 8}
    for c in mapped:
        label = UNKNOWN
        if endocrine == group and endocrine:
            label = "月合計対象群と同じ" if c in endocrine else "月合計対象群外"
        report[c]["attributes"]["bundle"] = label
    stats["bundle"] = Counter(report[c]["attributes"]["bundle"] for c in mapped)
    snapshot = registered_snapshot(set(bio))
    tables, used = table_rows(snapshot, set(bio))
    lines = defaultdict(set)
    lines["inclusion"] = used
    for row in tables.pop("auxiliary"):
        entry = row["rows"][0]
        lines["auxiliary"].add(entry["line"])
        report[row["codes"][0]]["auxiliary"] = entry
    save("mapping.json", report)
    ids = defaultdict(set)
    for r in ledger["rules"]:
        ids[r["id"]].add(r["location"])
    index = defaultdict(Counter)
    confirmed = defaultdict(list)
    scope = {c: section(r) for c, r in records.items()}
    endpoints = set()
    for table, rows in tables.items():
        output = []
        stats[table] = Counter()
        for i, row in enumerate(rows, 1):
            codes = row["codes"]
            endpoints.update(codes)
            if table == "inclusion":
                lines["auxiliary"].add(row["auxiliary_line"])
            else:
                lines[table].update(e["line"] for e in row["rows"])
            peer = next((scope.get(c, "所属不明") for c in codes if c not in bio), "節内")
            for d in {bio[c].division for c in codes if c in bio}:
                index[d][table] += 1
            if any(c in records and records[c].in_out == "1" for c in codes):
                label, refs, reason = OUTSIDE, (), "マスター第13欄入院のみ"
                if any(c in bio and bio[c].division == "D291-3" for c in codes):
                    refs = ("notice/D291-3/paragraph/1",)
            else:
                label, refs, reason = assess(table, row, [mapped.get(c) for c in codes])
            for ref in refs:
                require(ids[ref], f"台帳に条項なし {ref}")
                confirmed[ref].append([table, i])
            stats[table][label] += 1
            detail = (row.get("unit"), row.get("limit"), row.get("direction"), row["special"])
            stats[table + "/unit-limit-direction-special"][str(detail)] += 1
            stats[table + "/" + peer][label] += 1
            output.append(json.dumps(dict(row, peer=peer, label=label, reason=reason,
                                          clauses={ref: sorted(ids[ref]) for ref in refs}),
                                     ensure_ascii=False, separators=(",", ":")) + "\n")
        _write(OUT / (table + ".jsonl"), "".join(output))
    save("endpoints.json", {c: [r.division, r.in_out] for c, r in records.items()
                            if c in endpoints})
    save("december.json", december(snapshot, lines))
    save("reverse-cases.json", reverse_cases(mapped, tables))
    save("reverse.json", reverse(ledger, index, confirmed, notice))
    save("summary.json", stats)
    print(OUT / "summary.json")


if __name__ == "__main__":
    main()
