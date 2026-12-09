"""工程3a-5nの通則8の4組を、登録表とLeanの方式群から再判定する。"""

from hashlib import sha256
from itertools import combinations
import json
import subprocess
from unicodedata import normalize

from .fee_inventory import write_local
from .fee_ledger import read_index
from .pdf_sources import LOCAL, NOTICE_PDF, NOTICE_SOURCE, PRIMARY_SOURCE, R08_AS_OF
from .specimen_reclassification import DIFFERENCE, UNMODELED, review_position
from .specimen_supplement import BASELINE, DIRECT, VERSION, relation_rows, table_rows

TABLE = "exclusion_simultaneous"
FIELDS = ("codes", "unit", "limit", "direction", "special")
CLAUSE = "notice/ch2-part3/general/8"
EXPECTED = {("D003", 0, 2), ("D001", 0, 1), ("D001", 0, 2), ("D001", 1, 2)}


def target_rows(previous):
    return [
        row for row in previous["rows"][TABLE]
        if row["classification"] == UNMODELED
        and row.get("supplementary_review", {}).get("original_review", {}).get("clauses") == [CLAUSE]
    ]


def endpoint_kind(endpoint):
    division, item = endpoint["division"], endpoint["item"]
    if division == "D003" and item in (5, 7):
        return "D003", {5: 0, 7: 2}[item]
    name = normalize("NFKC", endpoint["name"])
    if division == "D008" and endpoint["reference_division"] == "D008":
        for mode, (suffix, expected_item) in enumerate((("定性", 1), ("半定量", 19), ("定量", 19))):
            if name == f"HCG{suffix}(尿)" and item == expected_item:
                return "D001", mode
    raise ValueError("3a-5nで確認した方式・準用範囲に対応しません")


def pair_kind(row):
    review = row["supplementary_review"]
    if review["original_review"]["status"] != DIRECT or not review["applicable_checks"]:
        raise ValueError("通則8の原本・公開チェックの確認がありません")
    (left, first), (right, second) = map(endpoint_kind, review["master"])
    if left != right or first == second:
        raise ValueError("確認済みの同一区分の異方式に対応しません")
    return (left, *sorted((first, second)))


def table_evidence(row, snapshot):
    matches = relation_rows(TABLE, row, snapshot, baseline=True)
    code_orders = {tuple(m["row"]["fields"][i] for i in (1, 3)) for m in matches}
    if (row["unit"] != TABLE or row["direction"] != "3" or row["special"] is not False
            or row["limit"] is not None or len(matches) != 2
            or {m["row"]["line"] for m in matches} != set(review_position(row))
            or code_orders != {tuple(row["codes"]), tuple(reversed(row["codes"]))}
            or any(m["attributes"] != ["3", "0"] or not m["effective"] for m in matches)):
        raise ValueError("表3の行位置・有効期間・方向・特例が対応しません")
    if matches != row["supplementary_review"]["lineage"]["old"]:
        raise ValueError("表3の再抽出行が工程3a-5nの原行と異なります")
    return matches


def create_inputs(previous, snapshot, lean_projection):
    if previous["as_of"] != R08_AS_OF or previous["table_source"]["table_published_on"] != BASELINE:
        raise ValueError("工程3a-5nの基準日・電子点数表の版が異なります")
    targets = target_rows(previous)
    if len(targets) != len(EXPECTED) or {pair_kind(r) for r in targets} != EXPECTED:
        raise ValueError("工程3a-5nの通則8の固定4組が異なります")
    lean_pairs = {(division, *pair) for division, modes in lean_projection
                  for pair in combinations(sorted(set(modes)), 2)}
    if lean_pairs != EXPECTED:
        raise ValueError("Leanの確認済み方式群の射影が異なります")
    findings = []
    for row in targets:
        source = row["supplementary_review"]
        findings.append({
            **{key: row[key] for key in FIELDS}, "position": review_position(row),
            "pair": list(pair_kind(row)), "table_number": 3,
            "table_rows": table_evidence(row, snapshot),
            "original_review": source["original_review"],
            "provider_cases": source["applicable_checks"],
            "provider_reviews": source["check_reviews"],
            "master": source["master"],
            "lean_unit": "同一検体かつ併施を確認した群",
            "lean_theorem": ("fecal_pair_excludes_both" if pair_kind(row)[0] == "D003"
                             else "urine_hcg_pair_excludes_both"),
            "unit_confirmed": False,
        })
    return {**{key: previous[key] for key in VERSION}, "findings": {TABLE: findings},
            "lean_projection": lean_projection, "primary_source": PRIMARY_SOURCE,
            "notice_source": NOTICE_SOURCE}


def reclassify(previous, reviewed):
    if any(previous[key] != reviewed[key] for key in VERSION):
        raise ValueError("基準日又は登録版が異なります")
    targets = {tuple(review_position(row)): row for row in target_rows(previous)}
    findings = reviewed["findings"][TABLE]
    if len(findings) != len(EXPECTED) or len(targets) != len(EXPECTED):
        raise ValueError("再判定の固定分母が異なります")
    selected = {}
    for finding in findings:
        position = tuple(finding["position"])
        row = targets.pop(position, None)
        if (row is None or any(row[key] != finding[key] for key in FIELDS)
                or list(pair_kind(row)) != finding["pair"] or finding["unit_confirmed"] is not False):
            raise ValueError("再判定の行位置・表属性・方式が対応しません")
        selected[position] = finding
    rows = {**previous["rows"], TABLE: [
        remap(row, selected) for row in previous["rows"][TABLE]
    ]}
    before = previous["after"]
    after = {table: dict(counts) for table, counts in before.items()}
    if after[TABLE].get(UNMODELED) != len(findings):
        raise ValueError("工程3a-5nの集計と明細が異なります")
    after[TABLE].pop(UNMODELED)
    after[TABLE][DIFFERENCE] = after[TABLE].get(DIFFERENCE, 0) + len(findings)
    # 残る情報不足と出典・来歴は工程3a-5nから引き継ぐ。
    return {**previous, "rows": rows, "before": before, "after": after,
            "delta": {table: ({UNMODELED: -len(findings), DIFFERENCE: len(findings)}
                              if table == TABLE else {}) for table in before}}


def remap(row, selected):
    if row["classification"] != UNMODELED:
        return row
    finding = selected.get(tuple(review_position(row)))
    if finding is None:
        return row
    return {**row, "classification": DIFFERENCE, "previous_classification": UNMODELED,
            "previous_reason": row["reason"], "general8_review": finding,
            "reason": "確認済み群では両採用を排除する。同時・同一検体の併施・同日の単位対応は未確定。"}


def run_review():
    previous = read_index("3a-5n-reclassification.json")
    for path, source in (
        (LOCAL / "mhlw/r08/ika-primary.pdf", PRIMARY_SOURCE), (NOTICE_PDF, NOTICE_SOURCE)
    ):
        if sha256(path.read_bytes()).hexdigest() != source["sha256"]:
            raise ValueError(f"通則8の確認に使った登録PDFと異なります: {path.name}")
    targets = target_rows(previous)
    codes = {code for row in targets for code in row["codes"]}
    snapshot = table_rows(LOCAL, BASELINE, [TABLE], codes)
    lean = subprocess.run(["lake", "env", "lean", "tools/SpecimenGeneral8Projection.lean"],
                          check=True, capture_output=True, text=True)
    reviewed = create_inputs(previous, snapshot, json.loads(lean.stdout))
    report = reclassify(previous, reviewed)
    print(write_local(reviewed, name="3a-5o-source-inputs.json"))
    print(write_local(report, name="3a-5o-reclassification.json"))
    print(json.dumps(report["after"], ensure_ascii=False, indent=2))
