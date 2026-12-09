"""工程3a-5h〜3a-5m。登録版の監査結果に原本レビューを重ねる。"""

from collections import Counter
from functools import partial

UNKNOWN = "情報不足で判定できない"
DIFFERENCE = "表現の差"
OUTSIDE = "範囲外"

TABLES = ("exclusion_day", "exclusion_month", "exclusion_simultaneous", "exclusion_week",
          "frequency", "inclusion")


def item(entry):
    point = (entry or {}).get("lean")
    return (point["division"], point["item"].rsplit(".", 1)[-1]) if point else None


def evidence(clauses, pages, definition, reason, classification=DIFFERENCE, path=None):
    return dict(classification=classification, clauses=clauses.split(), pdf_pages=pages,
                lean_definition=definition, reason=reason, daily_path=path)


def simultaneous(row, keys):
    if row["direction"] != "3" or row["special"]:
        return None
    if keys == {("D002", "microscopy"), ("D002-2", "flow")}:
        return evidence(
            "notice/D002/paragraph/5 notice/D002-2/paragraph/2", {"notice": [333]},
            "SpecimenCrossDivision.sedimentMethodGroup",
            "併施と確認した鏡検・フローの主検査を選択する。同時だけから併施範囲は決まらない",
            path="SpecimenRawDay の尿沈渣経路")
    csf = {("D004", tag) for tag in ("phosphoTau", "amyloidRatio", "phosphoTauAmyloidRatio")}
    if len(keys) == 2 and keys <= csf:
        return evidence(
            "notice/D004/paragraph/13/i", {"notice": [335]},
            "SpecimenCrossDivision.csfRatioGroup",
            "併施と確認した髄液検査から主検査を選択する。項15の成分同時測定は別条件",
            path="SpecimenRawDay の puncture 選択")
    if keys == {("D011", "pf4IgG"), ("D011", "pf4IgGmA")}:
        return evidence(
            "notice/D011/paragraph/4/u", {"primary": [184], "notice": [369, 370]},
            "D011.pf4Choice",
            "一連の三方式測定が発動条件。表は二方式の同時背反",
            path="SpecimenRawIndividual の区分別評価")


def frequency(row, key, entry, hsv_codes):
    unit_limit = row["unit"], row["limit"]
    if row["special"]:
        return None
    if (key, unit_limit) == (("D006-20", "cornealDystrophy"), ("53", 1)):
        return evidence(
            "primary/D006-20/note/unnumbered/1", {"primary": [178], "notice": [349]},
            "D006Targeted.Corneal.noteRule",
            "患者一人一回の数値を確認。告示は施設基準適合・届出を求め、患者履歴を確認する",
            path="SpecimenRawIndividual の角膜ジストロフィー個別評価")
    if (key, unit_limit) == (("D006-21", "viscoelastic"), ("141", 2)):
        return evidence(
            "primary/D006-21/heading notice/D006-21/paragraph/2",
            {"primary": [178], "notice": [349]}, "D006Targeted.Viscoelastic.phaseRule",
            "手術の術期別各一回とコード別一連二回。表の一連と術期の対応は未確定",
            path="SpecimenRawIndividual の血液粘弾性個別評価")
    if (key, unit_limit) == (("D414", "endoscopicBiopsy"), ("107", 1)):
        return evidence(
            "primary/D414/heading notice/D414/paragraph/unnumbered",
            {"primary": [211], "notice": [447], "guide": [32]}, "D414.endoscopic",
            "コード別の臓器単位とN000を参照して確認した臓器数の点数評価。臓器の同定は別途確認")
    if ((key, unit_limit) == (("D023", "viralOrMethicillinGroup"), ("141", 1))
            and row["codes"][0] in hsv_codes):
        return evidence(
            "notice/D023/paragraph/25", {"notice": [393]}, "D023.herpesQuantity",
            "基準日マスターで検査種類を確認。一連一回と、適格性・確認済み履歴を伴う区分規則",
            path="D023Outpatient の herpes 経路")
    if (key is None and unit_limit == ("135", 1)
            and entry["reason_type"] == "入院のみ" and entry["master"]["区分"] == "D007"):
        return evidence(
            "primary/D007/note/unnumbered/2", {"primary": [181]}, None,
            "告示で入院時初回に限る加算を確認", OUTSIDE)


def inclusion(row, key, child):
    if row["unit"] != "3" or row["special"] or child is None:
        return None
    child_key = child.chapter, child.part, child.division, child.item
    if key == ("D412-3", "transjugularLiverBiopsy") and child_key in {
        (2, 4, "E000", 0), (2, 4, "E003", 4),
    }:
        return evidence(
            "notice/D412-3/paragraph/2", {"notice": [447]}, "D412.liverIncluded",
            "透視又は静脈造影カテーテルの注入手技。生検に伴う費用への限定を確認入力とする")
    if key == ("D414-2", "eusFna") and child_key == (2, 3, "D295", 0):
        return evidence(
            "notice/D414-2/paragraph/2", {"notice": [447]}, "D414.eusCombination",
            "超音波内視鏡検査加算を非別算定。主たる内視鏡の本体は別の費用")
    if key == ("D415-5", "transbronchialCryobiopsy") and child_key == (2, 4, "E000", 0):
        return evidence(
            "notice/D415-5/paragraph/2", {"notice": [448]}, "D415.cryobiopsyFluoroscopy",
            "生検に伴う透視費用。関連費用の確認入力と表の同時単位を区別")


def remaining(table, row, entries, child):
    if table == "inclusion":
        if child and child.division == "E003":
            return "当該生検に伴う注入手技との対応未確認"
        return "当該生検の写真診断に伴う撮影・診断との対応未確認"
    if any(item(entry) is None for entry in entries):
        reasons = {entry["reason_type"] for entry in entries if entry and item(entry) is None}
        for reason in ("準用の由来・項目未確定", "率・減算等の非単価"):
            if reason in reasons:
                return reason
        return "コードと検査種類・方式の対応未確定"
    if row["special"]:
        return row.get("review_reason_type", row["reason_type"])
    if table == "frequency":
        return "表の上限と告示・通知の回数枠の対応未確認"
    if table == "exclusion_month":
        return "同月背反を定める根拠条項未特定"
    if row.get("clauses"):
        return "通知の発動範囲又は履歴単位と表の同時の対応未確定"
    return "測定方式・適格条件と背反の根拠条項未特定"


def pair_signature(codes, direction, special, lines):
    first, second = codes
    if first > second:
        first, second = second, first
        direction = {"1": "2", "2": "1", "3": "3"}[direction]
    return first, second, direction, special, tuple(sorted(lines))


def frequency_signature(row):
    return (tuple(row["codes"]), row["unit"], row["limit"], row["special"],
            tuple(sorted(entry["line"] for entry in row["rows"])))


def monthly(row, keys, variants):
    if (row["direction"], row["special"]) != ("3", False):
        return None
    if (keys == {("D004-2", "complex"), ("D006-27", "metEx14")}
            and frozenset(row["codes"]) in variants):
        return evidence(
            "notice/D006-27/paragraph/4/i", {"notice": [352]}, "D006PlasmaPanel.metEx14Difficulty",
            "表は同月の択一。通知は組織検査が困難な場合の血漿検査に限り、併施時は血漿側を除外する",
            path="SpecimenRawIndividual のD006-27個別評価から採血包括へ渡す経路")


def review(tables, mapping, records, prior_reverse, prior_frequency, variants):
    # 前工程の固定コード対・行に追加した出典はローカル入力から復元する。
    old_pairs = {pair_signature(r["codes"], r["direction"], r["special"], r["lines"])
                 for rows in prior_reverse.values() for r in rows if r.get("local_indexed_clauses")}
    hsv_codes = set(variants["notice/D023/paragraph/25"])
    met_pairs = {frozenset(pair) for pair in variants["notice/D006-27/paragraph/4/i"]}
    old_rates = {frequency_signature(r["row"]) for group in prior_frequency.values()
                 for r in group["rows"] if r.get("local_clause")}
    before, after, reasons, rows = {}, {}, {}, {}
    for table in TABLES:
        before[table], after[table], reasons[table], rows[table] = Counter(), Counter(), Counter(), []
        for row in tables[table]:
            old = row["classification"]
            if row["reason_type"].startswith("対象範囲外"):
                old = OUTSIDE
            codes = tuple(row["codes"])
            if old == UNKNOWN and table == "exclusion_simultaneous":
                signature = pair_signature(codes, row["direction"], row["special"],
                                           [e["line"] for e in row["rows"]])
                if signature in old_pairs:
                    old = DIFFERENCE
            if old == UNKNOWN and table == "frequency" and frequency_signature(row) in old_rates:
                old = DIFFERENCE
            before[table][old] += 1
            if old != UNKNOWN:
                after[table][old] += 1
                continue
            entries = [mapping.get(code) for code in codes]
            keys = {item(entry) for entry in entries}
            child = records.get(codes[1]) if table == "inclusion" else None
            detail = None
            if table == "exclusion_simultaneous":
                detail = simultaneous(row, keys)
            elif table == "exclusion_month":
                detail = monthly(row, keys, met_pairs)
            elif table == "frequency":
                detail = frequency(row, item(entries[0]), entries[0], hsv_codes)
            elif table == "inclusion":
                detail = inclusion(row, item(entries[0]), child)
            if detail is None:
                reason = remaining(table, row, entries, child)
                reasons[table][reason] += 1
                candidate_clauses = row.get("clauses", row.get("review_candidates", []))
                lean_candidates = row.get("projections", [])
                if table == "inclusion" and item(entries[0]) == ("D412-3", "transjugularLiverBiopsy"):
                    candidate_clauses = ["notice/D412-3/paragraph/2"]
                    lean_candidates = ["D412.liverIncluded"]
                elif table == "frequency" and ("D011", "irregularAntibody") in keys:
                    candidate_clauses = ["primary/D011/item/4/note", "notice/D011/paragraph/2"]
                    lean_candidates = ["D011.surgeryRule", "D011.irregularRule"]
                elif table == "frequency" and ("D419", "nasalPharyngealSwab") in keys:
                    candidate_clauses = ["primary/D419/item/6"]
                    lean_candidates = ["D419.swab"]
                detail = dict(classification=UNKNOWN, reason=reason, candidate_clauses=candidate_clauses,
                              lean_candidates=lean_candidates)
            after[table][detail["classification"]] += 1
            positions = ({k: row[k] for k in ("auxiliary_line", "auxiliary_column", "line")}
                         if table == "inclusion" else {"lines": [e["line"] for e in row["rows"]]})
            rows[table].append(dict(detail, codes=codes, items=[item(entry) for entry in entries],
                                    master_locations=[(record.chapter, record.part, record.division,
                                                       record.item) if record else None
                                                      for record in (records.get(code) for code in codes)],
                                    special=row.get("special"), unit=row.get("unit", table),
                                    direction=row.get("direction"), limit=row.get("limit"), **positions))
    return {"before": before, "after": after, "remaining": reasons, "rows": rows}


def review_d004_2_references(previous, audit, reviewed_codes):
    """原本レビューで確かめた枝を、3a-5hの固定分母に重ねる。"""
    if any(previous[key] != audit[key] for key in ("as_of", "master_source", "table_source")):
        raise ValueError("3a-5hと監査入力の基準日・資料版が異なります")

    references = {}
    for code, branch in reviewed_codes.items():
        entry = audit["mapping_by_code"][code]
        master = entry["master"]
        lean_item, points, document, page = D004_2_BRANCHES[branch]
        if (entry["lean"] is not None or entry["reason_type"] != "準用の由来・項目未確定"
                or tuple(master[key] for key in (
                    "章", "部", "区分", "項番", "準用元区分", "準用元項番",
                    "告示等識別区分1", "点数識別", "新又は現点数", "基準日に使用可能",
                )) != ("2", "3", "D004-2", "1", "D004-2", "1", "5", "3", points, "1")):
            raise ValueError("確認した準用枝と基準日マスターの構造が異なります")
        references[code] = {
            "division": "D004-2", "item": 1, "lean_item": lean_item,
            "clause": f"notice/D004-2/paragraph/{branch}",
            "document": document, "pdf_page": page, "effective_from": "2026-06-01",
        }

        if branch in {"4/u", "4/o", "4/ke"}:
            references[code]["earlier_amendment"] = {
                "document": "amendment-r06-20240430-0430-1.pdf",
                "pdf_page": 3, "effective_from": "2024-06-01",
            }

    after = {table: Counter(counts) for table, counts in previous["after"].items()}
    rows = {}
    for table, base_rows in previous["rows"].items():
        rows[table] = []
        for row in base_rows:
            if row["classification"] != UNKNOWN:
                continue
            detail = {**row, "reference_reviews": {
                code: references[code] for code in row["codes"] if code in references
            }}
            if detail["reference_reviews"]:
                if table == "frequency" and (row["unit"], row["limit"], row["special"]) == ("53", 1, False):
                    reference = references[row["codes"][0]]
                    detail.update(evidence(
                        f"notice/D004-2/paragraph/1 {reference['clause']}",
                        {"notice": [335], reference["document"]: [reference["pdf_page"]],
                         "guide": [32]},
                        "D004Tumor.geneRule",
                        "患者当たりのコード別上限と、対象検査・目的・確認済み患者履歴に基づく一回を比較"))
                    after[table][UNKNOWN] -= 1
                    after[table][DIFFERENCE] += 1
                elif table == "exclusion_month":
                    detail["reason"] = "準用枝は確認済み・同月背反の根拠条項未特定"
            rows[table].append(detail)
    mapping = audit["mapping_by_code"]
    mapped_before = sum(entry["lean"] is not None for entry in mapping.values())
    unresolved_references = sum(entry["reason_type"] == "準用の由来・項目未確定"
                                for entry in mapping.values())
    return {
        "code_correspondence": {
            "total": len(mapping), "mapped_before": mapped_before,
            "mapped_after": mapped_before + len(references),
            "unresolved_references_before": unresolved_references,
            "unresolved_references_after": unresolved_references - len(references),
        },
        "as_of": previous["as_of"], "master_source": previous["master_source"],
        "table_source": previous["table_source"], "before": previous["after"], "after": after,
        "references": references, "rows": rows,
        "remaining": {table: Counter(row["reason"] for row in items if row["classification"] == UNKNOWN)
                      for table, items in rows.items()},
    }


D004_2_BRANCHES = {
    "2/ki": ("drugAid", "2500.00", "amendment-20260430-replacement-20260518.pdf", 10),
    "4/u": ("complex", "5000.00", "ika-notification-20261007.pdf", 336),
    "4/e": ("complex", "5000.00", "amendment-20260529-0529-2.pdf", 3),
    "4/o": ("complex", "5000.00", "ika-notification-20261007.pdf", 336),
    "4/ke": ("complex", "5000.00", "ika-notification-20261007.pdf", 336),
    "4/ko": ("complex", "5000.00", "amendment-20260430-replacement-20260518.pdf", 10),
}


REVIEW_3A_5J = {"inclusion": 50, "frequency": 15, "exclusion_month": 17}
REVIEW_3A_5K = {"exclusion_simultaneous": 78}
REVIEW_3A_5L = {"exclusion_simultaneous": 33}
SIMULTANEOUS_REASON = "通知の発動範囲又は履歴単位と表の同時の対応未確定"
REFERENCE_REASON = "準用の由来・項目未確定"
MATCH = "一致"
UNMODELED = "Lean側の未形式化"
MODEL_ERROR = "Lean側の形式化の誤りの疑い"
SOURCE_CONFLICT = "資料間の不一致の疑い"


def review_position(row):
    """展開された包括の位置、または回数・背反の原本行を返す。"""
    if "auxiliary_line" in row:
        return [row[key] for key in ("auxiliary_line", "auxiliary_column", "line")]
    return row["lines"]


def review_master_record(record):
    return dict(division=record.division, item=record.item, name=record.name,
                point_kind=record.point_kind, points=record.points_text,
                reference_division=record.ref_division, reference_item=record.ref_item)


def reviewed_classification(row, finding):
    """原本レビューで確定した射影のみを採用する。"""
    if (row["special"] or finding.get("source_scope") != "該当"
            or any(finding.get(field) is not True for field in
                   ("target_confirmed", "unit_confirmed", "direction_confirmed"))):
        return UNKNOWN
    return {
        "一致": MATCH, "表現の差": DIFFERENCE, "未形式化": UNMODELED,
    }.get(finding.get("projection"), UNKNOWN)


def review_non_simultaneous(previous, audit, records, reviewed):
    """3a-5jの手作業レビューを重ねる。"""
    return review_source_findings(previous, audit, records, reviewed, REVIEW_3A_5J)


def review_simultaneous(previous, audit, records, reviewed):
    """3a-5jの同時背反のうち指定した理由の行だけを再判定する。"""
    return review_source_findings(
        previous, audit, records, reviewed, REVIEW_3A_5K, reason=SIMULTANEOUS_REASON)


def review_simultaneous_references(previous, audit, records, reviewed, reference_baseline):
    """3a-5kの準用関連行と、原本で確認したコード対応を記録する。"""
    result = review_source_findings(
        previous, audit, records, reviewed, REVIEW_3A_5L, reason=REFERENCE_REASON)
    endpoints = {
        code for table in REVIEW_3A_5L for row in result["rows"][table]
        if row.get("previous_reason") == REFERENCE_REASON for code in row["codes"]
    }
    references = reviewed["references"]
    if any(previous[key] != reference_baseline[key]
           for key in ("as_of", "master_source", "table_source")):
        raise ValueError("コード対応の基準日・資料版が異なります")
    for code, reference in references.items():
        if (code not in endpoints or code in reference_baseline["references"]
                or audit["mapping_by_code"][code]["reason_type"] != REFERENCE_REASON
                or reference["master"] != review_master_record(records[code])
                or not all(reference.get(key) for key in (
                    "clause", "document", "pdf_page", "lean_item", "scope"))):
            raise ValueError("準用コード対応の根拠又は端点が異なります")
    prior = reference_baseline["code_correspondence"]
    result.update(
        code_correspondence={
            "total": prior["total"],
            "mapped_before": prior["mapped_after"],
            "mapped_after": prior["mapped_after"] + len(references),
            "unresolved_references_before": prior["unresolved_references_after"],
            "unresolved_references_after": prior["unresolved_references_after"] - len(references),
        },
        references=references,
        source_search=reviewed["source_search"],
    )
    return result


def remaining_simultaneous_rows(previous, baseline):
    """3a-5iから未判定を引き継ぎ、3a-5lまでに原本レビューがない対を返す。"""
    if any(previous[key] != baseline[key] for key in ("as_of", "master_source", "table_source")):
        raise ValueError("同時背反の基準日・資料版が異なります")
    table = "exclusion_simultaneous"
    prior = {tuple(review_position(row)): row for row in baseline["rows"][table]}
    candidates = []
    for row in previous["rows"][table]:
        if row["classification"] != UNKNOWN or "source_review" in row:
            continue
        original = prior.get(tuple(review_position(row)))
        fields = ("codes", "classification", "reason", "unit", "limit", "direction", "special")
        if original is None or any(row[key] != original[key] for key in fields):
            raise ValueError("未判定の同時背反が3a-5iの行と対応しません")
        candidates.append(row)
    return candidates


def review_remaining_simultaneous(previous, audit, records, reviewed, baseline):
    """3a-5lで引き継いだ未判定対に原本レビューを重ねる。"""
    table = "exclusion_simultaneous"
    candidates = remaining_simultaneous_rows(previous, baseline)
    positions = {tuple(review_position(row)) for row in candidates}
    result = review_source_findings(
        previous, audit, records, reviewed, {table: len(candidates)}, positions=positions)
    result.update(code_correspondence=previous["code_correspondence"],
                  references=previous["references"], source_search=reviewed["source_search"])
    return result


def simultaneous_classification(row, finding, *, reference_review=False):
    if (row["unit"] != "exclusion_simultaneous" or row["direction"] not in {"1", "2", "3"}
            or (not reference_review and (row["direction"] != "3" or row["special"]))):
        raise ValueError("同時背反レビューの表属性が異なります")
    if (finding["clauses"] != row["candidate_clauses"]
            or finding["lean_candidates"] != row["lean_candidates"]):
        raise ValueError("同時背反レビューの候補条項又はLean定義が異なります")
    if not all(finding.get(key) for key in
               ("endpoint_review", "clause_review", "table_review", "lean_review")):
        raise ValueError("同時背反レビューの確認記録がありません")
    projection = finding["projection"]
    if reference_review and row["special"]:
        return UNKNOWN
    if projection in {MODEL_ERROR, SOURCE_CONFLICT}:
        if not finding.get("conflict"):
            raise ValueError("不一致の具体的な根拠がありません")
        return projection
    if projection not in {None, DIFFERENCE, "未形式化"}:
        raise ValueError("同時背反レビューの判定が異なります")
    if (projection == "未形式化" and finding.get("source_scope") == "該当"
            and finding.get("target_confirmed") is True):
        return UNMODELED
    return reviewed_classification(row, finding)


def review_source_findings(previous, audit, records, reviewed, expected, *, reason=None, positions=None):
    """固定した未判定行に原本位置・端点・表属性でレビューを結合する。"""
    version_keys = ("as_of", "master_source", "table_source")
    version = {key: previous[key] for key in version_keys}
    if any(version != {key: source[key] for key in version_keys} for source in (audit, reviewed)):
        raise ValueError("前工程とレビューの基準日・資料版が異なります")
    if set(reviewed["findings"]) != set(expected):
        raise ValueError("レビュー対象表が異なります")

    rows = {table: list(items) for table, items in previous["rows"].items()}
    before = previous["after"]
    after = {table: Counter(counts) for table, counts in before.items()}
    detailed_review = reason == REFERENCE_REASON or positions is not None
    classify = reviewed_classification if reason is None and positions is None else partial(
        simultaneous_classification, reference_review=detailed_review)
    for table, count in expected.items():
        candidates = [(index, row) for index, row in enumerate(rows[table])
                      if row["classification"] == UNKNOWN and (reason is None or row["reason"] == reason)
                      and (positions is None or tuple(review_position(row)) in positions)]
        findings = {}
        for finding in reviewed["findings"][table]:
            position = tuple(finding["position"])
            if position in findings:
                raise ValueError(f"レビューの原本位置が重複しています: {table}")
            findings[position] = finding
        unknown = sum(row["classification"] == UNKNOWN for row in rows[table])
        if len(candidates) != count or len(findings) != count or after[table][UNKNOWN] != unknown:
            raise ValueError(f"レビューの固定分母が異なります: {table}")
        for index, row in candidates:
            finding = findings.pop(tuple(review_position(row)), None)
            fields = ("codes", "unit", "limit", "direction", "special")
            if finding is None or any(finding[field] != row[field] for field in fields):
                raise ValueError(f"レビューと表の行が対応しません: {table}")
            if finding["master"] != [review_master_record(records[code]) for code in row["codes"]]:
                raise ValueError(f"レビューと基準日マスターが対応しません: {table}")
            if (not all(finding.get(key) for key in ("pdf_pages", "reason"))
                    or not (finding.get("clauses")
                            or (detailed_review and finding.get("clause_review")))):
                raise ValueError(f"レビューの根拠がありません: {table}")
            classification = classify(row, finding)
            after[table][UNKNOWN] -= 1
            after[table][classification] += 1
            rows[table][index] = {**row, "previous_classification": UNKNOWN,
                                  "previous_reason": row["reason"], "classification": classification,
                                  "reason": finding["reason"], "source_review": finding}
    remaining = {
        table: Counter(row["reason"] for row in items if row["classification"] == UNKNOWN)
        for table, items in rows.items()
    }
    return {**version, "before": before, "after": after, "rows": rows, "remaining": remaining,
            "delta": {table: {key: value - before[table].get(key, 0) for key, value in counts.items()
                              if value != before[table].get(key, 0)}
                      for table, counts in after.items()}}


def main():
    import hashlib

    from tools.fee_inventory import write_local
    from tools.fee_ledger import read_index
    from tools.pdf_sources import LOCAL, R08_SUPPLEMENTARY_DOWNLOADS, read_downloads

    sources = []
    for group in R08_SUPPLEMENTARY_DOWNLOADS:
        for source in read_downloads(group):
            data = (LOCAL / "mhlw/r08" / group / source["path"]).read_bytes()
            if len(data) != source["bytes"] or hashlib.sha256(data).hexdigest() != source["sha256"]:
                raise ValueError(f"追加資料が登録版と異なります: {source['path']}")
            sources.append(source)
    previous = read_index("3a-5h-reclassification.json")
    audit = read_index("specimen-external-audit.json")
    reviewed = read_index("3a-5i-reference-inputs.json")
    if reviewed["as_of"] != previous["as_of"]:
        raise ValueError("準用レビュー入力の基準日が異なります")
    report = review_d004_2_references(previous, audit, reviewed["d004_2"])
    report["supplementary_sources"] = sources
    print(write_local(report, name="3a-5i-reclassification.json"))


if __name__ == "__main__":
    main()
