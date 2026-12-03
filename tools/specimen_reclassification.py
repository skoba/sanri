"""工程3a-5h。登録版の監査結果に原本レビューを重ねる。"""

from collections import Counter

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
