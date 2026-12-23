"""第3節の外来単価に直接かかる属性。親本体の要件を加算コードへ継承しない。"""

from .audit_specimen import MAX_COUNT_HANDLING, UNMODELED
from .procedure_master import require
from .r08_inventory import compact

MATCH = "一致"
DIFF = "表現の差"
UNKNOWN = "範囲内未判定"
UNNUMBERED = "unnumbered/1"

# 外来モデルの Facility.check と Registration を使う適格性条項。
# 分岐のある区分では適用する単価項目を限定する。
FACILITY = {
    "D210-3": ("1", None), "D211-3": ("1", None), "D211-4": ("1", None),
    "D225-4": (UNNUMBERED, None), "D231": (UNNUMBERED, None), "D231-2": ("1", None),
    "D235-2": (UNNUMBERED, None), "D235-3": (UNNUMBERED, {"video1"}),
    "D236-2": ("1", {"emergency", "depression"}), "D237": ("1", {"managed"}),
    "D239": ("3", {"singleFiber"}), "D239-3": (UNNUMBERED, None),
    "D244-2": (UNNUMBERED, None), "D258-3": (UNNUMBERED, None),
    "D270-2": (UNNUMBERED, None), "D282-3": ("1", None), "D291-2": ("1", None),
}


def facility_refs(p):
    d, item = p["division"], p["item"]
    base = p["kind"] == "base"
    if not base:
        if d == "D206" and p["kind"] == "note" and p["number"] == 6:
            return ["primary/D206/note/6"]
        if d == "D238" and p["kind"] == "note" and p["number"] == 3:
            return ["primary/D238/note/2", "primary/D238/note/3"]
        return []
    if d == "D215" and item == "fetalEcho":
        return ["primary/D215/item/3/note/1"]
    if d == "D236-3":
        return [f"primary/D236-3/note/{p['number']}"]
    if d == "D238" and p["number"] == 1:
        return ["primary/D238/note/2"]
    if d in FACILITY:
        note, items = FACILITY[d]
        if items is None or item in items:
            refs = [f"primary/{d}/note/{note}"]
            if d == "D282-3":
                refs.append("notice/D282-3/paragraph/2")
            return refs
    return []


def facility(r, p):
    refs = facility_refs(p)
    filed = bool(refs) and p["division"] != "D210-3" and p["item"] != "contact4"
    label = MATCH if bool(refs) == any(r.facility_codes) else UNKNOWN
    reason = "当該単価の適格性に対する施設指定の有無"
    if label == UNKNOWN and p["division"] == "D282-3" and p["item"] == "contact4":
        label, reason = DIFF, "項4は届出区分外でも適合を要求。第72〜81欄だけでは表せない"
    reduction = []
    if p["division"] == "D236-2" or (p["division"] == "D239" and p["item"] == "magnetic"):
        reduction = [f"primary/{p['division']}/note/2"]
    return dict(label=label, refs=refs, reason=reason, conforms=bool(refs), filing_required=filed,
                valid_on_service_date=bool(refs), reduction_refs=reduction,
                reduction_match=bool(reduction) == bool(r.reduction_facility))


EXCLUDED = {"D205", "D206", "D220", "D222", "D222-2", "D228", "D229", "D238",
            "D241", "D294", "D296-3", "D325"}
GENERAL = ["primary/ch2-part3-section3/general/1", "primary/ch2-part3-section3/general/2"]
INFANT = [("00", "AA"), ("AA", "03")]


def age(r, p, records, fixed):
    d, item, base = p["division"], p["item"], p["kind"] == "base"
    refs = GENERAL.copy()
    bounds = ("00", "00")
    expected = []
    reason = "通則の年齢帯・率と個別の年齢範囲"
    if d == "D261":
        bounds = ("06", "00") if item == "refraction" else ("00", "06")
        refs.append("primary/D261/item/" + ("2" if item == "refraction" else "1"))
        if not base:
            refs.append("primary/D261/note/unnumbered/1")
    if d == "D296-3" and base:
        bounds = ("06", "00")
        refs.append("notice/D296-3/paragraph/1")
    if d == "D291-2" and base:
        bounds = ("00", "16")
        refs.append("primary/D291-2/note/1")
    if d in ("D206", "D325") and (base or p["number"] == 1):
        refs.append(f"primary/{d}/note/1")
        if base:
            for i, band in enumerate(INFANT):
                expected.append((*band, "3", p["points"] * (3 if i == 0 else 1)))
            if d == "D325":
                expected.append(("03", "06", "5", 40))
        else:
            bounds = INFANT[0 if item.endswith(("true)", ".newborn")) else 1]
    elif base and d not in EXCLUDED and item != "refraction":
        expected = [("00", "AA", "5", 100), ("AA", "03", "5", 70)]
        if d[:4] <= "D242" or d in {"D306", "D308", "D310", "D312", "D313", "D317"}:
            expected.append(("03", "06", "5", 40))
    elif not base and d not in {"D206", "D208", "D209", "D238", "D261", "D295"} and not (
            d == "D235" and p["number"] == 2):
        return dict(label=UNKNOWN, refs=refs, reason="加算部分の算定基礎と親本体の年齢適用の対応未確定")
    if d == "D220" and p["method"] == "新生児心拍・呼吸監視":
        return dict(label=UNKNOWN, refs=refs + ["notice/D220/paragraph/3"],
                    reason="通則除外。方式名と第42欄の新生児限定を結ぶ独立の年齢条件は未確認")
    transcutaneous = d == "D222" and compact(r.name).startswith("経皮的血液ガス分圧測定")
    if transcutaneous:
        refs.append("notice/D222/paragraph/1")
    actual = []
    targets = []
    valid = True
    for lo, hi, code in r.age_additions:
        if not code and lo == hi == "00":
            continue
        target = records.get(str(code))
        if target and target.age_bounds == (lo, hi) and target.age_kind == (
                "1" if target.point_kind == "5" else "0"):
            actual.append((lo, hi, target.point_kind, target.points))
            targets.append(str(code))
        else:
            valid = False
    ok = (valid and actual == expected and bounds == r.age_bounds and
          r.age_kind == ("1" if expected and expected[0][2] == "5" else "0"))
    if base and d in ("D206", "D325"):
        for c, (lo, _, kind, points) in zip(targets, expected):
            if kind == "3":
                extra = fixed.get(c)
                if d == "D206":
                    suffix = item + (", true)" if lo == "00" else ", false)")
                else:
                    suffix = ".newborn" if lo == "00" else ".infant"
                ok = (ok and extra is not None and extra["division"] == d and extra["number"] == 1
                      and extra["points"] == points and extra["item"].endswith(suffix))
    if ok and transcutaneous:
        return dict(label=DIFF, refs=refs, reason="通則除外は一致。外来モデルの(1)アは新生児、"
                    "第41〜42欄は入外共通で年齢指定なし。(1)イの入院枠は比較外")
    return dict(label=MATCH if ok else UNKNOWN, refs=refs, targets=targets, expected=expected,
                bounds=bounds, reason=reason if ok else "年齢区間・加算参照先・点数種別の対応未確定")


def count(r, rows):
    # 第36欄自体には単位がない。別表の確認済み行だけを数値の比較に使う。
    known = [x for x in rows if x["label"] in (MATCH, DIFF) and not x["special"]]
    hits = [x for x in known if x["limit"] == r.max_count and r.max_count]
    label = UNKNOWN
    if not r.max_count:
        reason = "上限欄0。別表・条項の制限は独立" if rows else "上限欄0。頻度条項未確認"
    elif hits:
        label = MATCH if all(x["label"] == MATCH for x in hits) else DIFF
        reason = "確認済み単位に限定した数値一致" if label == MATCH else "数値のみ対応。共有範囲等は別表参照"
    else:
        reason = "上限欄と単位の対応未確定" if rows else "対応する頻度条項未確認"
    return dict(label=label, reason=reason, rows=rows, units=[x["unit"] for x in hits])


def eye_candidate(p):
    """回数表にない眼科の単価出典。回数制約の根拠としては扱わない。"""
    number = p["number"]
    if p["kind"] == "note":
        path = "note/" + (str(number) if number else UNNUMBERED)
    else:
        path = f"item/{number}" if number else "heading"
    return f"primary/{p['division']}/{path}"


def review(report, records, frequencies, ids, primary_pages):
    fixed = {c: v["point"] for c, v in report.items() if v["point"] and v["point"]["kind"] == "note"}
    for c, entry in report.items():
        p = entry["point"]
        if not p:
            continue
        r = records[c]
        details = dict(facility=facility(r, p), age=age(r, p, records, fixed),
                       count=count(r, frequencies.get(c, [])),
                       handling=dict(label=UNMODELED, reason="Leanモデルの対象外（請求時の処理）",
                                     meaning=MAX_COUNT_HANDLING[r.max_count_handling], source="仕様本編37頁 第37欄"))
        if r.max_count and not details["count"]["rows"]:
            candidate = eye_candidate(p)
            require(ids.get(candidate), f"単価出典未登録 {candidate}")
            details["count"]["candidate_point"] = {candidate: sorted(ids[candidate])}
            details["count"]["candidate_pages"] = primary_pages[p["division"]]
            details["count"]["reason"] = "回数表に行なし。眼別・前後・期間のいずれかを上限欄だけから特定できない"
        for field, result in details.items():
            refs = result.get("refs", []) + result.get("reduction_refs", [])
            require(all(ids.get(k) for k in refs), f"属性条項未登録 {refs}")
            result["locations"] = {k: sorted(ids[k]) for k in refs}
            entry["attributes"][field] = result["label"]
        entry["attribute_review"] = details
