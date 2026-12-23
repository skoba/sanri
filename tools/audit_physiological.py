"""第3節の基準日照合。公開するのは比較規則だけで、結果はローカルに置く。"""

from collections import Counter, defaultdict
from dataclasses import asdict
import json
from itertools import combinations, product

from .audit_specimen import DAY, code_kind, correspondence, normalized_name, registered_snapshot, table_rows
from .fee_ledger import load_lean, primary_key, read_index
from .r08_inventory import compact, notice_spans, numbered_lines
from .pdf_sources import LOCAL, PRIMARY_SOURCE, NOTICE_SOURCE, NOTICE_PDF
from .local_pdf import verified_pdf_pages
from .physiological_screen import BIOCHEM, ENDPOINT_REVIEW, SCOPE_BIOPSY, SCREEN
from .physiological_attributes import review
from .physiological_recheck import MONTH_SCOPE, recheck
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


WALK = ("D211-3", "D211-4")
DAY_RULE = "primary/D285/note/unnumbered/1"
MONTH_RULE = "notice/D287/paragraph/1"
INCLUDE_RULE = "primary/D211/note/2"
SERIES_RULE = "notice/D211/paragraph/1"


SLEEP = {"managed": 3, "attended": 4, "otherSleep": 5}
ECHO = {"transthoracicEcho", "mMode", "transesophagealEcho", "fetalEcho", "stressEcho"}
MONITORS = ("呼吸心拍監視", "新生児心拍・呼吸監視", "カルジオスコープ", "カルジオタコスコープ")


def origin(r):
    """準用先と算定方法の根拠だけ。通常本体への自動置換はしない。"""
    d = r.division
    if d == "D235" and r.ref_division == "D214" and r.name.startswith("ＥＥＧ") and 1 <= r.ref_item <= 5:
        return "2", 418, "8誘導未満、誘導数を検査数へ読替"
    if d in ("D257", "D273") and r.ref_division == "D273" and "生体染色使用再検査" in r.name:
        return "3", 429 if d == "D257" else 432, "必要な再検査1回。近視薬条件は別"
    if d == "D295" and r.ref_division == "D306" and "色素内視鏡法" in r.name:
        return "notice/ch2-part3-section3-subsection12/general/13", 440, "対象内視鏡限定、粘膜点墨法"
    if r.ref_division != d:
        return None
    if d == "D306" and "食道ヨード染色法" in r.name:
        return "2", 441, "表在性食道がん診断、粘膜点墨法"
    if d == "D311" and "コロンブラッシュ法" in r.name:
        if "沈渣塗抹" in r.name:
            return "3", 443, "直腸鏡とN004。合算額未検証"
        if "組織切片" in r.name:
            return "3", 443, "直腸鏡とN000。合算額未検証"
    if d == "D213" and "亜硝酸アミル吸入" in r.name:
        return "unnumbered", 409, "前後各1回。薬剤別"
    if d == "D215" and "心臓超音波検査以外" in r.name and "Ｍモード法" in r.name:
        return ("12", 410, "項2ロ(1)") if "断層撮影法" in r.name else ("13", 410, "項3ロ")
    if d == "D254" and "濾紙ディスク法" in r.name:
        return "2", 428, "電気味覚検査"
    if d == "D267" and r.name.startswith(("ランターンテスト", "定量的色盲表検査")):
        return "unnumbered", 431, "項2。近視薬条件は別"
    if d == "D288" and r.item in (1, 2):
        if "乳糖服用" in r.name:
            return "3", 437, "糖負荷。項2は(2)も必要"
        if "ブドウ糖等負荷" in r.name:
            return "4", 437, "単回負荷前後。項2は(2)も必要"


def sleep_peer(p):
    return ("D200" <= p["division"][:4] <= "D236" or p["division"] == "D239"
            or (p["division"] == "D237" and p["item"] in ("portable", "pressure")))


DAY_PAIRS = {
    ("D225", "D225-2"): "notice/D225-2/paragraph/unnumbered",
    ("D228", "D229"): "notice/D229/paragraph/unnumbered",
    ("D226", "D230"): "notice/D230/paragraph/3",
    ("D206", "D230"): "notice/D230/paragraph/3",
    ("D231", "D231-2"): "notice/D231-2/paragraph/5",
}
DOPPLER = {"fetalDoppler", "peripheralDoppler", "continuousCerebralDoppler", "mappingCerebralDoppler"}
MONTHLY = {
    ("D215", "tomographyHomeVisit"): "primary/D215/item/2/note",
    ("D215", "fetalEcho"): "primary/D215/item/3/note/1",
    ("D225-3", "ambulatoryBloodPressure"): "notice/D225-3/paragraph/unnumbered",
}


CATHETER = {
    "D206": ("primary/D206/note/8",),
    "D325": ("primary/D325/note/2",),
    "D324": ("primary/D324/note/2", "notice/D324/paragraph/unnumbered"),
    "D215": ("primary/D215/note/5", "notice/D215/paragraph/19+notice/D215/paragraph/19/e"),
}
EYE_CHILDREN = {"D255-2": ("D255", "D257", "D273"), "D256-2": ("D256",),
                "D256-3": ("D256",), "D274-2": ("D265-2", "D274")}


def eye_child(parent, child):
    return child["division"] in EYE_CHILDREN.get(parent, ()) and (
        parent != "D256-2" or child["number"] == 1)


LIVER = {
    ("D215-2", "D215-3"): ("primary/D215-3/note/unnumbered/1", "notice/D215-3/paragraph/2"),
    ("D215-2", "D215-4"): ("primary/D215-4/note/unnumbered/1", "notice/D215-4/paragraph/3"),
    ("D215-3", "D215-4"): ("primary/D215-4/note/unnumbered/1", "notice/D215-4/paragraph/3"),
}
ENG = ("notice/D250/paragraph/6", "notice/D278/paragraph/unnumbered")
RI = {"D292", "D293"}
ADD_MONTH = "notice/D206/paragraph/6"


def monthly_addition(p):
    return p["division"] == "D206" and p["kind"] == "note" and p["number"] in (3, 4, 5, 6)


# 1区分に複数の単位がある場合も、端点側から独立に列挙する。
def notice_id(d, n):
    return f"notice/{d}/paragraph/{n}"


def note_id(d):
    return f"primary/{d}/note/unnumbered/1"


# 区分、単価の種類、表の単位、上限、根拠。患者・施設、適格性、履歴の区切りは固定。
LIMITS = {
    ("D207", "indicatorSkinTemperature"): ("56", 1, 4),
    ("D207", "skinPerfusionPressure"): ("141", 2, 5),
    ("D207", "endothelialFunction"): ("131", 1, 6),
    ("D208", "portableEventMemoryEcg"): ("141", 1, 4),
    ("D212", "realtimeEcg"): ("141", 1, 2),
    ("D212-2", "portableEventRecorderEcg"): ("141", 1, "unnumbered"),
    ("D221-2", "compartmentPressure"): ("109", 1, note_id("D221-2")),
    ("D231-2", "subcutaneousGlucose"): ("141", 1, 3),
    ("D236-2", "preop"): ("56", 1, 1),
    ("D236-3", "spontaneous"): ("53", 1, 1),
    ("D236-3", "otherMagnetic"): ("53", 1, 2),
    ("D237-2", "latency"): ("131", 1, 1),
    ("D237-3", "wake"): ("131", 1, 1),
    ("D240", "pupil"): ("141", 1, 2),
    ("D244-2", "first"): ("135", 1, "primary/D244-2/item/1"),
    ("D251", "voice"): ("141", 1, 2),
    ("D286-2", "inulin"): ("146", 1, 2),
    ("D288", "glucagon"): ("141", 1, 1),
    ("D290-2", "pad"): ("131", 1, "unnumbered"),
    ("D298", "olfactory"): ("141", 1, "unnumbered"),
    ("D310-2", "patency"): ("141", 1, "unnumbered"),
}


def other_limits(p):
    d, item = p["division"], p["item"]
    if p["kind"] == "note":
        if d == "D264" and item == "load":
            yield "150", 1, notice_id(d, 2), MATCH, "同一検査で負荷の種類・回数を問わず加算1回"
        if (d, p.get("number")) in (("D207", 1), ("D230", 1)):
            ref = "primary/D207/item/3/note/1" if d == "D207" else "primary/D230/note/1"
            yield "135", 1, ref, UNKNOWN, "単位未確定。挿入開始日と初回の起算範囲"
        return
    if p["kind"] != "base":
        return
    fixed = "適格な一患者一施設、同じ履歴単位の同一コード上限のみ"
    if (d, item) in LIMITS:
        unit, count, source = LIMITS[d, item]
        ref = source if "/" in str(source) else notice_id(d, source)
        condition = {
            "skinPerfusionPressure": "2箇所以上の一連に限定",
            "indicatorSkinTemperature": "対象手術の術後のみ",
            "preop": "手術ごとの術前のみ",
            "first": "初回枝のみ。植込型等の読替を除く",
            "pupil": "薬剤の種類をまたぐ一連",
            "inulin": "同じ6暦月を固定",
        }.get(item, fixed)
        yield unit, count, ref, MATCH, condition
    if d == "D231-2" and p.get("clinic"):
        yield "146", 2, "primary/D231-2/note/2", MATCH, "届出診療所、同じ6暦月を固定"
    if d == "D233":
        yield "131", 1, note_id(d), DIFF, "項目数の枝をまたぐ患者月枠とコード別上限"
    if d == "D234":
        yield "121", 1, notice_id(d, 3), UNKNOWN, "単位未確定。概ね24時間の連続実施と暦日の対応"
    if d == "D244" and p.get("number") in (3, 4, 5, 6) and (p["number"] != 3 or item == "simple"):
        yield "141", 1, f"primary/D244/item/{p['number']}", MATCH, "種目をまとめた一連。項3はロのみ"
    if d == "D244-2" and item == "later":
        yield "131", 2, note_id(d), DIFF, "初回を含む共有月枠と後続コード上限"
    if d == "D263-2":
        yield "56", 2, notice_id(d, "unnumbered"), DIFF, "手術前後各1回と手術当り合計2回"
    if d in ("D283", "D284", "D285") and item != "screening":
        yield "121", 1, note_id(d), UNKNOWN, "単位未確定。主たる一種類から同一種類の反復回数は決まらない"
    if d == "D291-2":
        yield "147", 3, notice_id(d, 1), UNKNOWN, "単位未確定。通知の12月と告示の年の起算関係"


def remaining_frequency(record, row):
    d = record.division
    if d in ("D257", "D273"):
        return (notice_id("D257", 3), notice_id("D273", 3)), "再検査と準用コードの対応未確定"
    if d == "D288":
        return (notice_id(d, 3), notice_id(d, 4)), "準用の負荷内容・一連の対応未確定"
    if d == "D237":
        if row["unit"] == "131":
            return (notice_id(d, 6),), "初回月の効果判定例外と共有枠・特例の対応未確定"
        return (notice_id(d, record.item),), "治療効果判定の6月枠と特例の対応未確定"
    return {
        "D217": ((note_id(d), notice_id(d, 1)), "年と12月、4月例外と特例の対応未確定"),
        "D219": ((notice_id(d, 2),), "外来暦週の起算と特例の対応未確定"),
        "D258-2": ((notice_id(d, 1), notice_id(d, 2), notice_id(d, 3)), "適応別頻度と特例の対応未確定"),
        "D258-3": ((notice_id(d, 1), notice_id(d, 2)), "年と12月、記載条件と特例の対応未確定"),
        "D261": ((notice_id(d, 3), notice_id(d, 4)), "前後各回・処方条件と特例の対応未確定"),
        "D282-4": ((note_id(d), notice_id(d, "unnumbered")), "新病変等と特例の対応未確定"),
        "D285": ((notice_id(d, 11),), "医学的必要性と記載の例外・特例の対応未確定"),
    }.get(d)


MAIN_SIMULTANEOUS = {
    ("D237", "D237-2"): ("D237-2", 3),
    ("D258", "D258-3"): ("D258-3", 3),
    ("D258-2", "D258-3"): ("D258-3", 3),
    ("D282-2", "D282-2"): ("D282-2", 2),
    ("D286", "D286-2"): ("D286-2", 3),
    ("D298", "D298-2"): ("D298-2", 2),
    ("D298", "D299"): ("D298-2", 2),
    ("D298-2", "D299"): ("D298-2", 2),
    ("D311", "D311-2"): ("D311", 1),
    ("D314", "D315"): ("D314", 2),
}
ECG = "notice/D208/paragraph/5+notice/D208/paragraph/5/i"


def last_pairs(table, row, points):
    a, b = points
    d, e = a["division"], b["division"]
    pair = tuple(sorted((d, e)))
    if table == "inclusion" and row["unit"] == "3":
        if (d, e) == ("D215", "D324") and a["kind"] == b["kind"] == "base" and (
                a["item"], b["item"]) == ("intravascularUltrasound", "vessel"):
            return DIFF, (MONTH_SCOPE,), "同一患者の同時は同月に含まれるが、同月別日の禁止はこの行に射影されない"
        if d == "D318" and e in ("D317", "D317-2"):
            return MATCH, (notice_id(d, "unnumbered"),), "同時、内視鏡本体の別算定なし"
        if d == "D240" and a["item"] == "tensilon" and e == "D264":
            return MATCH, (notice_id(d, 1),), "負荷時の一環と確定した同時眼圧測定本体のみ"
        if d == e == "D215" and a["item"] in ECHO:
            return UNKNOWN, (notice_id(d, 11),), "単位未確定。項2の加算と心臓超音波の構成費用の対応"
    if table == "exclusion_month" and d == e == "D247" and row["direction"] in ("1", "2"):
        if {a["item"], b["item"]} == {"spontaneous", "evoked"} and points[int(row["direction"])-1]["item"] == "evoked":
            return MATCH, (notice_id(d, "unnumbered"),), "同月ロ優先、イは別算定なし"
    if table != "exclusion_simultaneous":
        return
    if row["direction"] == "3":
        if pair in MAIN_SIMULTANEOUS:
            ref = notice_id(*MAIN_SIMULTANEOUS[pair])
            if "D286" in pair and not any(p.get("renal") for p in points):
                return
            if pair == ("D282-2", "D282-2") and a["item"] == b["item"]:
                return
            condition = "腎の検査に限定。" if "D286" in pair else ""
            return DIFF, (ref,), condition + "併施確定。方向3に主検査の指定なし"
        if pair == ("D215", "D215") and {a["item"], b["item"]} == {
                "continuousCerebralDoppler", "mappingCerebralDoppler"}:
            return DIFF, ("primary/D215/note/4",), "ロとハの併施。方向3に主指定なし"
        if pair == ("D257", "D273"):
            return MATCH, (notice_id("D273", 1),), "同時の独立本体のみ。生体染色再検を除外"
    if row["direction"] not in ("1", "2"):
        return
    winner = points[int(row["direction"]) - 1]
    loser = points[2 - int(row["direction"])]
    if pair == ("D296-2", "D298") and winner["division"] == "D298":
        return MATCH, (notice_id("D296-2", "unnumbered"),), "同時、D296-2の算定なし"
    if d == e == "D215" and winner["item"] == "fetalEcho" and loser["item"] == "fetalDoppler":
        return MATCH, (notice_id(d, 14),), "胎児心エコーに伴う同時の胎児心音観察のみ"
    if pair == ("D211", "D215") and winner["item"] == "stressEcho":
        return MATCH, (notice_id("D215", 15),), "負荷心エコーと併施した同時のD211本体のみ"
    if winner["item"] == "tWaveAlternans" and loser["division"] in ("D208", "D209", "D210", "D211"):
        return MATCH, (notice_id("D210-4", 2),), "当該検査のための同時実施と確定した列挙本体のみ"
    if winner["item"] == "latePotential" and loser["division"] == "D208":
        return MATCH, (ECG,), "当該検査のため同時に行った他のD208本体のみ"
    if winner["item"] == "headUpTilt" and loser["division"] == "D208":
        return MATCH, (notice_id("D225-4", 4),), "試験に伴う同時の心電図本体のみ"


def remaining_pair(table, records):
    a, b = records
    d, e = a.division, b.division
    pair = tuple(sorted((d, e)))
    if table == "exclusion_month" and d == e == "D237":
        return (notice_id(d, 6),), "初回月の主たる二つと方向3・特例の対応未確定"
    if table == "inclusion":
        if d == "D237" and e in ("D214", "D223", "D223-2"):
            return (notice_id(d, a.item),), "単位未確定。連続測定の一環と同時、準用・方式の対応"
        if d in ("D209", "D211") and e == "D208":
            return (f"primary/{d}/note/2",), "他医描写の診断が負荷の一連に入るか未確認"
        if d == "D255-2" and e in EYE_CHILDREN[d]:
            return (note_id(d),), "準用先・方式への拡張未確認"
        if d == "D240" and e == "D264":
            return (notice_id(d, 1),), "眼圧測定の加算への拡張未確認"
        if d == e == "D215":
            return (notice_id(d, 11),), "項2の加算と心臓超音波の構成費用の対応未確認"
    if table != "exclusion_simultaneous":
        return
    if d == e == "D310":
        return ("primary/D310/note/1", notice_id(d, 3)), "後続検査例外と特例の対応未確定"
    if d == e == "D313":
        return (notice_id(d, 3), notice_id(d, 2)), "反復例外と同時・特例の対応未確定"
    if d == e == "D214":
        return (notice_id(d, 4),), "当該目的の脈波図と特例の対応未確定"
    if d == e == "D215":
        return (notice_id(d, 2),), "方向未確定。同一部位と主たる方式の確定が必要"
    if pair == ("D261", "D263"):
        return (notice_id("D261", 3),), "方向未確定。初回・処方・小児の例外と同時の関係"
    if pair == ("D257", "D273"):
        return (notice_id("D273", 1), notice_id("D257", 3)), "再検査の準用先と本体の区別"
    if "D210-4" in pair:
        return (notice_id("D210-4", 2),), "他医描写の診断への拡張未確認"
    if "D208" in pair:
        return (ECG,), "他の心電図の範囲と他医描写・別区分への適用未確認"


def frequency_rules(p):
    """単価端点から、単位、上限、根拠、比較範囲を生成。"""
    d, item = p["division"], p["item"]
    yield from other_limits(p)
    if monthly_addition(p):
        yield "131", 1, ADD_MONTH, DIFF, "注3〜6の患者共有月枠と加算別上限"
    if d == "D250" and item == "load" and p["kind"] == "note":
        yield "112", 1, "notice/D250/paragraph/7", MATCH, "刺激・負荷加算の1種目のみ"
    if d == "D238":
        yield "131", 1, "primary/D238/note/1", DIFF, "遠隔を含む共通月枠とコード別上限"
    if p["kind"] != "base":
        return
    fixed = "一患者・一施設、適格性と枝・一連を確定した同一コードのみ"
    if d == "D206":
        yield "141", 1, "primary/D206/note/8", DIFF, "種類・挿入回数をまたぐ一連とコード別上限"
    if d == "D220" and item in ("monitorFirst", "monitorSecond"):
        yield "131", 7, "notice/D220/paragraph/6", UNKNOWN, "単位未確定。再装着・中止を含む経過日帯と暦月内の算定日数の対応"
    if d in ("D222-2", "D223", "D224", "D225-2", "D228", "D229"):
        yield "121", 1, f"primary/{d}/heading", MATCH, fixed
    if d == "D215-4":
        yield "144", 1, "notice/D215-4/paragraph/1", MATCH, fixed + "、同じ3暦月を固定"
    if d == "D250":
        if item in ("standard", "frenzel"):
            yield "141", 1, f"notice/D250/paragraph/{1 if item == 'standard' else 4}", MATCH, fixed
        if item in ("dish", "otherEng"):
            yield "141", 1, "primary/D250/item/4", MATCH, fixed + "、誘導数不問"
        if item == "special":
            yield "150", 1, "notice/D250/paragraph/2", MATCH, "列挙された同一種目の検査1回のみ"
    if d == "D222-2":
        yield "144", 1, "notice/D222-2/paragraph/unnumbered", MATCH, fixed + "、同じ3暦月を固定"
    if (d in ("D222", "D225", "D227", "D230") and p.get("number") == 2) or d == "D226":
        yield "121", 1, f"primary/{d}/item/{p['number']}", MATCH, fixed
    if d in ("D223-2", "D231"):
        yield "141", 1, f"primary/{d}/heading", MATCH, fixed
    if d in ("D235-2", "D235-3"):
        ref = f"notice/{d}/paragraph/unnumbered"
        yield "121", 1, ref, MATCH, fixed
        if d == "D235-2":
            yield "53", 14, ref, MATCH, "日単位と併用し同一患者14日上限のみ"
        else:
            yield "53", 15, ref, DIFF, "目的ごと5日とコード別患者15回"
    if d == "D291":
        early = item == "early"
        ref = f"notice/D291/paragraph/{1 if early else 2}"
        yield "126", 1, ref, MATCH, "抗原・濃度・照射、箇所番号と枝を固定し1箇所1回のみ"
        if early:
            yield "150", 21, ref, MATCH, "一検査一種類で第1〜21箇所の枝のみ。検査全体の上限ではない"
    if d == "D293" and item == "uptake":
        yield "141", 1, "primary/D293/item/1", MATCH, fixed
    if d == "D239":
        if item == "muscle":
            for unit in ("110", "123"):
                yield unit, 1, "primary/D239/item/1", MATCH, "針電極の有無を固定。肢又は筋ごとの単位のみ"
        if item == "induced":
            yield "140", 1, "primary/D239/item/2", MATCH, "同一神経につき1単位。加算額は別"
            yield "150", 8, "primary/D239/note/1", DIFF, "基本1と追加7神経相当の加算額上限と検査別回数"
        if item in ("magnetic", "singleFiber"):
            yield "141", 1, f"notice/D239/paragraph/{p['number']}", MATCH, fixed
    if d == "D239-3":
        yield "141", 1, "notice/D239-3/paragraph/1", MATCH, fixed
    if d == "D239-2":
        yield "141", 1, "primary/D239-2/heading", MATCH, fixed
    if d == "D241":
        yield "131", 1, "primary/D241/note/unnumbered/1", DIFF, "判断料間で共有する月枠とコード別上限"
    if d in ("D205", "D256-2", "D256-3", "D270-2", "D274-2", "D294", "D324"):
        note = "1" if d == "D324" else "unnumbered/1"
        yield "131", 1, f"primary/{d}/note/{note}", MATCH, fixed


def reviewed(table, row, points):
    a = points[0]
    d = a["division"]
    if table == "frequency":
        for unit, limit, ref, label, reason in frequency_rules(a):
            if (row["unit"], row["limit"]) == (unit, limit):
                refs = (ref, "primary/D220/item/2") if d == "D220" else (ref,)
                if d == "D291-2":
                    refs += ("primary/D291-2/note/1",)
                if d == "D263-2":
                    refs += (note_id(d),)
                return label, refs, reason
        return
    b = points[1]
    if table == "exclusion_simultaneous" and row["direction"] == "3" and all(map(monthly_addition, points)):
        return DIFF, ("primary/D206/note/7", ADD_MONTH), "主加算の指定と同月全体への適用を同時方向3では保持しない"
    if table == "exclusion_month" and row["direction"] == "3" and all(map(monthly_addition, points)):
        return DIFF, ("primary/D206/note/7", ADD_MONTH), "同月方向3は主加算の指定を保持しない"
    if not all(p["kind"] == "base" for p in points):
        return
    result = last_pairs(table, row, points)
    if result:
        return result
    pair = tuple(sorted((d, b["division"])))
    if table == "exclusion_simultaneous":
        if pair in LIVER:
            return UNKNOWN, LIVER[pair], "方向未確定。告示の算定患者条件と通知の実施日起算3月包括・例外の適用順未確認"
        if row["direction"] == "3" and pair == ("D250", "D278") and any(
                p["item"] in ("dish", "otherEng") for p in points):
            return DIFF, ENG, "併施確定。方向3に主検査の指定なし"
        if row["direction"] == "3" and pair == ("D256", "D256"):
            if a["number"] != b["number"]:
                return DIFF, ("notice/D256/paragraph/2",), "別項の同時実施。方向3に主検査の指定なし"
            return UNKNOWN, ("notice/D256/paragraph/2", "notice/D256/paragraph/7"), "方向未確定。同一項内の独立撮影と変換を識別できない"
    if table == "exclusion_month":
        if d == b["division"] == "D241" and a["item"] != b["item"] and row["direction"] == "3":
            return SUSPECT, (note_id(d), notice_id(d, "unnumbered")), "混在月は項1指定。方向3では項2を選べる"
        if {d, b["division"]} == {"D265", "D265-2"} and row["direction"] in ("1", "2"):
            if points[int(row["direction"]) - 1]["division"] == "D265-2":
                return MATCH, ("primary/D265-2/note/unnumbered/1",), "同月、形状解析を残し曲率の別算定なし"
    if table == "inclusion" and row["unit"] == "3" and eye_child(d, b):
        return MATCH, (f"primary/{d}/note/unnumbered/1",), "同一眼で併施を確定した同時実施の子の別算定なし"
    if table == "exclusion_simultaneous" and row["direction"] == "3" and d == b["division"] == "D236":
        items = {a["item"], b["item"]}
        if items in ({"auditory"}, {"auditory", "steady"}):
            ref = "primary/D236/item/3/note" if len(items) == 1 else "notice/D236/paragraph/2"
            return DIFF, (ref,), "同時に異なる種類を実施。方向3は主検査の指定を保持しない"
    if table == "inclusion" and row["unit"] == "3" and d in CATHETER and b["division"] == "D220":
        if d != "D215" or a["item"] == "intravascularUltrasound":
            return UNKNOWN, CATHETER[d], "単位未確定。親に帰属する監視と同時の対応。独立目的・時間外の扱いが必要"


def additional(table, row, points):
    if not all(p["kind"] == "base" for p in points):
        return
    a = points[0]
    d = a["division"]
    if table == "frequency":
        if d == "D216-2" and row["unit"] == "131" and row["limit"] == 2:
            return DIFF, ("primary/D216-2/note/unnumbered/1",), "患者共有の月枠と方法別上限"
        if row["limit"] != 1:
            return
        if row["unit"] == "131" and (d, a["item"]) in MONTHLY:
            return MATCH, (MONTHLY[d, a["item"]],), "適格性確定後、一患者一施設同一コードの暦月上限のみ"
        if d == "D215" and row["unit"] == "121" and a["item"] in DOPPLER:
            return MATCH, ("primary/D215/item/4",), "同一方式・同一コードの日上限のみ"
        if row["unit"] == "141":
            if d == "D254":
                return MATCH, ("notice/D254/paragraph/1",), "同一患者・同一施設、一連確定後の同一コードのみ"
            if d == "D237" and a["item"] in ("portable", "pressure"):
                n = 1 if a["item"] == "portable" else 2
                return MATCH, (f"notice/D237/paragraph/{n}",), "連続測定を一連と確定した同一コードのみ"
            if d == "D288" and a["item"] in ("glucose", "detailed"):
                return MATCH, ("notice/D288/paragraph/1",), "同一負荷前後の測定を一連と固定、同一コードのみ"
        if d == "D220" and row["unit"] == "121" and a["item"] in (
                "monitorFirst", "monitorSecond", "monitorLater"):
            return MATCH, ("primary/D220/item/2",), "3時間超・日数枝確定後の同一コードの日上限のみ"
        return
    b = points[1]
    if table == "exclusion_day" and row["direction"] == "3":
        pair = tuple(sorted((d, b["division"])))
        if pair in DAY_PAIRS and ("D206" not in pair or any(p["item"] == "rightHeartCatheter" for p in points)):
            return DIFF, (DAY_PAIRS[pair],), "同日、方向3は主たる検査の指定を保持しない"
        if d != b["division"]:
            return
        if d == "D216-2" and a["item"] != b["item"]:
            return DIFF, ("notice/D216-2/paragraph/2",), "同日、主たる方法の指定がない"
        if d in ("D283", "D284") and a["item"] != b["item"]:
            return DIFF, (f"primary/{d}/note/unnumbered/1",), "同日、主たる一種類の指定がない"
        if d == "D220" and a.get("method") and b.get("method"):
            ref = ("notice/D220/paragraph/4",)
            if a["method"] != b["method"]:
                return DIFF, ref, "同日異方式。方向3は主たる方法の指定を保持しない"
            return UNKNOWN, ref + ("primary/D220/item/2", "notice/D220/paragraph/6",
                                   "notice/D220/paragraph/7"), "方向未確定。同一方式の別実施への主従適用、日数起算と時間通算の確認が必要"
    if table == "exclusion_simultaneous" and row["direction"] == "3":
        for parent, other in ((a, b), (b, a)):
            if parent["division"] == "D237" and parent["item"] in SLEEP and sleep_peer(other):
                n = SLEEP[parent["item"]]
                return MATCH, (f"notice/D237/paragraph/{n}",), "同時実施確定、二本体の併算定禁止のみ。優先指定なし"
    if table == "inclusion":
        if d == "D209" and b["division"] == "D208" and row["unit"] == "1":
            return MATCH, ("primary/D209/note/2", "notice/D209/paragraph/4"), "同一患者、負荷の一連・同日の心電図"
        if d == "D215" and a["item"] in ECHO and row["unit"] == "3" and (
                b["division"] == "D213" or b["division"] == "D208" and
                b["item"] in ("ecg12Lead", "ecg6Lead") or b["division"] == "D214" and
                b["item"].startswith("wave")):
            return MATCH, ("primary/D215/note/3", "notice/D215/paragraph/10"), "心臓超音波と同時記録した心電・心音・脈波・心機図に限定"


def assess(table, row, points):
    """各比較は全端点が直接対応し、特例がない場合に限る。"""
    if row["special"]:
        return UNKNOWN, (), "特例の発動条件未確認"
    if not all(points):
        return UNKNOWN, (), "本監査の直接対応集合にない端点"
    result = reviewed(table, row, points) or additional(table, row, points)
    if result:
        return result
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
    return UNKNOWN, (), "対象行に適用する条項未同定"


SUSPECT = "資料間の不一致の疑い"
BIOPSY_NOTICE = {"D415": 3, "D415-2": 1, "D415-3": 3, "D415-4": 3, "D415-5": 4, "D415-6": 2}
COLLECTION = {
    "D207": "notice/D207/paragraph/1", "D240": "notice/D240/paragraph/3",
    "D286": "primary/D286/note/2", "D286-2": "notice/D286-2/paragraph/1",
    "D287": "primary/D287/note/2", "D288": note_id("D288"), "D289": note_id("D289"),
}


def cross_section(table, row, divisions, points):
    """登録版の第1・4節端点は検体監査の対応付けを再利用。親子と優先方向は入れ替えない。"""
    d, e = divisions
    a, b = points
    if table == "inclusion" and row["unit"] == "3" and not row["special"]:
        if d in ("D412", "D412-2") and e in ("D208", "D215") and a and a["kind"] == "base":
            return DIFF, (notice_id(d, "unnumbered"),), "検体監査と同じ子区分への射影。生検への帰属は同時だけでは決まらない"
        if d in COLLECTION and e == "D400":
            ref = (COLLECTION[d],)
            if not all(points):
                return UNKNOWN, ref, "準用の検査と採血の対応未確認"
            if b["kind"] != "base":
                return UNKNOWN, ref, "採血本体の包括と乳幼児加算の扱い未確認"
            if a["kind"] == "base" and (d != "D240" or a["item"] == "ischemia"):
                return DIFF, ref, "検査に伴う採血本体。表の同時は検査への帰属を保持しない"
    if not all(points):
        if (d, e) == ("D215", "D415-2"):
            return UNKNOWN, (notice_id(e, 1),), "準用端点と生検に用いた超音波の対応未確認"
        return UNKNOWN, (), "相手節との端点対応未確認"
    if table == "exclusion_month" and (d, e) == ("D313", "D003"):
        return UNKNOWN, ("notice/D003/paragraph/4/u",), "診断補助又は病態把握と特例の対応未確認"
    if row["special"]:
        return UNKNOWN, (), "特例の発動条件未確認"
    if table == "exclusion_day" and row["direction"] == "2":
        if (d, e) == ("D007", "D231") and a["item"] == "glucose":
            return MATCH, (notice_id(e, 4),), "同日血中測定の別算定なし"
        if (d, e) == ("D000", "D296-3") and a["item"] in ("rapidAddition", "emergencyAddition") and b["kind"] == "note":
            return UNKNOWN, (notice_id(e, 4),), "単位未確定。加算算定時の除外を独立の同日検査に拡張する範囲"
    if table == "exclusion_month":
        if (d, e) == ("D313", "D007") and b["item"] == "lrg" and row["direction"] == "3":
            return DIFF, ("notice/D007/paragraph/46/i",), "同月併施を確定。方向3に主検査の指定なし"
        if (d, e) == ("D303", "D415-6"):
            return UNKNOWN, (notice_id(e, 2),), "単位未確定。同一生検から同月の独立実施への拡張根拠未確認"
    if table == "exclusion_simultaneous":
        if (d, e) == ("D012", "D296-3") and a["item"].endswith(".influenzaAntigen") and row["direction"] == "3":
            return DIFF, (notice_id(e, 5),), "一連の治療期間と同時の差。双方の併算定禁止"
        if e in BIOPSY_NOTICE and (d, e) in {
                ("D302", "D415"), ("D302", "D415-2"), ("D302", "D415-3"), ("D302", "D415-4"),
                ("D302", "D415-5"), ("D303", "D415-6"), ("D215", "D415-2")}:
            ref = (notice_id(e, BIOPSY_NOTICE[e]),)
            if d == "D215":
                return UNKNOWN, ref, "単位未確定。生検に用いた超音波と独立の同時実施の区別"
            if a["kind"] == b["kind"] == "base":
                if row["direction"] == "3":
                    return SUSPECT, ref, "生検の一環と確定。方向3では通知が別算定を除外する内視鏡側を選べる"
                if row["direction"] == "2":
                    return MATCH, ref, "生検に用いた同時の内視鏡本体に限定し生検側を採用"
    if table == "inclusion":
        if (d, e) == ("D231-2", "D007") and b["item"] == "glucose" and row["unit"] == "1":
            return MATCH, (notice_id(d, 4),), "同日血中測定の別算定なし"
        if row["unit"] == "3":
            if d in CATHETER and e == "D007" and b["item"] == "bloodGas":
                return UNKNOWN, CATHETER[d][:1], "単位未確定。検査への帰属と同時の対応"
            if (d, e) == ("D240", "D007") and a["item"] == "ischemia" and b["item"] in (
                    "potassium", "organicAcid/lactate"):
                return DIFF, (notice_id(d, 3),), "負荷に伴う測定と同時の差"
            if (d, e) == ("D414-2", "D295") and b["item"] == "ultrasound":
                return MATCH, (notice_id(d, 2),), "生検に用いた同時の超音波内視鏡加算のみ。主内視鏡は別"
    return UNKNOWN, (), "該当する節間条項未同定"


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


def primary_spans(pages):
    """本文の項・注・見出しから次の索引位置まで。語句探索専用。"""
    starts = {}
    for r in read_index("fee-index.json")["rows"]:
        if "D200" <= r["code"][:4] <= "D325":
            for a in [dict(r, path="heading"), *r.get("items", []), *r.get("notes", [])]:
                starts[a["page"], a["line"]] = r["code"], a["path"]
    spans = defaultdict(str)
    key = None
    for page, line, raw in numbered_lines(pages[193:210], 194):
        key = starts.get((page, line), key)
        if key:
            spans[key] += compact(raw)
    return spans


def reverse(ledger, index, confirmed, notice, pages):
    # 取りこぼしを避けるため規則ID全体を残す。区分だけのヒットは対応と数えない。
    from .fee_coverage import clause_paths
    modules = {r["module"] for r in ledger["rules"] if any(
        "D200" <= path[1][:4] <= "D325" for path in clause_paths(r))}
    raw = notice_spans(notice, read_index("notice-index.json"), "paragraph")
    paragraphs = {(d, str(n)): body for (d, n), body in raw.items()}
    primary = primary_spans(pages)
    terms = {"併施": ("併せ", "同時", "併用", "併算定", "同一日", "同日", "併施", "算定できない"),
             "選択": ("主たる", "いずれか"), "期間": ("月", "年", "一連", "回", "日につき", "週"),
             "包括": ("含まれる", "含む", "含め", "別に算定", "別途算定", "別に所定")}
    rows = {}
    for r in ledger["rules"]:
        if r["module"] not in modules:
            continue
        entry = rows.setdefault(r["id"], dict(locations=[], candidates={}, reviewed=confirmed[r["id"]]))
        if r["location"] not in entry["locations"]:
            entry["locations"].append(r["location"])
        for kind, d, *tail in clause_paths(r):
            if kind == "primary":
                body = primary.get((d, "/".join(tail)), "")
                hits = [k for k, words in terms.items() if any(w in body for w in words)]
                if hits:
                    entry.setdefault("primary_candidates", {})["/".join((d, *tail))] = hits
            if kind == "notice" and tail[0] == "paragraph":
                for start, end, text in paragraphs.get((d, tail[1]), []):
                    hits = [k for k, words in terms.items() if any(w in text for w in words)]
                    if hits:
                        entry.setdefault("notice_candidates", {})["/".join((d, tail[1]))] = (
                            start, end, hits)
            if d in index:
                entry["candidates"][d] = index[d]
    return rows


def further_searches(mapped, base, specimen):
    """第3節の直接対応端点から生成。相手節は検体監査で同定した有効端点を用いる。"""
    def select(d, *items):
        return [c for c in base[d] if not items or mapped[c]["item"] in items]

    def notes(d, number):
        return [c for c, p in mapped.items() if p["division"] == d and p["kind"] == "note"
                and p["number"] == number]

    def peers(d, *items):
        return [c for c, p in specimen.items() if p and p["division"] == d and (
            p["item"] in items if items else p["kind"] == "base")]

    def pairs(left, right):
        return sorted({tuple(sorted((x, y))) for x in left for y in right if x != y})

    sim, inc, month = "exclusion_simultaneous", "inclusion", "exclusion_month"
    # D287項1イ〜ホの測定を当該負荷の前後に固定した部分集合。
    for item, assays in (("gh", ["growthHormone"]), ("gonado", ["lh", "fsh"]),
                         ("tsh", ["tsh"]), ("prl", ["prolactin"]), ("acth", ["acth"])):
        yield BIOCHEM, inc, product(select("D287", item), peers("D008", *assays))
    # 内視鏡共通(12)アの別算定と逆向きの包括があるかを探索。
    fiber = base["D306"] + base["D308"] + base["D312"] + select("D313", "sigmoid", "transverse", "ascending")
    yield SCOPE_BIOPSY, inc, product(fiber, peers("D414"))
    yield "primary/D240/item/3", inc, product(select("D240", "ischemia"), peers("D007", "organicAcid/lactate"))
    yield notice_id("D240", 3), inc, product(select("D240", "ischemia"), peers("D007", "potassium", "organicAcid/lactate"))
    yield "primary/D288/item/1", inc, product(select("D288", "glucose"), peers("D007", "glucose"))
    for d, refs in CATHETER.items():
        parents = select(d, "intravascularUltrasound") if d == "D215" else base[d]
        yield refs[0], inc, product(parents, select("D207", "cardiacOutput") + peers("D007", "bloodGas"))
    yield notice_id("D206", 5), "frequency", [(c,) for c, p in mapped.items()
        if p["division"] == "D206" and p["kind"] == "note" and 1 <= p["number"] <= 5]
    yield notice_id("D261", 3), sim, pairs(notes("D261", 0), base["D263"])
    # D200(2) は三項条件。第三の検査も実施した入力に固定し、各対を別に検索する。
    yield notice_id("D200", 2), sim, pairs(select("D200", "functionalResidualCapacity"),
                                           select("D200", "lungVolumes") + select("D202", "tracerWashout"))
    sleep = [c for c in base["D237"] if mapped[c]["item"] in SLEEP]
    yield "+".join(notice_id("D237", n) for n in (3, 4, 5)), sim, pairs(sleep, base["D239"])
    yield notice_id("D241", "unnumbered"), month, combinations(sorted(base["D241"]), 2)
    yield notice_id("D200", 4), inc, product(select("D200", "separateLungFunction"),
        [c for c in base["D200"] if mapped[c]["item"] != "separateLungFunction"] + base["D201"])
    yield "primary/D206/note/7", month, combinations(sorted(c for c, p in mapped.items()
                                                           if monthly_addition(p)), 2)
    yield ECG, sim, pairs(select("D208", "latePotential"), base["D208"])
    yield notice_id("D210-4", 2), sim, pairs(base["D210-4"], base["D208"] + base["D209"] +
                                           base["D210"] + base["D211"])
    yield notice_id("D225-4", 4), sim, pairs(base["D225-4"], base["D208"])
    yield notice_id("D214", 4), sim, pairs(select("D214", "vascularDistensibility"), base["D214"])
    echo = [c for c in base["D215"] if mapped[c]["item"] in ECHO]
    yield "primary/D215/note/3", inc, product(echo, base["D208"] + base["D213"] + base["D214"])
    yield notice_id("D215", 11), inc, product(echo, notes("D215", 2))
    yield notice_id("D215", 14), sim, pairs(select("D215", "fetalEcho"), select("D215", "fetalDoppler"))
    yield notice_id("D215", 15), sim, pairs(select("D215", "stressEcho"), base["D211"])
    yield "primary/D215/note/6", inc, product(select("D215", "intravascularUltrasound"), base["D324"])
    yield notice_id("D236", 1), inc, product(base["D236"], base["D235"])
    yield notice_id("D240", 1), inc, product(select("D240", "tensilon"), base["D264"])
    yield notice_id("D273", 1), sim, pairs(base["D257"], base["D273"])
    yield notice_id("D296-2", "unnumbered"), sim, pairs(base["D296-2"], base["D298"])
    yield notice_id("D311-2", "unnumbered"), sim, pairs(base["D311"], base["D311-2"])
    yield note_id("D318"), inc, product(base["D318"], base["D317"] + base["D317-2"])
    for ref in ("primary/D310/note/1", notice_id("D310", 3)):
        yield ref, sim, combinations(sorted(base["D310"]), 2)
    yield notice_id("D313", 3), sim, pairs(select("D313", "colonCapsule"), base["D313"])
    for d, n, k in (("D310", 5, 2), ("D313", 7, 4)):
        yield notice_id(d, n), inc, product(notes(d, k), base["D308"])
    for d, ref in COLLECTION.items():
        parents = select(d, "ischemia") if d == "D240" else base[d]
        yield ref, inc, product(parents, peers("D400"))
    yield notice_id("D231", 4), "exclusion_day", pairs(base["D231"], peers("D007", "glucose"))
    yield notice_id("D231-2", 4), inc, product(base["D231-2"], peers("D007", "glucose"))
    yield notice_id("D296-3", 4), "exclusion_day", pairs(notes("D296-3", 0),
        peers("D000", "rapidAddition", "emergencyAddition"))
    yield notice_id("D296-3", 5), sim, pairs(base["D296-3"], [
        c for c in peers("D012") if specimen[c]["item"].endswith(".influenzaAntigen")])
    for c in base["D287"]:
        p = mapped[c]
        yield f"primary/D287/item/{p['number']}", "frequency", [(c,)]
        if p["item"] == "gh":
            yield "primary/D287/item/1/note", "frequency", [(c,)]
    for d, ref in (
            ("D217", note_id("D217")), ("D217", notice_id("D217", 1)),
            ("D219", notice_id("D219", 2)), ("D219", "primary/D219/heading"),
            ("D231", notice_id("D231", 3)), ("D231-2", "primary/D231-2/heading"),
            ("D235-2", "primary/D235-2/heading"), ("D239-4", notice_id("D239-4", 1)),
            ("D239-2", notice_id("D239-2", "unnumbered")), ("D254", "primary/D254/heading"),
            ("D260", notice_id("D260", "unnumbered")), ("D263-2", note_id("D263-2")),
            ("D270-2", notice_id("D270-2", 2)), ("D274-2", notice_id("D274-2", "unnumbered")),
            ("D282-4", note_id("D282-4")), ("D282-4", notice_id("D282-4", "unnumbered")),
            ("D291-2", "primary/D291-2/note/1"), ("D298", "primary/D298/heading"),
            ("D215-2", notice_id("D215-2", "unnumbered")), ("D215-3", notice_id("D215-3", 1)),
            ("D223-2", notice_id("D223-2", 1)), ("D265-2", notice_id("D265-2", 2))):
        yield ref, "frequency", product(base[d])
    for d, number, n in (("D239", 3, None), ("D239", 4, None), ("D250", 1, None), ("D250", 2, None),
                         ("D291", 1, None), ("D291", 2, None), ("D236-2", 2, 2),
                         ("D244", 4, 6), ("D244", 5, 7), ("D222", 1, 1), ("D239", 1, 1),
                         ("D239", 2, 2)):
        ref = notice_id(d, n) if n else f"primary/{d}/item/{number}"
        yield ref, "frequency", [(c,) for c in base[d] if mapped[c].get("number") == number
                                 and mapped[c]["item"] != "tinnitus"]
    for d, n, item in (("D207", 2, "flapBloodFlow"), ("D215", 7, "tomographyHomeVisit"),
                       ("D244", 5, "simple"), ("D285", 11, "screening"),
                       ("D258-3", 1, "macular"), ("D258-3", 2, "fullField")):
        yield notice_id(d, n), "frequency", product(select(d, item))
    for n in (1, 2, 3):
        yield notice_id("D258-2", n), "frequency", product(base["D258-2"])


    # 回数、同一実施内の上限、部位・方式のまとめ。ヒットは単位の一致を保証しない。
    for d, ref in (
        ("D209", notice_id("D209", 1)), ("D211", "primary/D211/note/1"),
        ("D213", notice_id("D213", "unnumbered")), ("D225", note_id("D225")),
        ("D226", note_id("D226")), ("D230", "primary/D230/note/2"), ("D230", notice_id("D230", 2)),
        ("D256", notice_id("D256", 1)), ("D256-3", notice_id("D256-3", "unnumbered")),
        ("D257", notice_id("D257", 1)), ("D258", notice_id("D258", "unnumbered")),
        ("D259", notice_id("D259", 1)), ("D261", notice_id("D261", 2)), ("D262", notice_id("D262", 1)),
        ("D264", notice_id("D264", 1)), ("D290", notice_id("D290", "unnumbered")),
        ("D292", "primary/D292/note/2"), ("D292", "primary/D292/note/3"),
        ("D293", note_id("D293")), ("D217", "clarification/r08-05/question/15"),
        ("D235", notice_id("D235", 2))):
        yield ref, "frequency", product(base[d])
    for n in (4, 6):
        yield notice_id("D291", n), "frequency", [(c,) for c in base["D291"]
                                                   if mapped[c].get("site_rule") == n]
    for d, num, ref in (("D235", 1, "primary/D235/note/1"), ("D250", 0, note_id("D250")),
                        ("D216", 0, note_id("D216")), ("D238", 3, notice_id("D238", 2)),
                        ("D261", 0, notice_id("D261", 4))):
        yield ref, "frequency", [(c,) for c in notes(d, num) if d != "D250" or mapped[c]["item"] == "load"]
    yield notice_id("D238", 1), "frequency", product(select("D238", "1"))
    yield "primary/D207/item/3/note/2", "frequency", product(select("D207", "cardiacOutput"))
    yield "primary/D207/item/4", "frequency", product(select("D207", "endothelialFunction"))
    yield notice_id("D220", 7), "frequency", product(base["D220"])
    for ref in ("primary/D214/note/1", notice_id("D214", 2), notice_id("D214", 3)):
        yield ref, "frequency", [(c,) for c in base["D214"] if mapped[c]["item"].startswith("wave")]
    for d in ("D205", "D238", "D241", "D294"):
        yield "notice/ch2-part3-section3/general/1", "frequency", product(base[d])
    for d in ("D200", "D201", "D202", "D203"):
        yield "notice/ch2-part3-section3-subsection1/general/2/2/c", "frequency", product(base[d])
    yield notice_id("D289", 1), inc, product(select("D289", "gastric"), peers("D400"))
    yield notice_id("D215", 19) + "+" + notice_id("D215", "19/i"), inc, product(
        base["D206"], select("D215", "intravascularUltrasound"))
    yield notice_id("D261", 3), sim, pairs(base["D261"], base["D263"])
    yield notice_id("D256", 7), sim, pairs(select("D256", "analog"), select("D256", "digital"))
    yield notice_id("D215", 2), sim, [(x, y) for x, y in combinations(sorted(base["D215"]), 2)
                                      if mapped[x]["item"] != mapped[y]["item"]]
    for n in (12, 13):
        yield notice_id("D215", n), sim, pairs(select("D215", "mMode"), [
            c for c in base["D215"] if mapped[c].get("number") == 2])
    yield notice_id("D313", 2), sim, pairs(select("D313", "colonCapsule"), base["D313"])
    eyes = [c for d, codes in base.items() if "D255" <= d < "D282-3" for c in codes]
    for ref in ("primary/ch2-part3-section3-subsection7/general/1", notice_id("D282-3", 1),
                notice_id("D282-3", 2)):
        yield ref, month, pairs(eyes, base["D282-3"])
    for ref in ("primary/ch2-part3-section3-subsection7/general/2",
                "notice/ch2-part3-section3-subsection7/general/unnumbered"):
        yield ref, "frequency", [(c,) for c in eyes if mapped[c].get("myopia")]


def reverse_cases(mapped, tables, specimen=None, origins=None):
    """表の有無に依存せず、確認した条項から期待する端点を生成する。"""
    base = defaultdict(list)
    for code, p in mapped.items():
        if p["kind"] == "base":
            base[p["division"]].append(code)
    specimen = specimen or {}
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
    for (left, right), ref in DAY_PAIRS.items():
        pairs = [tuple(sorted((a, b))) for a in base[left] for b in base[right]
                 if left != "D206" or mapped[a]["item"] == "rightHeartCatheter"]
        searches.append((ref, "exclusion_day", pairs))
    searches.append(("notice/D216-2/paragraph/2", "exclusion_day", combinations(sorted(base["D216-2"]), 2)))
    searches.append(("primary/D216-2/note/unnumbered/1", "frequency", product(base["D216-2"])))
    for (d, item), ref in MONTHLY.items():
        searches.append((ref, "frequency", [(c,) for c in base[d] if mapped[c]["item"] == item]))
    searches.append(("primary/D215/item/4", "frequency",
                     [(c,) for c in base["D215"] if mapped[c]["item"] in DOPPLER]))
    searches.append(("primary/D215/note/5", "inclusion",
                     product([c for c in base["D215"] if mapped[c]["item"] == "intravascularUltrasound"],
                             base["D220"])))
    for d in ("D283", "D284", "D220"):
        ref = "notice/D220/paragraph/4" if d == "D220" else f"primary/{d}/note/unnumbered/1"
        searches.append((ref, "exclusion_day", combinations(sorted(base[d]), 2)))
    for ref in ("primary/D209/note/2", "notice/D209/paragraph/4"):
        searches.append((ref, "inclusion", product(base["D209"], base["D208"])))
    searches.append(("notice/D254/paragraph/1", "frequency", product(base["D254"])))
    searches.append(("primary/D220/item/2", "frequency",
                     product([c for c in base["D220"] if mapped[c]["item"] != "monitorHour"])))
    searches.append(("notice/D288/paragraph/1", "frequency",
                     product([c for c in base["D288"] if mapped[c]["item"] in ("glucose", "detailed")])))
    searches.append(("notice/D215/paragraph/10", "inclusion",
                     product([c for c in base["D215"] if mapped[c]["item"] in ECHO],
                             base["D208"] + base["D213"] + base["D214"])))
    for c in base["D237"]:
        item = mapped[c]["item"]
        if item in SLEEP:
            searches.append((f"notice/D237/paragraph/{SLEEP[item]}", "exclusion_simultaneous",
                             [tuple(sorted((c, x))) for x, p in mapped.items()
                              if p["kind"] == "base" and sleep_peer(p)]))
        elif item in ("portable", "pressure"):
            n = 1 if item == "portable" else 2
            searches.append((f"notice/D237/paragraph/{n}", "frequency", [(c,)]))
    eyes = [c for d, codes in base.items() if "D255" <= d < "D282-3" for c in codes]
    searches.append(("notice/D282-3/paragraph/5", "exclusion_month",
                     [tuple(sorted(pair)) for pair in product(eyes, base["D282-3"])]))
    for (left, right), source in MAIN_SIMULTANEOUS.items():
        if left == right:
            pairs = [(x, y) for x, y in combinations(sorted(base[left]), 2)
                     if mapped[x]["item"] != mapped[y]["item"]]
        else:
            pairs = [tuple(sorted((x, y))) for x, y in product(base[left], base[right])
                     if left != "D286" or mapped[x].get("renal")]
        searches.append((notice_id(*source), "exclusion_simultaneous", pairs))
    searches.append((notice_id("D318", "unnumbered"), "inclusion",
                     product(base["D318"], base["D317"] + base["D317-2"])))
    searches.append((notice_id("D247", "unnumbered"), "exclusion_month",
                     combinations(sorted(c for c in base["D247"] if mapped[c]["item"] in ("spontaneous", "evoked")), 2)))
    searches.append((notice_id("D237", 6), "exclusion_month",
                     combinations(sorted(c for c in base["D237"] if mapped[c]["item"] in SLEEP), 2)))
    searches.append(("primary/D215/note/4", "exclusion_simultaneous", combinations(sorted(
        c for c in base["D215"] if mapped[c]["item"] in ("continuousCerebralDoppler", "mappingCerebralDoppler")), 2)))
    for (left, right), refs in LIVER.items():
        for ref in refs:
            searches.append((ref, "exclusion_simultaneous",
                             [tuple(sorted(pair)) for pair in product(base[left], base[right])]))
    for ref in ENG:
        searches.append((ref, "exclusion_simultaneous",
                         [tuple(sorted((x, y))) for x in base["D250"] if mapped[x]["item"] in ("dish", "otherEng")
                          for y in base["D278"]]))
    searches.append(("notice/D256/paragraph/2", "exclusion_simultaneous",
                     [(x, y) for x, y in combinations(sorted(base["D256"]), 2)
                      if mapped[x]["number"] != mapped[y]["number"]]))
    units = defaultdict(set)
    for c, p in mapped.items():
        for unit, _, ref, _, _ in frequency_rules(p):
            units[ref, c].add(unit)
    for ref, c in units:
        searches.append((ref, "frequency", [(c,)]))
    for d, refs in CATHETER.items():
        for ref in refs:
            if ref != "primary/D215/note/5":
                parents = [c for c in base[d] if d != "D215" or mapped[c]["item"] == "intravascularUltrasound"]
                searches.append((ref, "inclusion", product(parents, base["D220"])))
    for d in EYE_CHILDREN:
        children = [c for c, point in mapped.items() if point["kind"] == "base" and eye_child(d, point)]
        searches.append((f"primary/{d}/note/unnumbered/1", "inclusion", product(base[d], children)))
    searches.append(("primary/D241/note/unnumbered/1", "exclusion_month", combinations(sorted(base["D241"]), 2)))
    searches.append(("primary/D265-2/note/unnumbered/1", "exclusion_month",
                     [tuple(sorted(pair)) for pair in product(base["D265-2"], base["D265"])]))
    searches.append(("notice/D239-3/paragraph/3", "exclusion_simultaneous",
                     [tuple(sorted(pair)) for pair in product(base["D239-3"], base["D250"] + base["D255"])]))
    addons = sorted(c for c, p in mapped.items() if monthly_addition(p))
    searches.append((ADD_MONTH, "exclusion_month", combinations(addons, 2)))
    searches.append(("primary/D292/note/1", "exclusion_simultaneous",
                     combinations(sorted(base["D292"] + base["D293"]), 2)))
    auditory = [c for c in base["D236"] if mapped[c]["item"] == "auditory"]
    steady = [c for c in base["D236"] if mapped[c]["item"] == "steady"]
    searches.append(("primary/D236/item/3/note", "exclusion_simultaneous", combinations(sorted(auditory), 2)))
    searches.append(("notice/D236/paragraph/2", "exclusion_simultaneous",
                     [tuple(sorted(pair)) for pair in product(auditory, steady)]))
    searches.extend(further_searches(mapped, base, specimen))
    # 由来だけを確認した準用は単価対応の集合へ入れない。
    origins = origins or {}
    for c, ref in origins.items():
        searches.append((ref, "frequency", [(c,)]))
    hits = defaultdict(list)
    for table in tables:
        for i, row in enumerate(tables[table], 1):
            if all(c in mapped or c in origins or specimen.get(c) for c in row["codes"]):
                pair = tuple(row["codes"])
                if table.startswith("exclusion"):
                    pair = tuple(sorted(pair))
                hits[table, pair].append(i)
    result = []
    for ref, table, pairs in searches:
        for pair in pairs:
            found = hits[table, pair]
            if table == "frequency" and (ref, pair[0]) in units:
                found = [i for i in found if tables[table][i-1]["unit"] in units[ref, pair[0]]]
            if ref == "primary/D220/item/2":
                found = [i for i in found if tables[table][i-1]["unit"] == "121"]
            if ref in ("notice/D237/paragraph/1", "notice/D237/paragraph/2"):
                found = [i for i in found if tables[table][i-1]["unit"] == "141"]
            reason = "対象表に対応行なし。個別の発動条件・収載意図未確認"
            if table == "frequency":
                reason = "当該検査の回数行なし。履歴単位・収載意図未確認"
            if ref in (notice_id("D257", 3), notice_id("D273", 3)):
                reason = "再検査1回。準用と近視薬条件・収載意図未確認"
            if ref == notice_id("D206", 5):
                reason = "左右同時の加算共有。コード別回数への射影と収載意図未確認"
            if ref == notice_id("D261", 3):
                reason = "初回・処方・年齢・薬剤前後の適用と収載意図未確認"
            if ref in ("primary/D240/item/3", "primary/D288/item/1"):
                reason = "負荷の一環とした場合に包括。別の測定・収載意図未確認"
            if ref == BIOCHEM:
                reason = "負荷前後に帰属する測定のみ。包括の収載意図未確認"
            if ref == SCOPE_BIOPSY:
                reason = "別算定を妨げる包括を検索。行なしから別算定や臓器数を導かない"
            if ref == notice_id("D200", 2):
                reason = "三項同時実施を固定した対。二項だけでは発動せず収載意図未確認"
            if ref == notice_id("D211-2", 2):
                reason = "負荷の一連に帰属する場合に限り包括。対応行なし、収載意図未確認"
            if ref == notice_id("D237-2", 3):
                reason = "併施時の主検査選択。適格な同時実施の成立と収載意図未確認"
            if ref == notice_id("D258-3", 3):
                reason = "併施時の主検査選択。両方式の適格性と収載意図未確認"
            if ref == notice_id("D236", 1):
                reason = "同時記録を仮定すると脳波の別算定不可。収載意図未確認"
            if any(mapped.get(c, {}).get("myopia") for c in pair):
                reason = "近視進行抑制薬関連端点の適格性・併施条件と収載意図未確認"
            if ref in (ADD_MONTH, "primary/D206/note/7"):
                reason = "主加算の患者共有月枠。別表の同時背反では月全体を確認できない。収載意図未確認"
            if ref == "notice/D239-3/paragraph/3":
                reason = "一連の眼振・眼底検査への該当と特例・収載意図未確認"
            if ref in (notice_id("D215", 2), notice_id("D215", 12), notice_id("D215", 13)):
                reason = "部位、同時併用、読替対象の確定と収載意図未確認"
            if ref == notice_id("D310", 5):
                reason = "留置術加算と胃内視鏡の包括を検索。適用場面、代替表現と収載意図未確認"
            if ref.startswith("notice/D215/paragraph/19+notice/D215/paragraph/19/i"):
                reason = "左右カテーテルの併施条件と本体・加算の区別、収載意図未確認"
            if ref in ("primary/ch2-part3-section3-subsection7/general/1", notice_id("D282-3", 1),
                       notice_id("D282-3", 2), "notice/D282-3/paragraph/5"):
                reason = "受診目的・例外と月単位の対応未確認。収載意図未確認"
            if ref.startswith("notice/D237/") and table == "exclusion_simultaneous":
                reason = "同時・両本体適格を仮定した併算定禁止に対応行なし。収載意図未確認"
            result.append(dict(clause=ref, codes=pair, table=table, lines=found,
                               projection="準用由来" if pair[0] in origins else "直接対応",
                               status="判定は行別報告参照" if found else UNKNOWN,
                               reason="" if found else reason))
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
        if p and r.division == "D220":
            method_name, = [name for name in MONITORS if r.name.startswith(name)]
            p = dict(p, method=method_name)
        stats["mapping"][method] += 1
        if p and r.division == "D291":
            if r.name.startswith("皮内反応"):
                p = dict(p, site_rule=4)
            if r.name.startswith(("薬物光線", "ＭＥＤ")):
                p = dict(p, site_rule=6)
        if p and r.division == "D286":
            p = dict(p, renal=r.name.startswith("腎"))
        if p and "近視進行抑制薬" in r.name:
            p = dict(p, myopia=True)
        if p and r.division == "D231-2":
            p = dict(p, clinic="診療所" in r.name)
        report[c] = dict(master=asdict(r), method=method, point=p)
        if method == "準用の由来":
            source = origin(r)
            if source:
                n, page, basis = source
                ref = n if n.startswith("notice/") else f"notice/{r.division}/paragraph/{n}"
                require(any(x["id"] == ref for x in ledger["rules"]), ref)
                report[c]["origin"] = dict(clause=ref, page=page, basis=basis,
                                            target=r.ref_division, item=r.ref_item)
            elif r.division == "D289" and "インジゴカルミン" in r.name:
                report[c]["origin_candidates"] = ["notice/D317/paragraph/3", "notice/D317-2/paragraph/3"]
                report[c]["origin_issue"] = "444・445頁は項2。準用欄の項1との対応未確定"
            stats["origin"]["由来確認" if source else UNKNOWN] += 1
        if p:
            mapped[c] = p
            report[c]["attributes"] = {"outpatient": MATCH if r.in_out in ("0", "2") else UNKNOWN}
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
    frequencies = defaultdict(list)
    ids = defaultdict(set)
    for r in ledger["rules"]:
        ids[r["id"]].add(r["location"])
    index = defaultdict(Counter)
    confirmed = defaultdict(list)
    scope = {c: section(r) for c, r in records.items()}
    names_file = LOCAL / "inventory/specimen-reviewed-names.json"
    reviewed_names = {(r["division"], r["number"]): {
        normalized_name(n): i for n, i in r["names"].items()}
        for r in (read_index(names_file.name) if names_file.exists() else [])}
    specimen = {c: correspondence(records[c], points, reviewed_names)[0]
                for c in records if scope.get(c) in ("第1節", "第4節")}
    endpoints = set()
    groups = defaultdict(list)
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
            elif peer in ("第1節", "第4節"):
                label, refs, reason = cross_section(table, row, [records[c].division for c in codes],
                                                    [mapped.get(c) or specimen.get(c) for c in codes])
            else:
                label, refs, reason = assess(table, row, [mapped.get(c) for c in codes])
            if table == "frequency":
                m = bio[codes[0]]
                comparison = "上限欄0" if not m.max_count else (
                    "数値同じ" if m.max_count == row["limit"] else "数値異なる")
                row["master_cap"] = dict(count=m.max_count, handling=m.max_count_handling,
                                         comparison=comparison)
                stats["frequency/master"][comparison] += 1
            issue = None
            if label == UNKNOWN:
                if peer == "節内" and table == "exclusion_month" and any(
                        bio[c].division == "D282-3" for c in codes):
                    refs = ("notice/D282-3/paragraph/5",)
                    preferred = (bio[codes[int(row["direction"]) - 1]].division
                                 if row["direction"] in ("1", "2") else "指定なし")
                    reason = f"優先{preferred}。例外時の採否反転と特例の対応、別目的受診への月内拡張未確認"
                if peer == "節内" and table == "exclusion_simultaneous" and all(
                        bio[c].division in RI for c in codes):
                    refs = ("primary/D292/note/1", "primary/D292/note/2", "primary/D292/note/3",
                            "primary/D293/note/unnumbered/1")
                    reason = "同一RI・複数日一連と同時の関係、核種差と特例の発動条件未確認"
                if peer == "節内" and table == "exclusion_simultaneous":
                    ds = {bio[c].division for c in codes}
                    if ds in ({"D239-3", "D250"}, {"D239-3", "D255"}):
                        refs = ("notice/D239-3/paragraph/3",)
                        reason = "眼振・眼底を一連で検査した場合の包括と同時・特例の対応未確認"
                    if "D237" in ds:
                        for c, other in (codes, codes[::-1]):
                            p = mapped.get(c, {})
                            if bio[c].division == "D237" and p.get("item") in SLEEP and bio[other].division in (
                                    "D235", "D215", "D208", "D209", "D213"):
                                refs = (f"notice/D237/paragraph/{SLEEP[p['item']]}",)
                                reason = "準用・加算等の端点を本体の同時制限に含めるか未確認"
                if peer == "節内" and table == "frequency":
                    d = bio[codes[0]].division
                    if d in ("D215-2", "D215-3"):
                        n = "unnumbered" if d == "D215-2" else "1"
                        refs = (f"notice/{d}/paragraph/{n}",)
                        reason = "3月1回の原則と医学的必要性・記載要件に対する特例の対応未確認"
                    if d in ("D255-2", "D265-2"):
                        refs = (f"primary/{d}/note/unnumbered/1",)
                        if d == "D265-2":
                            refs += ("notice/D265-2/paragraph/2",)
                        reason = "月1回と上限欄2。片側・術前後等と特例の対応未確認"
                if peer == "節内" and table == "inclusion":
                    parent, child = [bio[c].division for c in codes]
                    if parent in CATHETER and child in ("D207", "D225", "D226", "D230") and (
                            parent != "D215" or mapped.get(codes[0], {}).get("item") == "intravascularUltrasound"):
                        refs = CATHETER[parent][:1]
                        if child == "D207":
                            reason = "単位未確定。心拍出量測定への帰属、挿入加算の範囲と同時との対応"
                        else:
                            reason = "脈圧測定・諸監視と個別圧測定の対応未確認。肺動脈圧は通知D230(3)(4)も要区別"
                    if (parent, child) == ("D215", "D324"):
                        refs = ("primary/D215/note/6",)
                        reason = "単位未確定。同月と同時の差。逆方向の算定条件も要確認"
                    if parent == "D200" and child in ("D200", "D201"):
                        refs = ("notice/D200/paragraph/4",)
                        reason = "単位未確定。左右別検査の構成部分と独立した同時実施の区別"
                    if (parent, child) == ("D256-3", "D256"):
                        refs = ("primary/D256-3/note/unnumbered/1", "primary/D256/note/2")
                        reason = "広角加算の帰属未確認"
                if peer == "節内" and table == "inclusion" and mapped.get(codes[0], {}).get("item") in ECHO:
                    child = bio[codes[1]].division
                    if child in ("D208", "D213", "D214"):
                        refs = ("primary/D215/note/3", "notice/D215/paragraph/10")
                        reason = "同時記録の列挙対象にこの方式・準用を含めるか未確認"
                if peer == "節内" and not refs:
                    candidate = (remaining_frequency(bio[codes[0]], row) if table == "frequency"
                                 else remaining_pair(table, [bio[c] for c in codes]))
                    if candidate:
                        refs, reason = candidate
                if row["special"]:
                    issue = "特例未確定"
                elif not all(c in mapped or specimen.get(c) for c in codes):
                    issue = "コード未対応"
                elif reason.startswith("単位未確定"):
                    issue = "単位未確定"
                elif reason.startswith("方向未確定"):
                    issue = "方向未確定"
                else:
                    issue = "条項未同定"
                stats[table + "/issues"][issue] += 1
                if peer == "節内":
                    stats[table + "/internal_issues"][issue] += 1
            if peer == "節内":
                items = tuple((bio[c].division, bio[c].item, mapped.get(c, {}).get("item"),
                               mapped.get(c, {}).get("method")) for c in codes)
                groups[table, items, row.get("unit"), row.get("limit"), row.get("direction"),
                       row["special"], label, issue, refs, reason].append(i)
            for ref in refs:
                require(ids[ref], f"台帳に条項なし {ref}")
                confirmed[ref].append([table, i])
            stats[table][label] += 1
            detail = (row.get("unit"), row.get("limit"), row.get("direction"), row["special"])
            stats[table + "/unit-limit-direction-special"][str(detail)] += 1
            stats[table + "/" + peer][label] += 1
            if table == "frequency":
                frequencies[codes[0]].append(dict(
                    unit=row["unit"], limit=row["limit"], special=row["special"],
                    label=label, reason=reason, clauses={ref: sorted(ids[ref]) for ref in refs},
                    lines=[x["line"] for x in row["rows"]]))
            output.append(json.dumps(dict(row, peer=peer, issue=issue, label=label, reason=reason,
                                          clauses={ref: sorted(ids[ref]) for ref in refs}),
                                     ensure_ascii=False, separators=(",", ":")) + "\n")
        _write(OUT / (table + ".jsonl"), "".join(output))
    fee = read_index("fee-index.json")["rows"]
    primary_pages = {a["code"]: [a["page"], b["page"]] for a, b in zip(fee, fee[1:])}
    review(report, records, frequencies, ids, primary_pages)
    for field in ("age", "facility", "count", "handling"):
        stats[field] = Counter(report[c]["attributes"][field] for c in mapped)
        stats[field + "/reason"] = Counter(report[c]["attribute_review"][field]["reason"] for c in mapped)
    save("mapping.json", report)
    keys = ("table", "items", "unit", "limit", "direction", "special", "label", "issue", "refs", "reason")
    grouped = []
    for k, lines_in_group in groups.items():
        group = dict(zip(keys, k), lines=lines_in_group)
        group["locations"] = {ref: sorted(ids[ref]) for ref in group["refs"]}
        if group["issue"] and not group["refs"]:
            stats["未着手群"][group["table"]] += 1
            stats["未着手件数"][group["table"]] += len(lines_in_group)
        grouped.append(group)
    save("groups.json", grouped)
    save("recheck.json", recheck(grouped, pages, notice, DAY))
    save("endpoints.json", {c: [r.division, r.in_out] for c, r in records.items()
                            if c in endpoints})
    save("specimen-endpoints.json", {c: specimen[c] for c in sorted(endpoints & specimen.keys())})
    save("december.json", december(snapshot, lines))
    origins = {c: r["origin"]["clause"] for c, r in report.items()
               if r.get("origin", {}).get("clause") in (notice_id("D257", 3), notice_id("D273", 3))}
    cases = reverse_cases(mapped, tables, specimen, origins)
    inventory = reverse(ledger, index, confirmed, notice, pages)
    for i, case in enumerate(cases, 1):
        inventory[case["clause"]].setdefault("searches", []).append(i)
    for key, entry in inventory.items():
        if "searches" in entry:
            stage = "端点検索あり"
        elif key in SCREEN:
            stage = SCREEN[key]
        elif "primary_candidates" in entry or "notice_candidates" in entry:
            stage = "語句候補のみ"
        else:
            stage = "未選別"
        if key in ENDPOINT_REVIEW:
            entry["endpoint_review"] = ENDPOINT_REVIEW[key]
        entry["stage"] = stage
        stats["reverse"][stage] += 1
    stats["検索結果"].update("行あり" if x["lines"] else "対応行なし" for x in cases)
    stats["対応行なし"].update(x["table"] for x in cases if not x["lines"])
    save("reverse-cases.json", cases)
    save("reverse.json", inventory)
    save("summary.json", stats)
    print(OUT / "summary.json")


if __name__ == "__main__":
    main()
