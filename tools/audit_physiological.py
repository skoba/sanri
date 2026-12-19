"""第3節の基準日照合。公開するのは比較規則だけで、結果はローカルに置く。"""

from collections import Counter, defaultdict
from dataclasses import asdict
import json
from itertools import combinations, product

from .audit_specimen import DAY, code_kind, registered_snapshot, table_rows
from .fee_ledger import load_lean, primary_key, read_index
from .r08_inventory import compact, notice_spans, numbered_lines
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
            return UNKNOWN, ref, "方向未確定。同一方式の時間・日数枝間に主従選択を適用できるか未確認"
    if table == "exclusion_simultaneous" and row["direction"] == "3":
        for parent, other in ((a, b), (b, a)):
            if parent["division"] == "D237" and parent["item"] in SLEEP and sleep_peer(other):
                n = SLEEP[parent["item"]]
                return MATCH, (f"notice/D237/paragraph/{n}",), "同時実施確定、二本体の併算定禁止のみ。優先指定なし"
    if table == "inclusion":
        if d == "D215" and a["item"] == "intravascularUltrasound" and b["division"] == "D220":
            return UNKNOWN, ("primary/D215/note/5",), "単位未確定。検査への帰属と同時との対応"
        if d == "D209" and b["division"] == "D208" and row["unit"] == "1":
            return MATCH, ("primary/D209/note/2", "notice/D209/paragraph/4"), "同一患者、負荷の一連・同日の心電図"
        if d == "D215" and a["item"] in ECHO and row["unit"] == "3" and (
                b["division"] == "D213" or b["division"] == "D208" and
                b["item"] in ("ecg12Lead", "ecg6Lead") or b["division"] == "D214" and
                b["item"].startswith("wave")):
            return MATCH, ("notice/D215/paragraph/10",), "心臓超音波と同時記録した心電・心音・脈波・心機図に限定"


def assess(table, row, points):
    """各比較は全端点が直接対応し、特例がない場合に限る。"""
    if row["special"]:
        return UNKNOWN, (), "特例の発動条件未確認"
    if not all(points):
        return UNKNOWN, (), "本監査の直接対応集合にない端点"
    result = additional(table, row, points)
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
    hits = defaultdict(list)
    for table in tables:
        for i, row in enumerate(tables[table], 1):
            if all(c in mapped for c in row["codes"]):
                pair = tuple(row["codes"])
                if table.startswith("exclusion"):
                    pair = tuple(sorted(pair))
                hits[table, pair].append(i)
    result = []
    for ref, table, pairs in searches:
        for pair in pairs:
            found = hits[table, pair]
            if ref == "primary/D220/item/2":
                found = [i for i in found if tables[table][i-1]["unit"] == "121"]
            if ref in ("notice/D237/paragraph/1", "notice/D237/paragraph/2"):
                found = [i for i in found if tables[table][i-1]["unit"] == "141"]
            reason = "対象表に対応行なし。個別の発動条件・収載意図未確認"
            if ref == "notice/D282-3/paragraph/5":
                reason = "受診目的・例外と月単位の対応未確認。収載意図未確認"
            if ref.startswith("notice/D237/") and table == "exclusion_simultaneous":
                reason = "同時・両本体適格を仮定した併算定禁止に対応行なし。収載意図未確認"
            result.append(dict(clause=ref, codes=pair, table=table, lines=found,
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
            else:
                label, refs, reason = assess(table, row, [mapped.get(c) for c in codes])
            issue = None
            if label == UNKNOWN:
                if peer == "節内" and table == "exclusion_month" and any(
                        bio[c].division == "D282-3" for c in codes):
                    refs = ("notice/D282-3/paragraph/5",)
                    reason = "受診目的・例外と特例の対応、同月への拡張未確認"
                if row["special"]:
                    issue = "特例未確定"
                elif not all(c in mapped for c in codes):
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
            output.append(json.dumps(dict(row, peer=peer, issue=issue, label=label, reason=reason,
                                          clauses={ref: sorted(ids[ref]) for ref in refs}),
                                     ensure_ascii=False, separators=(",", ":")) + "\n")
        _write(OUT / (table + ".jsonl"), "".join(output))
    keys = ("table", "items", "unit", "limit", "direction", "special", "label", "issue", "refs", "reason")
    save("groups.json", [dict(zip(keys, k), lines=v) for k, v in groups.items()])
    save("endpoints.json", {c: [r.division, r.in_out] for c, r in records.items()
                            if c in endpoints})
    save("december.json", december(snapshot, lines))
    cases = reverse_cases(mapped, tables)
    inventory = reverse(ledger, index, confirmed, notice, pages)
    for i, case in enumerate(cases, 1):
        inventory[case["clause"]].setdefault("searches", []).append(i)
    for entry in inventory.values():
        if "searches" in entry:
            stage = "端点検索あり"
        elif "primary_candidates" in entry or "notice_candidates" in entry:
            stage = "語句候補のみ"
        else:
            stage = "未選別"
        stats["reverse"][stage] += 1
    save("reverse-cases.json", cases)
    save("reverse.json", inventory)
    save("summary.json", stats)
    print(OUT / "summary.json")


if __name__ == "__main__":
    main()
