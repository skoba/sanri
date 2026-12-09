"""工程3a-5nの取得済み資料をオフラインで照合する。"""

from collections import Counter, defaultdict
import csv
from datetime import date
from hashlib import sha256
from io import BytesIO, StringIO
import json
from pathlib import PurePosixPath
import posixpath
import re
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from .audit_residual_urine import FILES, record_date, validate_row
from .pdf_sources import LOCAL, R08_AS_OF, SPECIMEN_3A_5N_DOWNLOADS
from .specimen_reclassification import UNKNOWN, review_position

STAGE = "3a-5n"
EXPECTED = {"exclusion_simultaneous": 42, "exclusion_month": 4, "frequency": 15, "inclusion": 33}
CHECK_DIR = "hpdx/computer-check/2026-10-30"
BASELINE = "2026-10-13"
BASELINE_ARCHIVE_SHA256 = "fc760da4394b51da006080660fbcec06612668ab2f8b21fea3d0da6a4ff3a2e0"
LATER = "2026-12-01"
SCOPE_UNRESOLVED = "provider_clause_identified_scope_unresolved"
NO_CHECK = "no_applicable_check"
DIRECT = "direct_source_scope"
SCOPE_ONLY = "provider_clause_identified_projection_unresolved"
NO_CLAUSE = "provider_check_without_identified_clause"
CHANGES = {"一致", "表現の差", "Lean側の未形式化", "形式化の誤りの疑い", "資料間の不一致の疑い"}
VERSION = ("as_of", "master_source", "table_source")


def registered_sources(root=LOCAL):
    sources = {}
    for folder, expected in SPECIMEN_3A_5N_DOWNLOADS.items():
        directory = root / folder
        manifest = json.loads((directory / "sources.json").read_text(encoding="utf-8"))
        items = [row for row in manifest["downloads"] if row["path"] in expected]
        if len(items) != len(expected) or {r["path"]: r["sha256"] for r in items} != expected:
            raise ValueError(f"追加資料の登録版が異なります: {folder}")
        for row in items:
            path = directory / row["path"]
            data = path.read_bytes()
            if len(data) != row["bytes"] or sha256(data).hexdigest() != row["sha256"]:
                raise ValueError(f"追加資料の原本が異なります: {path.name}")
            sources[f"{folder}/{path.name}"] = row
    return sources


def archive_csv(bundle, filename):
    member, = [n for n in bundle.namelist() if PurePosixPath(n).name == filename]
    return member, bundle.read(member).decode("cp932").replace("\r\n", "\n")


def dict_rows(bundle, name):
    _, data = archive_csv(bundle, name)
    reader = csv.DictReader(StringIO(data, newline=""), strict=True)
    for row in reader:
        if None in row or None in row.values():
            raise ValueError(f"CSVの列数が異なります: {name}:{reader.line_num}")
        yield reader.line_num, row


def check_index(directory, codes):
    files = {
        "main": ("20261030_CC_JIREI_HONBUTENKENJOUKEN.zip", "CC_JIREI_本部点検条件.csv"),
        "master": ("20261030_CC_JIRE_CHECKMASTA.zip", "CC_JIREI_チェックマスタ.csv"),
    }
    by_code = defaultdict(list)
    for origin, (archive, filename) in files.items():
        with ZipFile(directory / archive, metadata_encoding="cp932") as bundle:
            for line, row in dict_rows(bundle, filename):
                if row["マスターコード"] in codes and row["チェック対象"] == "医科診療行為":
                    by_code[row["マスターコード"]].append(
                        {"source": origin, "line": line, **row})
    return by_code


def check_candidates(table, codes, index):
    """事例コードの両端掲載は候補。条件の役割・対象は別途確認する。"""
    perspective = {"frequency": "回数", "inclusion": "包括"}.get(table, "背反")
    case_sets = [{r["事例コード"] for r in index.get(code, ())
                  if r["チェック観点"] == perspective and r["事例コード"]} for code in codes]
    return sorted(set.intersection(*case_sets))


def condition_rows(directory, cases):
    """事例起点からJH/JC/JCHの参照行を保存する。式の評価は行わない。"""
    archive = directory / "20261030_CC_JIREI_HONBUTENKENJOUKEN.zip"
    index = defaultdict(list)
    with ZipFile(archive, metadata_encoding="cp932") as bundle:
        for prefix in ("JH", "JC", "JCH"):
            name = f"{prefix}_本部点検条件.csv"
            for line, row in dict_rows(bundle, name):
                index[next(iter(row.values()))].append({"member": name, "line": line, "fields": row})
    result = {}
    for case in sorted(cases):
        pending = [case]
        seen = set()
        related = []
        while pending:
            key = pending.pop()
            if key in seen:
                continue
            seen.add(key)
            for entry in index.get(key, ()):
                related.append(entry)
                row = entry["fields"]
                for column in ("条件コード（点検ＩＤ）", "遷移先ＪＣ点検ＩＤ"):
                    if row.get(column) in index:
                        pending.append(row[column])
        result[case] = related
    return result


def workbook_rows(data):
    """セル座標を保持する。共有文字列とインライン文字列を扱う。"""
    with ZipFile(BytesIO(data)) as workbook:
        def xml(name):
            return ET.fromstring(workbook.read(name))
        def string(node):
            return "".join(t.text or "" for t in node.findall(".//{*}t"))
        names = workbook.namelist()
        shared = ([string(item) for item in xml("xl/sharedStrings.xml").findall("{*}si")]
                  if "xl/sharedStrings.xml" in names else [])
        links = {r.attrib["Id"]: r.attrib["Target"] for r in xml("xl/_rels/workbook.xml.rels")}
        for sheet in xml("xl/workbook.xml").findall(".//{*}sheet"):
            rel, = [value for name, value in sheet.attrib.items() if name.endswith("}id")]
            target = links[rel]
            path = target.lstrip("/") if target.startswith("/") else posixpath.normpath("xl/" + target)
            for row in xml(path).findall(".//{*}sheetData/{*}row"):
                cells = {}
                for cell in row.findall("{*}c"):
                    column = re.match(r"[A-Z]+", cell.attrib["r"])[0]
                    value = cell.findtext("{*}v", "")
                    kind = cell.get("t")
                    if kind == "s":
                        value = shared[int(value)]
                    if kind == "inlineStr":
                        value = string(cell)
                    if value:
                        cells[column] = value
                yield sheet.attrib["name"], int(row.attrib["r"]), cells


def unknown_rows(previous, expected=EXPECTED):
    selected = {table: [row for row in items if row["classification"] == UNKNOWN]
                for table, items in previous["rows"].items()}
    selected = {table: rows for table, rows in selected.items() if rows}
    if {table: len(rows) for table, rows in selected.items()} != expected:
        raise ValueError("3a-5mの固定分母が異なります")
    for table, rows in selected.items():
        if previous["after"][table][UNKNOWN] != len(rows):
            raise ValueError(f"3a-5mの集計と明細が異なります: {table}")
    return selected


def table_rows(root, edition, selected, codes):
    """登録ZIPとLF変換版を照合し、対象コードの原行を保存する。"""
    folder = root / "ika" / edition
    manifest = json.loads((folder / "sources.json").read_text(encoding="utf-8"))
    on = date.fromisoformat(R08_AS_OF if edition == BASELINE else edition)
    entries = {r["path"]: r for r in manifest["extracted_files"]}
    result = defaultdict(list)
    archive_path = folder / "tensuhyo_02.zip"
    expected_hash = (BASELINE_ARCHIVE_SHA256 if edition == BASELINE else
                     SPECIMEN_3A_5N_DOWNLOADS[f"ika/{LATER}"][archive_path.name])
    if sha256(archive_path.read_bytes()).hexdigest() != expected_hash:
        raise ValueError(f"登録ZIPが固定版と異なります: {edition}")
    with ZipFile(archive_path, metadata_encoding="cp932") as archive:
        for table in ("auxiliary", *selected):
            name, width = FILES[table]
            rel = f"tables/{name}"
            member, original = archive_csv(archive, name)
            data = (folder / rel).read_bytes()
            entry = entries[rel]
            if (data != original.encode() or sha256(data).hexdigest() != entry["sha256"]
                    or entry["archive_path"] != member or entry["column_counts"] != [width]):
                raise ValueError(f"ZIPと変換CSVの版が異なります: {edition}/{name}")
            count = 0
            for count, row in enumerate(csv.reader(StringIO(original), strict=True), 1):
                if len(row) != width:
                    raise ValueError(f"CSVの列数が異なります: {edition}/{name}:{count}")
                validate_row(table, row)
                relevant = (row[2] in codes if table == "inclusion"
                            else row[1] in codes and row[3] in codes if table.startswith("exclusion_")
                            else row[1] in codes)
                if relevant:
                    result[table].append({"line": count, "fields": row,
                                          "effective_on_snapshot": row[0] not in {"1", "9"} and
                                          record_date(row[-2]) <= on <= record_date(row[-1], end=True)})
            if count != entry["rows"]:
                raise ValueError(f"CSVの行数が異なります: {edition}/{name}")
    return result


def relation_rows(table, row, snapshot, *, baseline=False):
    codes = row["codes"]
    if table == "inclusion":
        parents = [p for p in snapshot["auxiliary"] if p["fields"][1] == codes[0]]
        matches = []
        for parent in parents:
            for column in (4, 6, 8):
                if baseline and (parent["line"], column) != (row["auxiliary_line"], row["auxiliary_column"]):
                    continue
                fields = parent["fields"]
                for child in snapshot[table]:
                    if (child["fields"][1:3] == [fields[column], codes[1]]
                            and (not baseline or child["line"] == row["line"])):
                        matches.append({"parent": parent, "child": child, "column": column,
                                        "attributes": [fields[column], fields[column - 1], child["fields"][4]],
                                        "effective": parent["effective_on_snapshot"] and child["effective_on_snapshot"]})
        return matches
    matches = []
    for entry in snapshot[table]:
        fields = entry["fields"]
        if table == "frequency":
            match = [fields[1]] == codes
            attributes = [fields[3], fields[5], fields[6]]
        else:
            endpoints = [fields[1], fields[3]]
            match = sorted(endpoints) == sorted(codes)
            direction = fields[5]
            if endpoints != codes and direction in {"1", "2"}:
                direction = "2" if direction == "1" else "1"
            attributes = [direction, fields[6]]
        if match and (not baseline or entry["line"] in row["lines"]):
            matches.append({"row": entry, "attributes": attributes,
                            "effective": entry["effective_on_snapshot"]})
    return matches


def collect_checks(root, selected):
    directory = root / CHECK_DIR
    codes = {code for rows in selected.values() for row in rows for code in row["codes"]}
    index = check_index(directory, codes)
    candidates = {table: [check_candidates(table, row["codes"], index) for row in rows]
                  for table, rows in selected.items()}
    cases = {case for per_table in candidates.values() for matches in per_table for case in matches}
    return index, candidates, condition_rows(directory, cases)


UPDATE_LAYOUT = {
    "frequency": (("F",), ("P",), "V", "W", "X"),
    "exclusion_month": (("F", "L"), ("T", "Z"), "AD", "AE", "AF"),
    "exclusion_simultaneous": (("F", "L"), ("T", "Z"), "AD", "AE", "AF"),
    "inclusion": (("B", "D"), (), "S", "T", "U"),
    "auxiliary": (("F",), ("X",), "AL", "AM", "AN"),
}


def update_table(sheet):
    for label, table in (("（同一月）", "exclusion_month"), ("（同時）", "exclusion_simultaneous"),
                         ("包括・被包括", "inclusion"), ("算定回数", "frequency"),
                         ("補助マスター", "auxiliary")):
        if label in sheet:
            return table
    return None


def update_key(table, values):
    return tuple(sorted(values)) if table.startswith("exclusion_") else tuple(values)


def update_index(root, sources, targets):
    index = defaultdict(list)
    for relative, metadata in sorted(sources.items()):
        if not relative.startswith("ika/update-lists/"):
            continue
        with ZipFile(root / relative, metadata_encoding="cp932") as bundle:
            for member in bundle.namelist():
                if not member.endswith(".xlsx"):
                    continue
                for sheet, line, cells in workbook_rows(bundle.read(member)):
                    table = update_table(sheet)
                    if not table or not cells.get("A", "").isdigit():
                        continue
                    after, before, status, start, end = UPDATE_LAYOUT[table]
                    keys = {update_key(table, [cells.get(c) for c in columns])
                            for columns in (after, before) if columns and all(c in cells for c in columns)}
                    matches = keys & targets[table]
                    for key in sorted(matches):
                        action = cells.get(status)
                        if not action:
                            raise ValueError(f"更新区分を解釈できません: {relative}/{sheet}:{line}")
                        dates = [cells.get(col) for col in (start, end)]
                        for value in dates:
                            if value and value != "9999/99/99":
                                record_date(value.replace("/", ""))
                        index[table, key].append({"archive": relative, "published_on": metadata["issued_on"],
                                                  "workbook": member, "sheet": sheet, "row": line,
                                                  "action": action, "record_start": dates[0],
                                                  "record_end": dates[1], "cells": cells})
    return index


def lineage(root, sources, selected):
    codes = {code for rows in selected.values() for row in rows for code in row["codes"]}
    baseline = table_rows(root, BASELINE, selected, codes)
    later = table_rows(root, LATER, selected, codes)
    targets = defaultdict(set)
    report = {}
    for table, rows in selected.items():
        findings = []
        for row in rows:
            old = relation_rows(table, row, baseline, baseline=True)
            new = relation_rows(table, row, later)
            if not old or not all(item["effective"] for item in old):
                raise ValueError(f"基準版の原本行を確認できません: {table}/{review_position(row)}")
            before = {tuple(r["attributes"]) for r in old}
            after = {tuple(r["attributes"]) for r in new if r["effective"]}
            status = "unchanged" if before == after else "changed" if after else "absent"
            if table == "inclusion":
                keys = [(table, (item["attributes"][0], row["codes"][1])) for item in old + new]
                keys.append(("auxiliary", (row["codes"][0],)))
            else:
                keys = [(table, update_key(table, row["codes"]))]
            for key_table, key in keys:
                targets[key_table].add(key)
            findings.append({"old": old, "new": new, "status": status, "update_keys": sorted(set(keys))})
        report[table] = findings
    updates = update_index(root, sources, targets)
    for findings in report.values():
        for finding in findings:
            finding["updates"] = [entry for table, key in finding.pop("update_keys")
                                  for entry in updates[table, key]]
    return report


def reclassify(previous, reviewed, expected=EXPECTED):
    """行位置、両端、表属性を固定して原本レビューを適用する。"""
    selected = unknown_rows(previous, expected)
    version = {key: previous[key] for key in VERSION}
    if any(reviewed.get(key) != value for key, value in version.items()):
        raise ValueError("基準日又は登録版が異なります")
    if set(reviewed["findings"]) != set(expected):
        raise ValueError("原本レビューの対象表が異なります")
    before = previous["after"]
    after = {table: Counter(counts) for table, counts in before.items()}
    delta = {table: {} for table in before}
    rows = {table: list(items) for table, items in previous["rows"].items()}
    summary = {}
    for table, target_rows in selected.items():
        findings = reviewed["findings"][table]
        by_position = {tuple(r["position"]): r for r in findings}
        if len(findings) != len(by_position) or len(by_position) != len(target_rows):
            raise ValueError(f"原本レビューの固定分母・行位置が異なります: {table}")
        summary[table] = Counter()
        for i, row in enumerate(rows[table]):
            if row["classification"] != UNKNOWN:
                continue
            finding = by_position.pop(tuple(review_position(row)), None)
            if not finding or any(finding.get(key) != row[key] for key in
                                  ("codes", "unit", "limit", "direction", "special")):
                raise ValueError(f"原本レビューと表属性が対応しません: {table}")
            review = finding["original_review"]
            state = review["status"]
            matched = finding["applicable_checks"]
            grade = review.get("classification", UNKNOWN)
            if (state not in {NO_CHECK, DIRECT, SCOPE_UNRESOLVED, SCOPE_ONLY, NO_CLAUSE}
                    or not set(matched) <= set(finding["candidate_cases"])
                    or (state == NO_CHECK) != (not matched)
                    or (state in {SCOPE_UNRESOLVED, SCOPE_ONLY, DIRECT} and not review.get("clauses"))
                    or (state == DIRECT and (grade not in CHANGES or not review.get("pdf_pages")))
                    or (state != DIRECT and grade != UNKNOWN)
                    or not review.get("reason")):
                raise ValueError(f"提供元判断と原本レビューの状態が矛盾します: {table}")
            summary[table][state] += 1
            summary[table]["changed"] += grade != UNKNOWN
            summary[table]["december_" + finding["lineage"]["status"]] += 1
            summary[table]["with_update_list_entry"] += bool(finding["lineage"]["updates"])
            after[table][UNKNOWN] -= 1
            after[table][grade] += 1
            rows[table][i] = {**row, "previous_classification": UNKNOWN,
                              "previous_reason": row["reason"], "classification": grade,
                              "reason": row["reason"] if state == NO_CHECK else review["reason"],
                              "supplementary_review": finding}
        delta[table] = {key: count - before[table].get(key, 0) for key, count in after[table].items()
                        if count != before[table].get(key, 0)}
    remaining = {table: Counter(r["reason"] for r in items if r["classification"] == UNKNOWN)
                 for table, items in rows.items()}
    inherited = {key: previous[key] for key in ("code_correspondence", "references", "source_search")
                 if key in previous}
    return {**version, "before": before, "after": after, "rows": rows, "remaining": remaining,
            "delta": delta, **inherited, "supplementary_summary": summary,
            "supplementary_sources": reviewed["supplementary_sources"],
            "supplementary_search": reviewed["supplementary_search"]}


def search_names(codes, names):
    """完全名のほか、方式・検体の括弧を落とした検査名でも索引化する。"""
    index = defaultdict(set)
    for code in codes:
        name = normalized(names[code])
        for term in (name, name.split("(", 1)[0]):
            if len(term) >= 3:
                index[term].add(code)
    return index


def normalized(value):
    from unicodedata import normalize

    return re.sub(r"\s+", "", normalize("NFKC", value)).casefold()


def search_documents(root, sources, selected):
    from .local_pdf import verified_pdf_pages
    from .pdf_sources import NOTICE_SOURCE, PRIMARY_SOURCE

    names = {code: endpoint["name"] for rows in selected.values() for row in rows
             for code, endpoint in zip(row["codes"], row["source_review"]["master"], strict=True)}
    query = search_names(names, names)
    for word in ("ヒト絨毛性ゴナドトロピン", "β-D-グルカン", "アスペルギルス",
                 "糞便中ヘモグロビン", "イリノテカン", "尿中硫酸抱合型胆汁酸",
                 "鼻腔・咽頭拭い液採取", "METex14"):
        query[normalized(word)].add("alias")
    results = {}
    for relative, source in sorted(sources.items()):
        if relative.startswith(("ika/", CHECK_DIR)) or not relative.endswith((".pdf", ".xlsx")):
            continue
        path = root / relative
        if relative.endswith(".pdf"):
            try:
                pages = verified_pdf_pages(path, source["sha256"])
            except ValueError as error:
                results[relative] = {"extraction_error": str(error)}
                continue
            units = len(pages)
            inputs = ((number, page) for number, page in enumerate(pages, 1))
        else:
            workbook = list(workbook_rows(path.read_bytes()))
            units = sum(bool(cells) for _, _, cells in workbook)
            inputs = (([sheet, row], " ".join(cells.values())) for sheet, row, cells in workbook if cells)
        hits = []
        for location, body in inputs:
            body = normalized(body)
            found = {term: sorted(codes) for term, codes in query.items() if term in body}
            if found:
                hits.append({"location": location, "terms": found})
        results[relative] = {"units": units, "hits": hits}
    for relative, source in sorted(sources.items()):
        if not relative.startswith(CHECK_DIR + "/"):
            continue
        if relative.endswith(".pdf"):
            pages = verified_pdf_pages(root / relative, source["sha256"])
            results[relative] = {"units": len(pages), "checked": "版、変更の範囲、列の仕様"}
        if "_SIYO_HONBU" in relative:
            with ZipFile(root / relative, metadata_encoding="cp932") as bundle:
                member, = [n for n in bundle.namelist() if n.endswith(".docx")]
                with ZipFile(BytesIO(bundle.read(member))) as docx:
                    xml = ET.fromstring(docx.read("word/document.xml"))
            body = "".join(node.text or "" for node in xml.findall(".//{*}t"))
            terms = ["事例コード", "点検ＩＤ", "算定範囲"]
            if any(normalized(term) not in normalized(body) for term in terms):
                raise ValueError("本部点検条件の仕様書で該当する欄を確認できません")
            results[relative] = {"member": member, "checked_terms": terms}
    results["review_notes"] = {
        "correction": {"pages": [1, 30], "impact": "対象の検査料・採取料・第3部通則の訂正なし",
                       "name_hit": "7頁は必要度のコード別表。不規則抗体の加算は検査料D011の訂正ではない"},
        "general_cases": {
            "boundary": {"case": 126, "pdf_page": 44, "xlsx_row": 547,
                         "finding": "同日の別検体に対する二回法の取扱い。同一検体の通則8と区別"},
            "ugt": {"case": 670, "pdf_page": 280, "finding": "適格性、表の特例条件は未確認"},
        },
        "r06": {"number": 1, "pdf_page": 93, "question": "DPC 問6-15",
                "finding": "D314準用の旧DPC包括で、D412-3の行は対象外"},
    }
    for filename, source, positions in (
        ("ika-primary.pdf", PRIMARY_SOURCE, [174, 176, 181, 212]),
        ("ika-notification-20261007.pdf", NOTICE_SOURCE, [327, 333, 338, 344, 357, 359, 361, 364, 448, 449]),
    ):
        relative = f"mhlw/r08/{filename}"
        pages = verified_pdf_pages(root / relative, source["sha256"])
        results[relative] = {"document": source, "checked_pages": positions, "units": len(pages)}
    return results


GENERAL8 = "notice/ch2-part3/general/8"
# 原本レビューで確認した事例の対象と条件。番号は提供元の公開事例ID。
CASE_REVIEWS = {
    "48SJ600195801": (DIRECT, GENERAL8, 327, "day",
                      "D003項5と7は同一区分の定性と定量。通知D003(2)(3)で方式を確認した。同一検体かつ併施のとき通則8が直接適用される。"),
    "48SJ600191801": (DIRECT, GENERAL8, 327, "day",
                      "定性・半定量・定量の尿枝はD001項22・注の同一区分。通則8は検査全体の通則で、同一尿検体の併施への適用はD008個別条項の準用に依存しない。"),
    "48SJ600100801": (SCOPE_UNRESOLVED, "notice/D005/paragraph/3", 338, "day",
                      "公開チェックは末梢血液像二方式を含む。通知は項4好酸球数と各方式の併施を指定し、方式二つだけへの射程と表の特例条件は未確定。"),
    "48SJ600103201": (SCOPE_UNRESOLVED, "notice/D008/paragraph/6/i", 361, "day",
                      "公開チェックのHCG-β側と他方式側に当該コードが分かれる。通知の列挙を尿の準用枝に適用する根拠は未確定。"),
    "48SJ600104101": (SCOPE_UNRESOLVED, "notice/D008/paragraph/25", 364, "day",
                      "メタネフリンとノルメタネフリンの選択を同定。尿メタネフリンの準用枝への射程は未確定。"),
    "48SJ600102301": (SCOPE_UNRESOLVED, "notice/D007/paragraph/36", 359, "day",
                      "通知はD008のBAPも含めて三者を列挙。公開チェックから当該二者だけに通知が発動すると確定できない。"),
    "48SJ600101701": (SCOPE_ONLY, "notice/D007/paragraph/26", 357, "day",
                      "通知は血清と尿を同時測定する腎クリアランス目的のクレアチニンを直接含む。公開チェックに血清・尿とイヌリンがあるが、目的・別の日内実施・表の特例との対応は未確認。"),
    "48SJ990572901": (SCOPE_UNRESOLVED, "notice/D009/paragraph/1", 364, "inpatient_outpatient",
                      "原文は診断確定又は転帰決定までの上限。準用枝への適用と患者通算上限との対応は未確定。"),
    "48SJ990829701": (SCOPE_ONLY, "notice/D006-7/paragraph/unnumbered", 344, "after_drug",
                      "原文は投与方針決定まで一回。公開チェックは薬剤算定後を検出する。表の患者通算上限1の特例発動との対応は未確認。"),
    "48SJ990427901": (NO_CLAUSE, None, 448, "day",
                      "同日複数回のチェック。告示212頁の項6と通知448〜449頁を確認し、項6の一日上限を定める原文は同定できなかった。"),
}


def endpoint_roles(conditions, endpoints):
    """コードを直接列挙する条件IDを、両端それぞれについて求める。"""
    return [{entry["fields"]["点検ＩＤ"] for entry in conditions
             if entry["fields"].get("条件コード（点検ＩＤ）") == code}
            for code in endpoints]


def review_checks(table, row, cases, conditions):
    decisions = {}
    for case in cases:
        rule = CASE_REVIEWS.get(case)
        if rule is None:
            continue
        if not conditions[case]:
            raise ValueError(f"公開事例の点検条件がありません: {case}")
        endpoints = row["codes"]
        if table.startswith("exclusion_"):
            roles = endpoint_roles(conditions[case], endpoints)
            if not all(roles):
                raise ValueError(f"点検条件の両端が事例の索引と異なります: {case}")
            if case == "48SJ600103201" and len(roles[0] | roles[1]) == 1:
                decisions[case] = {"applicable": False, "reason": "HCG-βと他方式の二群を要求する条件で、両端は同じ群"}
                continue
        elif table != "frequency":
            raise ValueError(f"事例と表の観点が異なります: {case}")
        state, clause, page, check_unit, reason = rule
        evidence = dict(applicable=True, status=state, clauses=[clause] if clause else [],
                        pdf_pages={"notice": [page]}, reason=reason, check_unit=check_unit,
                        table_unit=row["unit"], source_kind="provider_judgment")
        if table == "exclusion_simultaneous":
            evidence["unit_comparison"] = "公開チェックは同日、表は同時。両者の対応は未確定"
        elif case == "48SJ990427901":
            evidence["unit_comparison"] = "公開チェックは同日、表は単位121（日）。原文の上限は未同定"
        else:
            evidence["unit_comparison"] = "公開チェックの条件と表の患者単位の上限との対応は未確定"
        if state == DIRECT:
            evidence.update(classification="Lean側の未形式化",
                            lean_at_previous="通則8の独立制約なし",
                            added_lean="SpecimenNoticeGeneral8.qualitativeQuantitativeRule",
                            unit_comparison="公開チェックは同日、表は同時、原文は同一検体の併施",
                            pdf_pages={"notice": [page, 333] if case == "48SJ600195801" else [page],
                                       "primary": [174]})
        decisions[case] = evidence
    applicable = [case for case, evidence in decisions.items() if evidence["applicable"]]
    # 元の判定を動かせる直接の射程を先に採用する。各事例の根拠は全て保持する。
    direct = [case for case in applicable if decisions[case]["status"] == DIRECT]
    preferred = direct or applicable
    review = (decisions[preferred[0]] if preferred else
              {"status": NO_CHECK, "reason": "当該行の両端・役割・観点を満たす公開チェックを確認できなかった"})
    return applicable, decisions, review


def create_inputs(previous, root=LOCAL):
    if previous["as_of"] != R08_AS_OF or previous["table_source"]["table_published_on"] != BASELINE:
        raise ValueError("工程3a-5mの基準日・電子点数表の版が異なります")
    selected = unknown_rows(previous)
    sources = registered_sources(root)
    index, candidates, conditions = collect_checks(root, selected)
    history = lineage(root, sources, selected)
    search = search_documents(root, sources, selected)
    findings = {}
    for table, rows in selected.items():
        findings[table] = []
        for row, cases, provenance in zip(rows, candidates[table], history[table], strict=True):
            applicable, reviews, original = review_checks(table, row, cases, conditions)
            finding = {key: row[key] for key in ("codes", "unit", "limit", "direction", "special")}
            findings[table].append({**finding, "position": review_position(row),
                                    "master": row["source_review"]["master"], "candidate_cases": cases,
                                    "applicable_checks": applicable, "check_reviews": reviews,
                                    "original_review": original, "lineage": provenance})
    return {**{key: previous[key] for key in VERSION}, "findings": findings,
            "provider_by_code": dict(sorted(index.items())), "condition_rows_by_case": conditions,
            "supplementary_sources": sources, "supplementary_search": search}


def run_review():
    from .fee_inventory import write_local
    from .fee_ledger import read_index

    previous = read_index("3a-5m-reclassification.json")
    reviewed = create_inputs(previous)
    report = reclassify(previous, reviewed)
    print(write_local(reviewed, name=f"{STAGE}-source-inputs.json"))
    print(write_local(report, name=f"{STAGE}-reclassification.json"))
    print(json.dumps(report["supplementary_summary"], ensure_ascii=False, indent=2))


def register_downloads(root=LOCAL):
    """取得一覧から固定版のローカル台帳と12月版LF変換を再作成する。"""
    downloads = json.loads((root / "inventory" / f"{STAGE}-downloads.json").read_text(encoding="utf-8"))
    expected = {f"{folder}/{name}": digest for folder, files in SPECIMEN_3A_5N_DOWNLOADS.items()
                for name, digest in files.items()}
    items = downloads["downloads"]
    if len(items) != len(expected) or {r["path"]: r["sha256"] for r in items} != expected:
        raise ValueError("取得一覧が工程3a-5nの固定版と異なります")
    groups = defaultdict(list)
    for row in items:
        path = root / row["path"]
        raw = path.read_bytes()
        if len(raw) != row["bytes"] or sha256(raw).hexdigest() != row["sha256"]:
            raise ValueError(f"取得ファイルが固定版と異なります: {row['path']}")
        groups[path.parent].append({**row, "path": path.name})

    for directory, rows in groups.items():
        target = directory / "sources.json"
        if directory == root / "ika" / LATER:
            manifest = later_snapshot_manifest(root, rows)
        else:
            manifest = (json.loads(target.read_text(encoding="utf-8")) if target.exists() else
                        {"title": rows[0]["title"], "source_page": rows[0]["source_page"], "downloads": []})
            names = {r["path"] for r in rows}
            manifest["downloads"] = [r for r in manifest["downloads"] if r["path"] not in names] + rows
            manifest[f"{STAGE}_recorded_on"] = downloads["recorded_on"]
        target.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def later_snapshot_manifest(root, rows):
    directory = root / "ika" / LATER
    old = json.loads((root / "ika" / BASELINE / "sources.json").read_text(encoding="utf-8"))
    lookup = {row["path"]: row for row in rows}
    guide, = [row["sha256"] for row in old["downloads"] if row["path"] == "tensuhyo_01.pdf"]
    if guide != lookup["tensuhyo_01.pdf"]["sha256"]:
        raise ValueError("活用の手引きが基準版の手引きと一致しません")
    entries = []
    with ZipFile(directory / "tensuhyo_02.zip", metadata_encoding="cp932") as bundle:
        for entry in old["extracted_files"]:
            name = PurePosixPath(entry["path"]).name
            member, = [n for n in bundle.namelist() if PurePosixPath(n).name == name]
            raw = bundle.read(member)
            new = {"archive_path": member, "path": entry["path"],
                   "archive_bytes": len(raw), "archive_sha256": sha256(raw).hexdigest()}
            data = raw
            if name.endswith(".csv"):
                converted = raw.decode("cp932").replace("\r\n", "\n")
                widths = Counter(len(row) for row in csv.reader(StringIO(converted), strict=True))
                if sorted(widths) != entry["column_counts"]:
                    raise ValueError(f"12月版の列数が基準版と異なります: {name}")
                new.update(rows=sum(widths.values()), column_counts=sorted(widths))
                data = converted.encode("utf-8")
            target = directory / entry["path"]
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(data)
            entries.append({**new, "bytes": len(data), "sha256": sha256(data).hexdigest()})
    return {**old, "table_published_on": LATER, "downloaded_at": lookup["tensuhyo_02.zip"]["downloaded_at"],
            "downloads": [{key: row[key] for key in ("path", "url", "bytes", "sha256")} for row in rows],
            "extracted_files": entries}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--register", action="store_true", required=True, help="取得済み資料を固定登録する")
    parser.parse_args()
    register_downloads()
