"""通知参照を照合し、検体検査・検体採取の条項別の残作業を出力する。"""

from collections import Counter, defaultdict
import re

from .fee_clauses import KANA_IDS
from .fee_coverage import clause_paths
from .fee_inventory import normalized, write_local
from .notice_inventory import KANA
from .fee_ledger import load_lean, read_index
from .local_pdf import verified_pdf_pages
from .notice_revisions import (amendment_counts, apply_amendments, effective_paragraph_records,
                               load_revisions, revisions_for, specimen_corrections)
from .pdf_sources import NOTICE_PDF, NOTICE_SOURCE, PRIMARY_SOURCE, R08_AS_OF, require_source


_NESTED_KANA = {**KANA_IDS, **KANA, "へ": "he", "二": "ni"}
_NESTED_MARKER = re.compile(r"[（(]([ァ-ヶへ二])[）)]\s+")


def matches_replacement(paragraph: dict, rules: list[dict]) -> bool:
    """枝差分を除き、確認済みの段落差替え・新設と同じ改正文書を指すかを調べる。"""
    if "replacement" not in paragraph or not paragraph.get("effective_records"):
        return False
    change = paragraph["amendments"][-1]
    url = change.get("source", {}).get("url")
    effective_from = change.get("effective_from")
    if not all(row["source"] == change["document"] for row in paragraph["effective_records"]):
        return False
    return bool(url and effective_from and any(
        rule.get("url") == url
        and rule.get("edition") == f"{effective_from}適用"
        and rule.get("verification") == "checkedAgainstSource"
        for rule in rules
    ))


def amendment_branch_matches(paragraph: dict, identifier: str, rules_by_path: dict) -> set[str]:
    """照合済み改正行の枝を、同じ文書・適用日を指すLean規則に対応付ける。"""
    matches = set()
    for change in paragraph["amendments"]:
        source = change.get("source", {})
        url, date = source.get("url"), change.get("effective_from")
        if not url or not date:
            continue
        nested = re.fullmatch(r"\(\d+\)([ァ-ヶ])(\d+)", change.get("anchor") or "")
        change_positions = {(row["page"], row["line"]) for row in change.get("records", [])}
        parent = None
        for row in paragraph.get("effective_records") or []:
            if row["source"] != change["document"]:
                continue
            # 差分は同じ文書内で別の指示もあり得るため、当該指示の行だけを対象にする。
            if "replacement" not in paragraph and (row["page"], row["line"]) not in change_positions:
                continue
            raw = normalized(row["text"].lstrip())
            marker = re.match(r"([ァ-ヶ])\s+", raw)
            ordinal = re.match(r"([1-9][0-9]*)\s+", raw)
            kana = _NESTED_MARKER.match(raw)
            if marker and marker[1] in KANA:
                parent = f"{identifier}/{KANA[marker[1]]}"
                path = parent
            elif "replacement" in paragraph and parent and kana and kana[1] in _NESTED_KANA:
                path = f"{parent}/{_NESTED_KANA[kana[1]]}"
            elif nested and ordinal and nested[1] in KANA:
                path = f"{identifier}/{KANA[nested[1]]}/{ordinal[1]}"
            else:
                continue
            if any(rule.get("url") == url and rule.get("edition") == f"{date}適用"
                   and rule.get("verification") == "checkedAgainstSource"
                   for rule in rules_by_path.get(path, [])):
                matches.add(path)
    return matches


def nested_notice_paths(child: dict, identifier: str, pages: list[str]) -> list[str]:
    """登録版のカナ枝内にある括弧付きカナと丸数字を位置範囲内で照合する。"""
    paths = []
    parent = identifier
    start, end = child["start"], child["end"]
    for page in range(start["page"], end["page"] + 1):
        for line, raw in enumerate(pages[page - 1].splitlines(), 1):
            if (page, line) <= (start["page"], start["line"]) or (page, line) > (end["page"], end["line"]):
                continue
            label = raw.lstrip()
            kana = _NESTED_MARKER.match(label)
            ordinal = re.match(r"([①-⑳])\s+", label)
            if kana and kana[1] in _NESTED_KANA:
                parent = f"{identifier}/{_NESTED_KANA[kana[1]]}"
                paths.append(parent)
            elif ordinal:
                paths.append(f"{parent}/{ord(ordinal[1]) - ord('①') + 1}")
    return paths


# 柱書きが検査名だけであることを登録版PDFで確認した段落。
TITLE_ONLY = {
    "D007": {17, 23, 34, 40, 41, 42, 43, 46, 48, 52},
}

INPATIENT_PRIMARY = {
    "D007": {"note/unnumbered/2"},
    "D025": {"item/1", "item/2", "note/2", "note/3"},
    "D026": {"note/4/ro", "note/4/ha", "note/4/ni", "note/5"},
    "D027": {"note/2"},
}

INPATIENT_NOTICE = {
    "D007": {"55"},
    "D023": {"18/i", "36/a/i", "37/i/i", "37/i/ro"},
    "D023-2": {"5/a", "5/i"},
    "D025": {"1", "2", "3", "4", "5", "6"},
    "D027": {"1", "2", "3", "4"},
}


def amended_branch_paths(paragraph: dict, identifier: str) -> set[str] | None:
    """柱書きに触れない枝操作だけを対応付ける。未知の指示は要確認とする。"""
    paths = set()
    for change in paragraph["amendments"]:
        match = re.fullmatch(r"\(\d+\)([ァ-ヶ])(\d+)?", change.get("anchor") or "")
        locator = change.get("new_locator") or ""
        if not match or match[1] not in KANA:
            return None
        if match[2] and locator.isdecimal() and change["operation"] == "add":
            paths.add(f"{identifier}/{KANA[match[1]]}/{locator}")
        elif not match[2] and locator in KANA and change["operation"] in {"add", "change"}:
            paths.add(f"{identifier}/{KANA[locator]}")
        else:
            return None
    return paths


def matches_branch_amendments(paragraph: dict, identifier: str, rules_by_path: dict) -> bool:
    if "replacement" in paragraph or not paragraph.get("effective_records"):
        return False
    if not any(rule.get("verification") == "checkedAgainstSource"
               and rule.get("url") == NOTICE_SOURCE["url"]
               for rule in rules_by_path.get(identifier, [])):
        return False
    expected = amended_branch_paths(paragraph, identifier)
    return bool(expected) and expected == amendment_branch_matches(paragraph, identifier, rules_by_path)


matches_nested_additions = matches_branch_amendments

def compare_clauses(fee: dict, notice: dict, rules: list[dict],
                    revisions: dict | None = None, notice_pages: list[str] | None = None
                    ) -> tuple[dict, dict]:
    rules_by_path = defaultdict(list)
    for rule in rules:
        for path in clause_paths(rule):
            rules_by_path["/".join(path)].append(rule)
    paths = {tuple(path.split("/")) for path in rules_by_path}
    expected = {"/".join(path) for path in paths if path[0] == "notice"}
    found = Counter()
    by_code = defaultdict(list)
    for block in notice["blocks"]:
        if block["kind"] == "deleted":
            continue
        for code in block["codes"]:
            by_code[block["chapter"], code].append(block)
            if block["chapter"] != (1 if code.startswith("A") else 2):
                continue
            for paragraph in block["paragraphs"]:
                number = paragraph["number"] if paragraph["number"] is not None else "unnumbered"
                identifier = f"notice/{code}/paragraph/{number}"
                found[identifier] += 1
                for child in paragraph["children"]:
                    if "id_suffix" in child:
                        child_id = f"{identifier}/{child['id_suffix']}"
                        found[child_id] += 1
                        if notice_pages is not None:
                            found.update(nested_notice_paths(child, child_id, notice_pages))

    # 一般通知の見出しは区分付き通知とは別の索引集合に入る。
    for block in notice.get("general", []):
        if (block["chapter"], block["part"]) != (2, 3):
            continue
        section, subsection = block["section"], block["subsection"]
        paragraphs = block["paragraphs"]
        if section is None and block["kind"] == "general_heading":
            prefix = "notice/ch2-part3/general"
        elif section in (3, 4) and block["kind"] == "division":
            prefix = f"notice/ch2-part3-section{section}/general"
        elif section == 3 and block["kind"] == "endoscopy_general":
            prefix = "notice/ch2-part3-section3-subsection12/general"
        elif section == 3 and block["kind"] == "ophthalmology_general":
            for paragraph in paragraphs:
                if paragraph["number"] is None:
                    found["notice/ch2-part3-section3-subsection7/general/unnumbered"] += 1
            continue
        elif section == 3 and block["kind"] == "respiratory_general":
            prefix = "notice/ch2-part3-section3-subsection1/general"
        elif (section, subsection) == (1, 1) and block["kind"] == "general_heading":
            # 登録版の見出し位置。節・款と発出版の双方を固定する。
            category = {(329, 34): "emergency", (330, 15): "rapid"}.get(
                (block["start"]["page"], block["start"]["line"]))
            if category is None:
                continue
            prefix = f"notice/ch2-part3-section1-subsection1/{category}"
        else:
            continue
        for paragraph in paragraphs:
            number = paragraph["number"]
            if number is not None:
                found[f"{prefix}/{number}"] += 1
                parent = None
                for child in paragraph["children"]:
                    if block["kind"] == "respiratory_general":
                        # 既存の共通(2)のIDではアは1/a、イ下の欧字枝は2/a〜e。
                        if child["number"] == "ア":
                            found[f"{prefix}/{number}/1/a"] += 1
                            continue
                        if child["number"] != "イ":
                            continue
                        child_path = f"{prefix}/{number}/2"
                    elif isinstance(child["number"], int):
                        parent = f"{prefix}/{number}/{child['number']}"
                        found[parent] += 1
                        continue
                    elif parent and "id_suffix" in child:
                        child_path = f"{parent}/{child['id_suffix']}"
                        found[child_path] += 1
                    else:
                        continue
                    if notice_pages is not None:
                        start, end = child["start"], child["end"]
                        for page in range(start["page"], end["page"] + 1):
                            for line, raw in enumerate(notice_pages[page - 1].splitlines(), 1):
                                if (start["page"], start["line"]) < (page, line) <= (end["page"], end["line"]):
                                    marker = re.match(r"([a-z])\s+", normalized(raw.lstrip()))
                                    if marker:
                                        found[f"{child_path}/{marker[1]}"] += 1

    check = {"checked": len(expected), "matched": sorted(key for key in expected if found[key] == 1),
             "missing": sorted(key for key in expected if not found[key]),
             "ambiguous": sorted(key for key in expected if found[key] > 1)}
    matches = set(check["matched"])
    rows = []
    replacement_matches = set()
    amendment_matches = set()
    # 第3節は検体検査の残件表に入れず、登録版にない新設段落の出典だけ照合する。
    if revisions is not None and notice_pages is not None:
        for (chapter, code), blocks in by_code.items():
            if chapter != 2 or len(blocks) != 1 or (blocks[0]["part"], blocks[0]["section"]) != (3, 3):
                continue
            changes = revisions_for(code, revisions)["amendments"]
            records, unresolved = apply_amendments(blocks[0]["paragraphs"], changes)
            if unresolved:
                continue
            for paragraph in records:
                if paragraph["status"] != "added":
                    continue
                identifier = f"notice/{code}/paragraph/{paragraph['number']}"
                paragraph["effective_records"] = effective_paragraph_records(paragraph, notice_pages)
                if matches_replacement(paragraph, rules_by_path.get(identifier, [])):
                    replacement_matches.add(identifier)
    for heading in fee["rows"]:
        chapter, code = heading["chapter"], heading["code"]
        if (heading["status"] != "listed" or chapter != 2 or heading["part"] != 3
                or not (heading["section"] == 1
                        or heading["section"] == 4 and code.startswith("D4"))):
            continue
        rules_here = {"/".join(path[2:]) for path in paths if path[1] == code and path[0] == "primary"}
        entries = heading["items"] + heading["notes"] + [
            child for note in heading["notes"] for child in note.get("children", [])
        ]
        # 枝への参照は部分対応として記録し、親の注全体の対応には数えない。
        primary_unmatched = [entry["path"] for entry in entries if entry["path"] not in rules_here]
        inpatient_primary = [path for path in primary_unmatched
                             if any(path == root or path.startswith(root + "/")
                                    for root in INPATIENT_PRIMARY.get(code, ()))]
        primary_unmatched = [path for path in primary_unmatched if path not in inpatient_primary]
        primary_complete = heading["item_note_paths"] is not None
        blocks = by_code[chapter, code]
        revision = revisions_for(code, revisions)
        records, unresolved = apply_amendments(
            [paragraph for block in blocks for paragraph in block["paragraphs"]], revision["amendments"])
        for paragraph in records:
            if notice_pages is not None and paragraph["status"] != "baseline":
                paragraph["effective_records"] = effective_paragraph_records(paragraph, notice_pages)
        paragraphs = [p for p in records if p["status"] != "deleted"]
        unmatched_notice = []
        unmatched_branches = []
        inpatient_notice = []
        branch_only = []
        branch_total = 0
        matched_branches = []
        prefix = f"notice/{code}/paragraph/"
        inpatient_paths = INPATIENT_NOTICE.get(code, set())
        for paragraph in paragraphs:
            number = paragraph["number"] if paragraph["number"] is not None else "unnumbered"
            identifier = f"notice/{code}/paragraph/{number}"
            if len(blocks) == 1 and not unresolved:
                amendment_matches.update(amendment_branch_matches(paragraph, identifier, rules_by_path))
            suffix = str(number)
            baseline_children = {path for path in found if path.startswith(identifier + "/")}
            revised_children = amendment_branch_matches(paragraph, identifier, rules_by_path)
            if "replacement" in paragraph:
                # 差替えでは登録版の枝を引き継がない。
                effective = paragraph.get("effective_records") or []
                children = set()
                parent = None
                for row in effective:
                    raw = normalized(row["text"].lstrip())
                    marker = re.match(r"([ァ-ヶ])\s+", raw)
                    nested = _NESTED_MARKER.match(raw)
                    if marker and marker[1] in KANA:
                        parent = f"{identifier}/{KANA[marker[1]]}"
                        children.add(parent)
                    elif parent and nested and nested[1] in _NESTED_KANA:
                        children.add(f"{parent}/{_NESTED_KANA[nested[1]]}")
                covered = revised_children
            else:
                amended = amended_branch_paths(paragraph, identifier) or set()
                children = baseline_children | amended
                covered = ((baseline_children - amended) & matches) | revised_children
            branch_total += len(children)
            missing = []
            for path in sorted(children):
                child_suffix = path.removeprefix(prefix)
                if path in covered:
                    matched_branches.append(path)
                elif any(child_suffix == root or child_suffix.startswith(root + "/")
                         for root in inpatient_paths):
                    inpatient_notice.append(path)
                else:
                    missing.append(path)
            unmatched_branches.extend(missing)
            if suffix in inpatient_paths and identifier not in matches:
                inpatient_notice.append(identifier)
                continue
            if (paragraph["status"] == "baseline" and number in TITLE_ONLY.get(code, ())
                    and children and not missing):
                branch_only.append(identifier)
                continue
            if paragraph["status"] == "baseline" and identifier in matches:
                continue
            if (len(blocks) == 1 and not unresolved
                    and matches_replacement(paragraph, rules_by_path.get(identifier, []))):
                replacement_matches.add(identifier)
            elif not (len(blocks) == 1 and not unresolved and identifier in matches
                      and matches_branch_amendments(paragraph, identifier, rules_by_path)):
                unmatched_notice.append(paragraph)
        exact_primary = {entry["path"] for entry in entries} & rules_here
        primary_branches = sorted(rules_here & {
            child["path"] for note in heading["notes"] for child in note.get("children", [])
        })
        heading_matched = "heading" in rules_here
        if unresolved or any("effective_records" in p and p["effective_records"] is None for p in records):
            notice_status = "needs_review"
        elif len(blocks) > 1 or any(block["issues"] for block in blocks):
            notice_status = "needs_review"
        else:
            notice_status = "indexed" if blocks or records else "not_found"
        inpatient_paragraphs = sum(path.count("/") == 3 for path in inpatient_notice)
        matched_paragraphs = len(paragraphs) - len(unmatched_notice) - inpatient_paragraphs
        rows.append({
            "code": code, "section": heading["section"],
            "items": len(heading["items"]), "notes": len(heading["notes"]),
            "primary_status": "indexed" if primary_complete else "needs_review",
            "primary_matched": len(exact_primary),
            "primary_heading_matched": heading_matched,
            "source_backed_clauses": (len(exact_primary) + int(heading_matched) + matched_paragraphs
                                      - len(branch_only) + len(matched_branches)),
            "primary_unmatched": primary_unmatched,
            "primary_remaining": len(primary_unmatched) if primary_complete else None,
            "primary_branch_refs": primary_branches,
            "primary_other_refs": sorted(rules_here - exact_primary - set(primary_branches) - {"heading"}),
            "notice_status": notice_status,
            "notice_paragraph_records": records,
            "notice_amendments_unresolved": unresolved,
            "future_notice_amendments": revision["future_amendments"],
            "notice_paragraphs": len(paragraphs) if blocks or records else None,
            "notice_numbered": sum(p["number"] is not None for p in paragraphs) if blocks or records else None,
            "notice_matched": matched_paragraphs,
            "notice_unmatched": [{"number": p["number"], "start": p["start"], "status": p["status"]} for p in unmatched_notice],
            "notice_remaining": len(unmatched_notice) if notice_status == "indexed" else None,
            "notice_children": branch_total if blocks or records else None,
            "notice_children_remaining": len(unmatched_branches),
            "notice_children_unmatched": unmatched_branches,
            "inpatient_primary": inpatient_primary,
            "inpatient_notice": inpatient_notice,
            "notice_title_only": branch_only,
            "notice_branch_refs": matched_branches,
        })

    revised_matches = replacement_matches | amendment_matches
    check["matched"] = sorted(matches | revised_matches)
    check["matched_from_amendments"] = sorted(revised_matches)
    check["missing"] = sorted(set(check["missing"]) - revised_matches)
    check["ambiguous"] = sorted(set(check["ambiguous"]) - revised_matches)

    summary = {
        "divisions": len(rows),
        "primary_incomplete": sum(row["primary_status"] != "indexed" for row in rows),
        "notice_not_found": sum(row["notice_status"] == "not_found" for row in rows),
        "notice_needs_review": sum(row["notice_status"] == "needs_review" for row in rows),
    }
    for key in ("items", "notes", "primary_matched", "primary_remaining", "notice_paragraphs",
                "notice_numbered", "notice_matched", "notice_remaining", "source_backed_clauses",
                "notice_children", "notice_children_remaining"):
        summary[key] = sum(row[key] for row in rows if row[key] is not None)
    summary.update(
        inpatient_primary=sum(len(row["inpatient_primary"]) for row in rows),
        inpatient_notice=sum(len(row["inpatient_notice"]) for row in rows),
        future_notice_amendments=sum(len(row["future_notice_amendments"]) for row in rows),
        notice_title_only=sum(len(row["notice_title_only"]) for row in rows),
    )
    return check, {"summary": summary, "rows": rows,
                   "revision_as_of": revisions["as_of"] if revisions is not None else None,
                   "amended_notice_summary": amendment_counts(rows) if revisions is not None else None,
                   "specimen_corrections": specimen_corrections(revisions) if revisions is not None else None}


def add_question_counts(backlog: dict, questions: dict | None) -> None:
    counts = Counter()
    if questions is not None:
        if questions["as_of"] != R08_AS_OF:
            raise ValueError("疑義解釈索引の基準日が異なります")
        for row in questions["questions"]:
            if (row["issue_relative_to_as_of"] != "after"
                    and not row["superseded_by_indexed_correction"]
                    and row["target"] and row["target"].startswith("医科")):
                counts.update(set(row["codes"]))
    for row in backlog["rows"]:
        row["clarification_questions"] = None if questions is None else counts[row["code"]]
    backlog["clarification_as_of"] = R08_AS_OF if questions is not None else None


def main() -> None:
    fee = read_index("fee-index.json")
    notice = read_index("notice-index.json")
    require_source(fee["source"], PRIMARY_SOURCE)
    require_source(notice["source"], NOTICE_SOURCE)
    require_source(notice["fee_source"], PRIMARY_SOURCE)
    if any(row["status"] == "listed" and "items" not in row for row in fee["rows"]):
        raise ValueError("本文索引を再生成してください")
    revisions = load_revisions()
    pages = verified_pdf_pages(NOTICE_PDF, NOTICE_SOURCE["sha256"]) if revisions is not None else None
    check, backlog = compare_clauses(fee, notice, load_lean()["rules"], revisions, pages)
    try:
        questions = read_index("clarification-index.json")
    except FileNotFoundError:
        questions = None
    add_question_counts(backlog, questions)
    sources = {"fee_source": fee["source"], "notice_source": notice["source"]}
    print(write_local({**sources, **check}, name="notice-ledger-check.json"))
    print(write_local({**sources, **backlog}, name="specimen-backlog.json"))
    print(f"通知ID {check['checked']}、未発見 {len(check['missing'])}、曖昧 {len(check['ambiguous'])}")
    print(backlog["summary"])


if __name__ == "__main__":
    main()
