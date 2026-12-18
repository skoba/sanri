"""架空のPDF抽出行と台帳による位置・不足・枝番号の検証。"""

import unittest

from tools.draft_fee import notice_excerpt
from tools.notice_inventory import build_notice
from tools.pdf_sources import NOTICE_SOURCE
from tools.specimen_backlog import (
    amendment_branch_matches, compare_clauses, matches_branch_amendments, matches_nested_additions, matches_replacement,
    nested_notice_paths,
)


class NoticeInventoryTests(unittest.TestCase):
    def test_replacement_requires_the_checked_effective_source(self):
        url = "https://example.test/replacement.pdf"
        change = {"document": "replacement.pdf", "effective_from": "2026-07-01",
                  "source": {"url": url}}
        paragraph = {"replacement": "合成段落", "amendments": [change],
                     "effective_records": [{"source": "replacement.pdf"}]}
        rule = {"url": url, "edition": "2026-07-01適用",
                "verification": "checkedAgainstSource"}
        self.assertTrue(matches_replacement(paragraph, [rule]))
        self.assertFalse(matches_replacement(paragraph, [{**rule, "url": "https://example.test/old.pdf"}]))
        self.assertFalse(matches_replacement(paragraph, [{**rule, "edition": "2026-08-01適用"}]))
        self.assertFalse(matches_replacement(paragraph, [{**rule, "verification": "transcribed"}]))
        combined = {**paragraph, "effective_records": [
            {"source": "baseline"}, {"source": "replacement.pdf"}]}
        self.assertFalse(matches_replacement(combined, [rule]))

    def test_added_branch_matches_only_the_effective_directive(self):
        url = "https://example.test/amendment.pdf"
        row = {"page": 2, "line": 5, "text": "    ３  合成枝", "source": "amendment.pdf"}
        change = {"document": "amendment.pdf", "effective_from": "2026-07-01",
                  "source": {"url": url}, "anchor": "(1)カ2", "records": [row]}
        paragraph = {"amendments": [change], "effective_records": [row]}
        rule = {"url": url, "edition": "2026-07-01適用", "verification": "checkedAgainstSource"}
        parent = "notice/D997/paragraph/1"
        path = f"{parent}/ka/3"
        self.assertEqual(amendment_branch_matches(paragraph, parent, {path: [rule]}), {path})
        self.assertEqual(amendment_branch_matches(
            {**paragraph, "effective_records": [{**row, "line": 6}]}, parent, {path: [rule]}
        ), set())
        self.assertEqual(amendment_branch_matches(
            paragraph, parent, {path: [{**rule, "edition": "2026-11-01適用"}]}
        ), set())

    def test_replacement_matches_only_the_correct_nested_parent_and_edition(self):
        url = "https://example.test/replacement.pdf"
        change = {"document": "replacement.pdf", "effective_from": "2026-07-01",
                  "source": {"url": url}}
        paragraph = {"replacement": "合成段落", "amendments": [change],
                     "effective_records": [
                         {"page": 1, "line": n, "text": line, "source": "replacement.pdf"}
                         for n, line in enumerate(
                             ["ア  合成枝", "（イ）  内側の枝", "(ロ)  内側の枝", "イ  次の枝",
                              "(イ)  別の内側の枝"], 1)
                     ]}
        rule = {"url": url, "edition": "2026-07-01適用", "verification": "checkedAgainstSource"}
        base = "notice/D997/paragraph/1"
        child = f"{base}/a/i"
        parents = {f"{base}/a/ro": [{**rule, "edition": "2026-08-01適用"}],
                   f"{base}/i/ro": [rule], child: [rule]}
        self.assertEqual(amendment_branch_matches(paragraph, base, parents), {child})

    def test_nested_kana_restarts_the_ordinal_scope(self):
        pages = [
            " ア  合成枝\n    (イ)  合成小枝\n      ①  合成項目\n",
            "    (ロ)  合成小枝\n      ①  合成項目\n    (ロ)の続き\n    イ  次の枝",
        ]
        child = {"start": {"page": 1, "line": 1}, "end": {"page": 2, "line": 3}}
        base = "notice/D997/paragraph/1/a"
        self.assertEqual(nested_notice_paths(child, base, pages),
                         [f"{base}/i", f"{base}/i/1", f"{base}/ro", f"{base}/ro/1"])

    def test_nested_iroha_kana(self):
        pages = [" イ  合成枝\n    (へ)  合成小枝\n    (リ)  合成小枝\n"
                 "    (ル)  合成小枝\n    (ヲ)  合成小枝\n    (ワ)  合成小枝\n"
                 "    (ヨ)  合成小枝\n    (レ)  合成小枝\n    (二)  合成小枝\n"
                 "    (ラ)  合成小枝\n    (ヤ)  合成小枝\n    (ヰ)  合成小枝"]
        child = {"start": {"page": 1, "line": 1}, "end": {"page": 1, "line": 12}}
        base = "notice/D997/paragraph/1/i"
        self.assertEqual(nested_notice_paths(child, base, pages),
                         [f"{base}/{suffix}" for suffix in ("he", "ri", "ru", "wo", "wa", "yo", "re", "ni", "ra", "ya", "wi")])

    def test_nested_additions_require_both_baseline_and_every_amendment(self):
        url = "https://example.test/addition.pdf"
        additions = [{"page": 2, "line": n, "text": f"    {n}  合成項目", "source": "addition.pdf"}
                     for n in (3, 4)]
        paragraph = {
            "amendments": [
                {"document": "addition.pdf", "operation": "add", "effective_from": "2026-07-01",
                 "anchor": f"(1)カ{n - 1}", "new_locator": str(n),
                 "records": [row], "source": {"url": url}}
                for n, row in zip((3, 4), additions)
            ],
            "effective_records": [{"source": "baseline"}, *additions],
        }
        base = "notice/D997/paragraph/1"
        amendment = {"url": url, "edition": "2026-07-01適用",
                     "verification": "checkedAgainstSource"}
        baseline = {"url": NOTICE_SOURCE["url"], "verification": "checkedAgainstSource"}
        rules = {base: [baseline], f"{base}/ka/3": [amendment], f"{base}/ka/4": [amendment]}
        self.assertTrue(matches_nested_additions(paragraph, base, rules))
        self.assertFalse(matches_nested_additions(paragraph, base, {**rules, base: []}))
        self.assertFalse(matches_nested_additions(paragraph, base, {**rules, f"{base}/ka/4": []}))

    def test_amended_kana_preserves_parent_and_requires_revision_sources(self):
        url = "https://example.test/amendment.pdf"
        parent = "notice/D997/paragraph/1"
        added = {"page": 1, "line": 1, "text": "ウ  合成追加", "source": "amendment.pdf"}
        changed = {"page": 1, "line": 2, "text": "ア  合成変更", "source": "amendment.pdf"}
        changes = [
            {"document": "amendment.pdf", "operation": operation, "anchor": anchor,
             "new_locator": locator, "effective_from": "2026-07-01", "records": [row],
             "source": {"url": url}}
            for operation, anchor, locator, row in
            [("add", "(1)イ", "ウ", added), ("change", "(1)ア", "ア", changed)]
        ]
        paragraph = {"amendments": changes, "effective_records": [changed, added]}
        baseline = {"url": NOTICE_SOURCE["url"], "verification": "checkedAgainstSource"}
        amendment = {"url": url, "edition": "2026-07-01適用", "verification": "checkedAgainstSource"}
        rules = {parent: [baseline], f"{parent}/u": [amendment], f"{parent}/a": [amendment]}
        self.assertTrue(matches_branch_amendments(paragraph, parent, rules))
        self.assertFalse(matches_branch_amendments(paragraph, parent,
                                                  {**rules, f"{parent}/a": [baseline]}))

    def test_endoscopy_heading_and_effective_addition(self):
        pages = ["第２章  合成章\n第３部  合成部\n第３節  合成節\nＤ２９０  架空検査\n"
                 " (１)  架空段落\n［内視鏡検査に係る共通事項（合成）］\n (１)  共通説明"]
        notice = build_notice(pages, {"rows": []})
        self.assertEqual(notice["blocks"][-1]["end"]["line"], 5)
        url = "https://example.test/change.pdf"
        rule = {"id": "notice/D290/paragraph/2", "kind": "notification", "url": url,
                "edition": "2026-07-01適用", "verification": "checkedAgainstSource"}
        common = {"id": "notice/ch2-part3-section3-subsection12/general/1", "kind": "notification"}
        change = {"code": "D290", "target_attachment": 1, "applies_on_as_of": True,
                  "effective_from": "2026-07-01", "issued_on": "2026-06-01", "directive": 1,
                  "incorporation": "absent", "anchor": "(1)", "operation": "add", "paragraph": 2,
                  "evidence": "合成", "document": "change.pdf", "records": [{"text": "合成"}]}
        revisions = {"as_of": "2026-10-22", "corrections": [], "amendments": [
            {"superseded": False, "source": {"url": url}, "changes": [change]}]}
        for source in (url, "other"):
            result, _ = compare_clauses({"rows": []}, notice, [common, {**rule, "url": source}],
                                        revisions, pages)
            self.assertEqual(result["missing"], [] if source == url else [rule["id"]])

    def test_eye_heading_ends_previous_notice(self):
        pages = ["第２章  合成章\n第３部  合成部\n第３節  合成節\nＤ２５４  架空検査\n"
                 " (１)  架空段落\n［眼科学的検査に係る共通事項（合成）］\n共通説明"]
        notice = build_notice(pages, {"rows": []})
        self.assertEqual(notice["blocks"][-1]["end"]["line"], 5)
        self.assertEqual(notice["general"][-1]["kind"], "ophthalmology_general")
        rule = {"id": "notice/ch2-part3-section3-subsection7/general/unnumbered",
                "kind": "notification"}
        check, _ = compare_clauses({"rows": []}, notice, [rule], notice_pages=pages)
        self.assertEqual(len(check["matched"]), 1)

    def test_section_three_and_respiratory_heading(self):
        pages = ["第２章  合成章\n第３部  合成部\n第３節  合成節\n４  合成節通知\n"
                 "［呼吸循環機能検査等に係る共通事項（合成）］\n（２）  架空段落\n"
                 " ア  例外\n イ  方法\n   ｂ  合成枝"]
        fee = {"rows": []}
        notice = build_notice(pages, fee)
        prefix = "notice/ch2-part3-section3"
        rules = [{"id": prefix + path, "kind": "notification"} for path in (
            "/general/4", "-subsection1/general/2/1/a", "-subsection1/general/2/2/b")]
        check, _ = compare_clauses(fee, notice, rules, notice_pages=pages)
        self.assertEqual(len(check["matched"]), 3)

    def test_scope_spans_and_unresolved_references(self):
        pages = [
            "第２章  架空章\n第 ３ 部  架空部\n＜通則＞\n１  合成通則\n"
            "第１節  合成節\nＱ９００—１  不明な見出し\n"
            "Ｑ９０１  合成項目\n (１)  合成説明\n    ア  合成枝\n - 1 -\n",
            "        枝の続き\n    ウ  合成枝\n (３)  合成説明\n (３)  重複\n"
            "Ｑ９０２  合成項目\n  無番号の説明。\n別添１の２\nＱ９０１  別添の表",
        ]
        row = {"code": "Q901", "chapter": 2, "part": 3, "section": 1, "status": "listed",
               "items": [], "notes": [], "item_note_paths": []}
        fee = {"rows": [row, {**row, "code": "Q903"}]}
        notice = build_notice(pages, fee)
        first, second = notice["blocks"]
        self.assertEqual(first["start"], {"page": 1, "line": 7})
        self.assertEqual(first["paragraphs"][0]["children"][0]["end"], {"page": 2, "line": 1})
        self.assertEqual(first["issues"][0]["missing"], [2])
        self.assertEqual(first["issues"][0]["duplicates"], [3])
        self.assertEqual(first["issues"][1]["missing"], ["イ"])
        self.assertEqual(second["paragraphs"][0]["number"], None)
        self.assertEqual(second["end"], {"page": 2, "line": 6})
        self.assertEqual(notice["general"][2]["paragraphs"][0]["style"], "decimal")
        self.assertEqual(len(notice["issues"]), 1)
        self.assertEqual(notice["primary_only"], [{"chapter": 2, "code": "Q903"}])
        self.assertEqual(notice["notice_only"], [{"chapter": 2, "code": "Q902"}])

        rules = [{"id": f"notice/Q901/paragraph/{suffix}", "kind": "notification"}
                 for suffix in ("1/a", "1", "2", "3")]
        check, backlog = compare_clauses(fee, notice, rules)
        self.assertEqual(check["matched"], ["notice/Q901/paragraph/1", "notice/Q901/paragraph/1/a"])
        self.assertEqual(check["missing"], ["notice/Q901/paragraph/2"])
        self.assertEqual(check["ambiguous"], ["notice/Q901/paragraph/3"])
        self.assertIsNone(backlog["rows"][0]["notice_remaining"])
        self.assertIsNone(backlog["rows"][1]["notice_paragraphs"])

        notice["source"] = {}
        excerpt = notice_excerpt("Q901", notice, pages)
        self.assertEqual(excerpt["status"], "found")
        self.assertEqual(excerpt["blocks"][0]["records"][-1]["line"], 4)
        self.assertEqual(notice_excerpt("Q903", notice, pages)["status"], "not_found")
