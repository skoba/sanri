"""工程3a-5nの合成データによる対応と分類の検査。"""

from copy import deepcopy
from io import BytesIO
import unittest
from zipfile import ZipFile

from tools.specimen_supplement import (
    DIRECT, NO_CHECK, SCOPE_UNRESOLVED, UNKNOWN, check_candidates, endpoint_roles, reclassify, relation_rows,
    workbook_rows,
)


class SupplementTest(unittest.TestCase):
    def test_case_requires_both_codes_and_correct_perspective(self):
        def case(identifier, aspect):
            return {"事例コード": identifier, "チェック観点": aspect}

        index = {
            "100000001": [case("a", "背反"), case("b", "背反"), case("c", "包括")],
            "100000002": [case("a", "背反"), case("c", "包括")],
        }
        self.assertEqual(check_candidates("exclusion_simultaneous", list(index), index), ["a"])
        self.assertEqual(check_candidates("inclusion", list(index), index), ["c"])
        self.assertEqual(check_candidates("frequency", ["100000001"], index), [])

    def test_condition_roles_preserve_which_codes_are_alternatives(self):
        def condition(group, code):
            return {"fields": {"点検ＩＤ": group, "条件コード（点検ＩＤ）": code}}

        conditions = [condition("a", "100000001"), condition("a", "100000002"),
                      condition("b", "100000003")]
        self.assertEqual(endpoint_roles(conditions, ["100000001", "100000002"]), [{"a"}, {"a"}])
        self.assertEqual(endpoint_roles(conditions, ["100000001", "100000003"]), [{"a"}, {"b"}])

    def test_reclassification_requires_matched_check_and_original_scope(self):
        table = "exclusion_simultaneous"
        row = dict(codes=["100000001", "100000002"], lines=[10, 11], unit=table,
                   direction="3", special=False, limit=None, classification=UNKNOWN, reason="従前")
        version = dict(as_of="2000-01-01", master_source="synthetic", table_source="synthetic")
        previous = dict(version, rows={table: [row]}, after={table: {UNKNOWN: 1}})
        finding = dict(row, position=[10, 11], candidate_cases=["a"], applicable_checks=["a"],
                       lineage={"status": "unchanged", "updates": []},
                       original_review={"status": SCOPE_UNRESOLVED, "clauses": ["synthetic/1"],
                                        "reason": "射程未確定"})
        reviewed = dict(version, findings={table: [finding]}, supplementary_sources={},
                        supplementary_search={})
        self.assertEqual(reclassify(previous, reviewed, {table: 1})["after"], previous["after"])
        self.assertEqual(previous["rows"][table][0], row)
        invalid = deepcopy(reviewed)
        invalid["findings"][table][0]["original_review"]["classification"] = "表現の差"
        with self.assertRaises(ValueError):
            reclassify(previous, invalid, {table: 1})
        finding["original_review"].update(status=DIRECT, classification="Lean側の未形式化",
                                          pdf_pages={"notice": [1]})
        self.assertEqual(reclassify(previous, reviewed, {table: 1})["delta"][table],
                         {UNKNOWN: -1, "Lean側の未形式化": 1})
        finding.update(applicable_checks=[], original_review={"status": NO_CHECK, "reason": "該当なし"})
        result = reclassify(previous, reviewed, {table: 1})
        self.assertEqual(result["rows"][table][0]["reason"], "従前")
        finding["position"] = [11, 12]
        with self.assertRaises(ValueError):
            reclassify(previous, reviewed, {table: 1})

    def test_reverse_direction_and_multiple_later_rows(self):
        row = {"codes": ["100000001", "100000002"], "lines": [1]}
        source = {"line": 1, "effective_on_snapshot": True,
                  "fields": ["0", "100000002", "", "100000001", "", "2", "0"]}
        later = {"line": 2, "effective_on_snapshot": False,
                 "fields": ["0", "100000002", "", "100000001", "", "3", "1"]}
        matches = relation_rows("exclusion_month", row, {"exclusion_month": [source, later]})
        self.assertEqual([r["attributes"] for r in matches], [["1", "0"], ["3", "1"]])
        self.assertEqual([r["effective"] for r in matches], [True, False])

    def test_xlsx_sparse_coordinates_and_shared_strings(self):
        buffer = BytesIO()
        with ZipFile(buffer, "w") as file:
            file.writestr("xl/workbook.xml", """<workbook xmlns:r="rel"><sheets>
                <sheet name="合成" r:id="rId4"/></sheets></workbook>""")
            file.writestr("xl/_rels/workbook.xml.rels", """<Relationships>
                <Relationship Id="rId4" Target="/xl/worksheets/sheet4.xml"/></Relationships>""")
            file.writestr("xl/sharedStrings.xml", "<sst><si><t>合成値</t></si></sst>")
            file.writestr("xl/worksheets/sheet4.xml", """<worksheet><sheetData><row r="9">
                <c r="F9" t="s"><v>0</v></c><c r="AA9" t="inlineStr"><is><t>01</t></is></c>
                </row></sheetData></worksheet>""")
        self.assertEqual(list(workbook_rows(buffer.getvalue())), [("合成", 9, {"F": "合成値", "AA": "01"})])
