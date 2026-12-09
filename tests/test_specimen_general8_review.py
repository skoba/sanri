import unittest
from unittest.mock import patch

from tools.specimen_general8_inventory import candidates
from tools.specimen_general8_review import (
    BASELINE, CLAUSE, DIFFERENCE, DIRECT, R08_AS_OF, TABLE, UNMODELED, create_inputs, reclassify,
)


class General8ReviewTests(unittest.TestCase):
    def test_catalog_keeps_specimen_and_grouped_modes(self):
        rows = candidates(
            '⟨.d099, 1, 0, ["合成抗体定性（尿）", "合成抗体定量（尿）",'
            ' "合成抗体定性（血）", "別検査（定性・半定量・定量）"], some 1⟩,'
        )
        self.assertEqual([row["base"] for row in rows], ["合成抗体（尿）", "別検査"])
        self.assertEqual(len(rows[0]["entries"]), 2)
        self.assertEqual(rows[1]["entries"][0]["modes"], ["定性", "半定量", "定量"])

    def test_synthetic_bidirectional_rows_and_fixed_projection(self):
        raw = [
            {"line": line, "fields": ["0", a, "合成", b, "合成", "3", "0", "0",
                                      "20010101", "99999999"], "effective_on_snapshot": True}
            for line, a, b in ((11, "test-a", "test-b"), (12, "test-b", "test-a"))
        ]
        old = [{"row": r, "attributes": ["3", "0"], "effective": True} for r in raw]
        row = dict(codes=["test-a", "test-b"], lines=[11, 12], unit=TABLE, limit=None,
                   direction="3", special=False, classification=UNMODELED, reason="合成旧判定",
                   supplementary_review={"original_review": {"clauses": [CLAUSE], "status": DIRECT},
                                         "applicable_checks": ["test-case"], "check_reviews": [],
                                         "master": [{"kind": ("D999", 0)}, {"kind": ("D999", 2)}],
                                         "lineage": {"old": old}})
        untouched = dict(classification=DIFFERENCE)
        previous = dict(as_of=R08_AS_OF, master_source={}, table_source={"table_published_on": BASELINE},
                        rows={TABLE: [row, untouched]}, after={TABLE: {UNMODELED: 1, DIFFERENCE: 1}})
        with patch("tools.specimen_general8_review.EXPECTED", {("D999", 0, 2)}), patch(
            "tools.specimen_general8_review.endpoint_kind", side_effect=lambda endpoint: endpoint["kind"]
        ):
            reviewed = create_inputs(previous, {TABLE: raw}, [["D999", [0, 2]]])
            result = reclassify(previous, reviewed)
            with self.assertRaises(ValueError):
                create_inputs(previous, {TABLE: raw[:1]}, [["D999", [0, 2]]])
            with self.assertRaises(ValueError):
                create_inputs(previous, {TABLE: raw}, [["D999", [0, 1]]])
        self.assertEqual(result["after"][TABLE], {DIFFERENCE: 2})
        self.assertEqual(result["rows"][TABLE][1], untouched)
        self.assertFalse(reviewed["findings"][TABLE][0]["unit_confirmed"])
        self.assertEqual(previous["rows"][TABLE][0]["classification"], UNMODELED)
