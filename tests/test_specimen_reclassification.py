from types import SimpleNamespace
import unittest

from tools.specimen_reclassification import (
    DIFFERENCE, OUTSIDE, UNKNOWN, frequency, inclusion, monthly, pair_signature,
    review_d004_2_references, simultaneous,
)


class SpecimenReclassificationTests(unittest.TestCase):
    def test_three_method_rule_is_a_projection_difference(self):
        keys = {("D011", "pf4IgG"), ("D011", "pf4IgGmA")}
        row = {"direction": "3", "special": False}
        self.assertEqual(simultaneous(row, keys)["classification"], DIFFERENCE)
        self.assertIsNone(simultaneous(dict(row, special=True), keys))
        self.assertIsNone(simultaneous(dict(row, direction="1"), keys))

    def test_monthly_review_requires_reviewed_code_pair(self):
        keys = {("D004-2", "complex"), ("D006-27", "metEx14")}
        row = {"direction": "3", "special": False, "codes": ["a", "b"]}
        self.assertIsNone(monthly(row, keys, {frozenset(("a", "c"))}))
        detail = monthly(row, keys, {frozenset(("b", "a"))})
        self.assertEqual(detail["clauses"], ["notice/D006-27/paragraph/4/i"])

    def test_frequency_keeps_unit_and_variant(self):
        row = {"codes": ["a"], "unit": "141", "limit": 1, "special": False}
        key = ("D023", "viralOrMethicillinGroup")
        self.assertIsNone(frequency(row, key, {}, {"b"}))
        self.assertIsNone(frequency(dict(row, limit=2), key, {}, {"a"}))
        self.assertEqual(frequency(row, key, {}, {"a"})["classification"], DIFFERENCE)
        inpatient = {"reason_type": "入院のみ", "master": {"区分": "D007"}}
        self.assertEqual(frequency(dict(row, unit="135"), None, inpatient, set())["classification"], OUTSIDE)

    def test_inclusion_direction_child_and_time_are_preserved(self):
        row = {"unit": "3", "special": False}
        parent = ("D412-3", "transjugularLiverBiopsy")
        injection = SimpleNamespace(chapter=2, part=4, division="E003", item=4)
        other = SimpleNamespace(chapter=2, part=4, division="E003", item=3)
        self.assertEqual(inclusion(row, parent, injection)["classification"], DIFFERENCE)
        self.assertIsNone(inclusion(row, parent, other))
        self.assertIsNone(inclusion(dict(row, unit="1"), parent, injection))
        self.assertIsNone(inclusion(row, ("E003", "synthetic"), injection))

    def test_historical_pair_signature_retains_direction_flag_and_lines(self):
        original = pair_signature(("a", "b"), "1", False, [4, 8])
        self.assertEqual(original, pair_signature(("b", "a"), "2", False, [8, 4]))
        self.assertNotEqual(original, pair_signature(("b", "a"), "1", False, [8, 4]))
        self.assertNotEqual(original, pair_signature(("a", "b"), "1", True, [4, 8]))
        self.assertNotEqual(original, pair_signature(("a", "b"), "1", False, [4, 9]))


    def test_reference_correspondence_only_reclassifies_matching_frequency(self):
        sources = {"as_of": "2026-10-22", "master_source": {}, "table_source": {}}
        master = {"章": "2", "部": "3", "区分": "D004-2", "項番": "1",
                  "準用元区分": "D004-2", "準用元項番": "1", "告示等識別区分1": "5",
                  "点数識別": "3", "新又は現点数": "5000.00", "基準日に使用可能": "1"}
        entry = {"master": master, "lean": None, "reason_type": "準用の由来・項目未確定"}
        audit = dict(sources, mapping_by_code={"synthetic": entry})
        row = {"codes": ["synthetic"], "classification": UNKNOWN, "reason": entry["reason_type"],
               "unit": "53", "limit": 1, "special": False}
        previous = dict(sources, after={"frequency": {UNKNOWN: 3}, "exclusion_month": {UNKNOWN: 1}},
                        rows={"frequency": [row, dict(row, special=True), dict(row, unit="121")],
                              "exclusion_month": [dict(row, codes=["synthetic", "other"])]})
        report = review_d004_2_references(previous, audit, {"synthetic": "4/e"})
        self.assertEqual(report["after"]["frequency"], {DIFFERENCE: 1, UNKNOWN: 2})
        self.assertEqual(report["after"]["exclusion_month"], {UNKNOWN: 1})
        self.assertEqual(report["code_correspondence"]["mapped_after"], 1)
        self.assertEqual(report["references"]["synthetic"]["pdf_page"], 3)
        self.assertEqual(previous["rows"]["frequency"][0]["classification"], UNKNOWN)
        master["準用元項番"] = "2"
        with self.assertRaises(ValueError):
            review_d004_2_references(previous, audit, {"synthetic": "4/e"})
