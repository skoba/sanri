from types import SimpleNamespace
import unittest

from tools.specimen_reclassification import (
    DIFFERENCE, OUTSIDE, frequency, inclusion, monthly, pair_signature, simultaneous,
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
