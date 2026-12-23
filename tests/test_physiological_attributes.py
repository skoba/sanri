"""実コード・実点数に依存しない第3節の属性境界。"""

from types import SimpleNamespace as Row
import unittest

from tools.audit_physiological import assess, reverse_cases
from tools.physiological_attributes import DIFF, MATCH, UNKNOWN, age, count, facility
from tools.physiological_screen import BIOCHEM, SCOPE_BIOPSY, ENDPOINT_REVIEW, SCREEN


def base(d, item, number=1):
    return dict(division=d, kind="base", number=number, item=item, points=17)


class Attributes(unittest.TestCase):
    def test_facility(self):
        r = Row(facility_codes=(0,), reduction_facility=7)
        result = facility(r, base("D239", "magnetic", 3))
        self.assertEqual(result["label"], MATCH)
        self.assertTrue(result["reduction_match"])
        self.assertFalse(result["filing_required"])
        self.assertEqual(facility(r, base("D239", "singleFiber", 4))["label"], UNKNOWN)
        result = facility(r, base("D282-3", "contact4", 4))
        self.assertEqual(result["label"], DIFF)
        self.assertTrue(result["conforms"])
        self.assertFalse(result["filing_required"])
        r.facility_codes = (8,)
        self.assertFalse(facility(r, base("D210-3", "implantedEcg"))["filing_required"])
        p = base("D215", "fetalEcho", 3)
        self.assertEqual(facility(r, p)["label"], MATCH)
        self.assertEqual(facility(r, dict(p, kind="note"))["label"], UNKNOWN)

    def test_fixed_targets(self):
        p = base("D206", "rightHeartCatheter")
        r = Row(age_kind="0", age_bounds=("00", "00"), age_additions=[("00", "AA", 1), ("AA", "03", 2)])
        targets = {}
        fixed = {}
        for lo, hi, code in r.age_additions:
            points = 51 if code == 1 else 17
            targets[str(code)] = Row(age_bounds=(lo, hi), point_kind="3", age_kind="0", points=points)
            suffix = "true" if code == 1 else "false"
            fixed[str(code)] = dict(p, item=f"(rightHeartCatheter, {suffix})", kind="note", points=points)
        self.assertEqual(age(r, p, targets, fixed)["label"], MATCH)
        self.assertEqual(age(r, p, targets, {})["label"], UNKNOWN)
        targets["2"].point_kind = "5"
        self.assertEqual(age(r, p, targets, fixed)["label"], UNKNOWN)
        targets.pop("2")
        self.assertEqual(age(r, p, targets, fixed)["label"], UNKNOWN)

    def test_age_band(self):
        r = Row(age_kind="0", age_bounds=("06", "00"), age_additions=[])
        p = base("D261", "refraction", 2)
        self.assertEqual(age(r, p, {}, {})["label"], MATCH)
        r.age_bounds = ("00", "00")
        self.assertEqual(age(r, p, {}, {})["label"], UNKNOWN)

    def test_count_keeps_multiple_units(self):
        rows = [dict(unit="a", limit=3, special=False, label=DIFF),
                dict(unit="b", limit=1, special=False, label=MATCH)]
        self.assertEqual(count(Row(max_count=0), rows)["label"], UNKNOWN)
        self.assertEqual(count(Row(max_count=3), rows)["label"], DIFF)
        self.assertEqual(count(Row(max_count=1), rows)["units"], ["b"])
        rows[1]["special"] = True
        self.assertEqual(count(Row(max_count=1), rows)["label"], UNKNOWN)

    def test_month_and_simultaneous(self):
        pair = [base("D215", "intravascularUltrasound", 5), base("D324", "vessel", 0)]
        row = dict(unit="3", special=False)
        self.assertEqual(assess("inclusion", row, pair)[0], DIFF)
        self.assertEqual(assess("inclusion", row, pair[::-1])[0], UNKNOWN)
        self.assertEqual(assess("inclusion", dict(row, special=True), pair)[0], UNKNOWN)
        self.assertEqual(assess("inclusion", dict(row, unit="1"), pair)[0], UNKNOWN)

    def test_reverse(self):
        pending = {k for k, v in SCREEN.items() if v.startswith(("構成費用", "他部", "方法・", "加算・"))}
        self.assertEqual(set(ENDPOINT_REVIEW), pending)
        mapped = {"a": base("D287", "gh"), "b": base("D308", "stomach")}
        peers = {"x": base("D008", "growthHormone"), "y": base("D414", "biopsy")}
        cases = reverse_cases(mapped, {"inclusion": [{"codes": ["a", "x"]}, {"codes": ["y", "b"]}]}, peers)
        found = {r["clause"]: r["lines"] for r in cases if r["clause"] in (BIOCHEM, SCOPE_BIOPSY)}
        self.assertEqual(found, {BIOCHEM: [1], SCOPE_BIOPSY: []})
