"""合成の単価・関係だけで射影境界を確認する。"""

from collections import defaultdict
from types import SimpleNamespace
import unittest

from tools.audit_physiological import assess, identify, reverse_cases, MATCH, DIFF, UNKNOWN


def point(d, item):
    return dict(division=d, item=item, kind="base", points=123)


class PhysiologicalAudit(unittest.TestCase):
    def test_type_requires_structure_and_price(self):
        record = SimpleNamespace(division="D285", item=1, name="合成（簡易）", judgment_group=0,
                                 in_out="0", point_kind="3", ref_division=None, points=123,
                                 notice_kind="1", schedule_kind="1")
        choices = defaultdict(list)
        choices["D285", 1, "base"] = [point("D285", i) for i in ("screening", "otherEasy")]
        self.assertEqual(identify(record, choices)[0]["item"], "screening")
        record.points = 124
        self.assertIsNone(identify(record, choices)[0])
        record.points = 123
        record.ref_division = "D999"
        self.assertIsNone(identify(record, choices)[0])

    def test_direction_time_and_special(self):
        points = [point("D285", name) for name in ("screening", "otherEasy")]
        row = dict(direction="3", special=False)
        self.assertEqual(assess("exclusion_day", row, points)[0], DIFF)
        self.assertEqual(assess("exclusion_month", row, points)[0], UNKNOWN)
        for edit in [dict(direction="1"), dict(special=True)]:
            self.assertEqual(assess("exclusion_day", row | edit, points)[0], UNKNOWN)

    def test_shared_limit(self):
        row = dict(unit="131", limit=2, special=False)
        self.assertEqual(assess("frequency", row, [point("D287", "gh")])[0], MATCH)
        self.assertEqual(assess("frequency", row, [point("D287", "tsh")])[0], UNKNOWN)
        walk = dict(unit="147", limit=4, special=False)
        self.assertEqual(assess("frequency", walk, [point("D211-4", "shuttleWalking")])[0], DIFF)

    def test_parent_and_absence(self):
        pair = [point("D211", "exercise"), point("D200", "lung")]
        row = dict(unit="1", special=False)
        self.assertEqual(assess("inclusion", row, pair)[0], MATCH)
        self.assertEqual(assess("inclusion", row, pair[::-1])[0], UNKNOWN)
        self.assertEqual(assess("inclusion", row, [pair[0], None])[0], UNKNOWN)
        result = reverse_cases({"a": pair[0], "b": pair[1]},
                               dict(inclusion=[], exclusion_day=[], frequency=[]))
        self.assertEqual([r["status"] for r in result], [UNKNOWN, UNKNOWN])

    def test_monitor_method_and_duration(self):
        a = dict(point("D220", "monitorFirst"), method="A")
        b = dict(point("D220", "monitorLater"), method="B")
        row = dict(direction="3", special=False)
        self.assertEqual(assess("exclusion_day", row, [a, b])[0], DIFF)
        self.assertEqual(assess("exclusion_day", row, [a, dict(b, method="A")])[0], UNKNOWN)
        for unit, limit, label in [("121", 1, MATCH), ("131", 7, UNKNOWN)]:
            self.assertEqual(assess("frequency", dict(unit=unit, limit=limit, special=False), [a])[0], label)

    def test_pulmonary_side(self):
        row = dict(direction="3", special=False)
        pressure = point("D230", "pulmonaryHour")
        for item, label in [("rightHeartCatheter", DIFF), ("leftHeartCatheter", UNKNOWN)]:
            pair = [point("D206", item), pressure]
            self.assertEqual(assess("exclusion_day", row, pair)[0], label)
            self.assertEqual(assess("exclusion_day", row, pair[::-1])[0], label)

    def test_sleep_simultaneous_only(self):
        row = dict(direction="3", special=False)
        parent = point("D237", "managed")
        child = point("D239", "synthetic")
        table = "exclusion_simultaneous"
        self.assertEqual(assess(table, row, [parent, child])[0], MATCH)
        self.assertEqual(assess(table, row, [child, parent])[0], MATCH)
        self.assertEqual(assess(table, dict(row, special=True), [child, parent])[0], UNKNOWN)
        self.assertEqual(assess(table, dict(row, direction="1"), [child, parent])[0], UNKNOWN)
        self.assertEqual(assess("exclusion_day", row, [parent, child])[0], UNKNOWN)
        self.assertEqual(assess(table, row, [parent, point("D237-2", "latency")])[0], UNKNOWN)
        self.assertEqual(assess(table, row, [parent, dict(child, kind="note")])[0], UNKNOWN)
        cases = reverse_cases({"a": child, "b": parent}, {table: [dict(codes=["b", "a"])]})
        self.assertEqual(cases[0]["lines"], [1])

    def test_echo_and_shared_month(self):
        pair = [point("D215", "mMode"), point("D208", "ecg12Lead")]
        row = dict(unit="3", special=False)
        self.assertEqual(assess("inclusion", row, pair)[0], MATCH)
        self.assertEqual(assess("inclusion", dict(row, unit="1"), pair)[0], UNKNOWN)
        self.assertEqual(assess("inclusion", row, pair[::-1])[0], UNKNOWN)
        self.assertEqual(assess("frequency", dict(unit="131", limit=2, special=False),
                                [point("D216-2", "synthetic")])[0], DIFF)

    def test_origin_is_separate_from_unit_price(self):
        from tools.audit_physiological import origin
        r = SimpleNamespace(division="D235", ref_division="D214", ref_item=2, name="ＥＥＧ合成")
        self.assertEqual(origin(r)[:2], ("2", 418))
        r.ref_item = 6
        self.assertIsNone(origin(r))
        r.ref_item = 2
        r.ref_division = "D999"
        self.assertIsNone(origin(r))
