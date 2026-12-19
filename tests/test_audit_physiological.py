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
