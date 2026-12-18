"""架空の条項・点数による台帳の突合せテスト。"""

import unittest

from tools.fee_coverage import clause_paths
from tools.fee_ledger import clause_coverage, compare_points


class FeeLedgerTests(unittest.TestCase):
    def test_clause_paths_and_chapter(self):
        rule = {"id": "primary/Z001/item/2..3+primary/Z001/note/1",
                "kind": "primaryText", "module": "Sanri.Test"}
        headings = [
            {"code": "Z001", "chapter": 2, "status": "listed",
             "item_note_paths": ["item/2", "item/3", "item/4", "note/1"]},
            {"code": "Z001", "chapter": 3, "status": "listed"},
            {"code": "Z002", "chapter": 2, "status": "deleted"},
        ]
        report = clause_coverage({"rows": headings}, [rule])
        first, second = report["divisions"]
        self.assertEqual((first["item_note_matched"], first["item_note_total"]), (3, 4))
        self.assertEqual(second["status"], "未着手")
        self.assertIsNone(second["item_note_total"])
        self.assertEqual(report["divisions_with_item_note_total"], 1)
        with self.assertRaises(ValueError):
            clause_paths({**rule, "kind": "notification"})

    def test_numbered_note_branch_id(self):
        self.assertEqual(clause_paths({"id": "primary/Z001/note/2/i", "kind": "primaryText"}),
                         [("primary", "Z001", "note", "2", "i")])

    def test_physiology_comparison_keys(self):
        from tools.fee_ledger import primary_key
        for group, label, number in [("14", "筋電図検査", 1), ("18", "その他", 2), ("14", "その他", 0)]:
            row = {"区分": "D241", "項番": "0", "省略漢字名称": "合成" + label,
                   "検査等実施判断グループ区分": group}
            self.assertEqual(primary_key(row, "base"), ("D241", number, "base"))
        eeg = {"区分": "D235", "項番": "0", "省略漢字名称": "合成検査"}
        self.assertEqual(primary_key(eeg, "note"), ("D235", 1, "note"))
        self.assertEqual(primary_key(eeg, "base"), ("D235", 0, "base"))
        eeg["省略漢字名称"] += "（他医描写）"
        self.assertEqual(primary_key(eeg, "base"), ("D235", 2, "note"))
        for division, numbers in [("D206", [(3, 1), (4, 2), (5, 3), (6, 4),
                                             (7, 5), (8, 6), (9, 10)]),
                                  ("D215", [(6, 1), (7, 2), (8, 7)]), ("D230", [(3, 1)]), ("D250", [(7, 0)]),
                                  ("D256", [(4, 2)]), ("D261", [(4, 0)]), ("D264", [(1, 0)]),
                                  ("D207", [(3, 1)]), ("D210", [(3, 2)]), ("D211", [(0, 3)])]:
            for raw, note in numbers:
                row = {"区分": division, "項番": str(raw)}
                self.assertEqual(primary_key(row, "note"), (division, note, "note"))
                self.assertEqual(primary_key(row, "base"), (division, raw, "base"))
        for division, raw, note in [("D208", 5, 0), ("D209", 3, 1), ("D238", 3, 3)]:
            row = {"区分": division, "項番": str(raw), "省略漢字名称": "合成診断"}
            self.assertEqual(primary_key(row, "base"), (division, raw, "base"))
            row["省略漢字名称"] += "（遠隔）" if division == "D238" else "（他医）"
            self.assertEqual(primary_key(row, "base"), (division, note, "note"))

    def test_scope_notes_keep_original_divisions(self):
        from tools.fee_ledger import primary_key
        for d, label, kind, n, result in [
            ("D295", "他医の内視鏡写真診断", "base", 3, "scopeGeneral"),
            ("D295", "超音波内視鏡", "note", 1, "scopeGeneral"),
            ("D306", "狭帯域光", "note", 2, "note"), ("D308", "膵管鏡", "note", 3, "note"),
            ("D308", "造影法", "note", 1, "note"), ("D306", "未知", "note", 0, "note"),
        ]:
            row = {"区分": d, "項番": "0", "省略漢字名称": "架空" + label}
            self.assertEqual(primary_key(row, kind), (d, n, result))
        lean = {"division": "D312", "kind": "note", "number": 0, "points": 123}
        master = {"区分": "D306", "項番": "0", "省略漢字名称": "架空粘膜点墨",
                  "告示等識別区分1": "7", "点数識別": "3", "準用元区分": "",
                  "基準日に使用可能": "1", "新又は現点数": "123.00"}
        for p in (123, 124, None):
            report = compare_points([{**lean, "points": p}, {**lean, "division": "D306", "number": 1}],
                                    [master])
            target = report["comparisons"][-1]
            self.assertEqual(target["status"], "lean_only")
            self.assertEqual(target["shared_reference"]["matched"], p == 123)

    def test_point_groups(self):
        def lean(number, points, kind="base"):
            return {"division": "Z001", "number": number, "points": points, "kind": kind}

        def master(number, points, kind="1", ref="", usable="1"):
            return {"区分": "Z001", "項番": str(number), "新又は現点数": points,
                    "告示等識別区分1": kind, "告示等識別区分2": "1", "点数識別": "3",
                    "準用元区分": ref, "基準日に使用可能": usable}

        report = compare_points(
            [lean(1, 12), lean(2, 20), lean(3, 30), lean(1, 8, "note")],
            [master(1, "12.00"), master(1, "12"), master(2, "21"),
             master(4, "30"), master(1, "8", "7"), master(1, "99", "5", "Z001"),
             master(7, "17", usable="0")],
        )
        self.assertEqual(report["counts"], {
            "base": {"match": 1, "mismatch": 1, "lean_only": 1, "master_only": 1},
            "note": {"match": 1},
        })
        self.assertEqual(report["separate_counts"], {"master_reference": 1})
