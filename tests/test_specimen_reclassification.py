from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tools.specimen_reclassification import (
    DIFFERENCE, OUTSIDE, REFERENCE_REASON, SIMULTANEOUS_REASON, SOURCE_CONFLICT, UNKNOWN, UNMODELED,
    frequency, inclusion, monthly, pair_signature,
    review_d004_2_references, review_master_record, review_non_simultaneous,
    remaining_simultaneous_rows, review_remaining_simultaneous, review_simultaneous,
    review_simultaneous_references, reviewed_classification,
    simultaneous, simultaneous_classification,
)


class SpecimenReclassificationTests(unittest.TestCase):
    def test_source_review_moves_only_a_confirmed_projection(self):
        row = {"special": False}
        finding = {"source_scope": "該当", "target_confirmed": True,
                   "unit_confirmed": True, "direction_confirmed": True, "projection": DIFFERENCE}
        self.assertEqual(reviewed_classification(row, finding), DIFFERENCE)
        for condition in ("target_confirmed", "unit_confirmed", "direction_confirmed"):
            with self.subTest(condition=condition):
                self.assertEqual(reviewed_classification(
                    row, {key: value for key, value in finding.items() if key != condition}
                ), UNKNOWN)
        self.assertEqual(reviewed_classification(row, dict(finding, source_scope="明記範囲外")),
                         UNKNOWN)
        self.assertEqual(reviewed_classification({"special": True}, finding), UNKNOWN)

    def test_review_updates_counts_and_preserves_unreviewed_rows(self):
        version = dict(as_of="2001-01-01", master_source="synthetic-master",
                       table_source="synthetic-table")
        record = SimpleNamespace(division="D999", item=1, name="合成検査", point_kind="3",
                                 points_text="99", ref_division=None, ref_item=0)
        fields = dict(codes=["synthetic"], unit="999", limit=1, special=False, direction=None)
        first = dict(fields, classification=UNKNOWN, reason="旧判定", lines=[101])
        second = dict(first, lines=[102])
        untouched = dict(first, lines=[103])
        previous = dict(version, after={"frequency": {UNKNOWN: 2},
                                        "exclusion_simultaneous": {UNKNOWN: 1}},
                        rows={"frequency": [first, second], "exclusion_simultaneous": [untouched]})
        evidence = dict(fields, position=[101], master=[review_master_record(record)],
                        clauses=["synthetic/item/1"], pdf_pages={"synthetic": [1]}, reason="原本確認",
                        source_scope="該当", target_confirmed=True, unit_confirmed=True,
                        direction_confirmed=True, projection=DIFFERENCE)
        unresolved = dict(evidence, position=[102], unit_confirmed=False, reason="単位不明")
        reviewed = dict(version, findings={"frequency": [evidence, unresolved]})

        with patch("tools.specimen_reclassification.REVIEW_3A_5J", {"frequency": 2}):
            result = review_non_simultaneous(previous, version, {"synthetic": record}, reviewed)
            with self.assertRaisesRegex(ValueError, "表の行"):
                changed = dict(reviewed, findings={"frequency": [dict(evidence, limit=2), unresolved]})
                review_non_simultaneous(previous, version, {"synthetic": record}, changed)

        self.assertEqual(result["rows"]["exclusion_simultaneous"], [untouched])
        self.assertEqual(result["after"]["frequency"], {UNKNOWN: 1, DIFFERENCE: 1})
        self.assertEqual(result["delta"]["frequency"], {UNKNOWN: -1, DIFFERENCE: 1})
        self.assertEqual(result["remaining"]["frequency"], {"単位不明": 1})
        self.assertEqual(previous["rows"]["frequency"], [first, second])

    def test_three_method_rule_is_a_projection_difference(self):
        keys = {("D011", "pf4IgG"), ("D011", "pf4IgGmA")}
        row = {"direction": "3", "special": False}
        self.assertEqual(simultaneous(row, keys)["classification"], DIFFERENCE)
        self.assertIsNone(simultaneous(dict(row, special=True), keys))
        self.assertIsNone(simultaneous(dict(row, direction="1"), keys))

    def test_simultaneous_review_selects_only_the_fixed_reason(self):
        table = "exclusion_simultaneous"
        version = dict(as_of="2001-01-01", master_source="合成", table_source="合成")
        records = {code: SimpleNamespace(
            division="D999", item=i, name=f"合成検査{i}", point_kind="3",
            points_text="99", ref_division=None, ref_item=0,
        ) for i, code in enumerate(("a", "b"), 1)}
        fields = dict(codes=["a", "b"], unit=table, limit=None, special=False, direction="3")
        row = dict(fields, classification=UNKNOWN, reason=SIMULTANEOUS_REASON, lines=[11, 12],
                   candidate_clauses=["synthetic/item/1"], lean_candidates=[{"same": False}])
        untouched = dict(row, lines=[21, 22], reason="別の理由")
        previous = dict(version, rows={table: [row, untouched]}, after={table: {UNKNOWN: 2}})
        finding = dict(fields, position=row["lines"], clauses=row["candidate_clauses"],
                       lean_candidates=row["lean_candidates"],
                       master=[review_master_record(r) for r in records.values()],
                       pdf_pages={"synthetic": [1]}, reason="合成した射影差",
                       endpoint_review="両端", clause_review="併施", table_review="同時",
                       lean_review="確認済みの群", source_scope="該当", target_confirmed=True,
                       unit_confirmed=True, direction_confirmed=True, projection=DIFFERENCE)
        with patch("tools.specimen_reclassification.REVIEW_3A_5K", {table: 1}):
            result = review_simultaneous(previous, version, records,
                                         dict(version, findings={table: [finding]}))
            with self.assertRaisesRegex(ValueError, "表の行"):
                review_simultaneous(previous, version, records, dict(
                    version, findings={table: [dict(finding, position=untouched["lines"])]}))
        self.assertEqual(result["rows"][table][1], untouched)
        self.assertEqual(result["delta"][table], {UNKNOWN: -1, DIFFERENCE: 1})
        self.assertEqual(result["remaining"][table], {"別の理由": 1})
        self.assertEqual(simultaneous_classification(
            row, dict(finding, projection="未形式化", unit_confirmed=False)), UNMODELED)
        self.assertEqual(simultaneous_classification(
            row, dict(finding, projection=None, unit_confirmed=False)), UNKNOWN)
        mismatch = dict(finding, projection=SOURCE_CONFLICT, direction_confirmed=False)
        with self.assertRaisesRegex(ValueError, "不一致の具体的な根拠"):
            simultaneous_classification(row, mismatch)
        self.assertEqual(simultaneous_classification(
            row, dict(mismatch, conflict="合成通知は片端だけを除外し、表は択一")), SOURCE_CONFLICT)

    def test_monthly_review_requires_reviewed_code_pair(self):
        keys = {("D004-2", "complex"), ("D006-27", "metEx14")}
        row = {"direction": "3", "special": False, "codes": ["a", "b"]}
        self.assertIsNone(monthly(row, keys, {frozenset(("a", "c"))}))
        detail = monthly(row, keys, {frozenset(("b", "a"))})
        self.assertEqual(detail["clauses"], ["notice/D006-27/paragraph/4/i"])

    def test_reference_review_connects_only_the_fixed_subset_to_prior_counts(self):
        table = "exclusion_simultaneous"
        version = dict(as_of="2001-01-01", master_source="合成", table_source="合成")
        record = SimpleNamespace(division="D999", item=1, name="合成検査", point_kind="3",
                                 points_text="99", ref_division="D999", ref_item=1)
        fields = dict(codes=["a", "b"], unit=table, limit=None, special=False, direction="1")
        row = dict(fields, classification=UNKNOWN, reason=REFERENCE_REASON, lines=[11, 12],
                   candidate_clauses=[], lean_candidates=[])
        untouched = dict(row, reason="別の理由", lines=[21, 22])
        previous = dict(version, rows={table: [row, untouched]}, after={table: {UNKNOWN: 2}})
        master = review_master_record(record)
        finding = dict(fields, position=row["lines"], clauses=[], lean_candidates=[],
                       master=[master, master], pdf_pages={"notice": [2]}, reason="合成根拠",
                       endpoint_review=["両端"], clause_review=["併施"], table_review="同時",
                       lean_review="確認済みの群", source_scope="該当", target_confirmed=True,
                       unit_confirmed=True, direction_confirmed=True, projection=DIFFERENCE)
        reference = dict(master=master, clause="合成条項", document="合成PDF",
                         pdf_page=2, lean_item="synthetic", scope="合成条件")
        reviewed = dict(version, findings={table: [finding]}, references={"a": reference},
                        source_search={"notice": "探索範囲"})
        audit = dict(version, mapping_by_code={"a": {"reason_type": REFERENCE_REASON}})
        baseline = dict(version, references={}, code_correspondence=dict(
            total=4, mapped_after=2, unresolved_references_after=2))
        records = {"a": record, "b": record}
        with patch("tools.specimen_reclassification.REVIEW_3A_5L", {table: 1}):
            result = review_simultaneous_references(previous, audit, records, reviewed, baseline)
            with self.assertRaisesRegex(ValueError, "固定分母"):
                review_simultaneous_references(dict(previous, rows={table: [untouched]}),
                                               audit, records, reviewed, baseline)
            with self.assertRaisesRegex(ValueError, "準用コード対応"):
                review_simultaneous_references(previous, audit, records, reviewed,
                                               dict(baseline, references={"a": reference}))
        self.assertEqual(result["rows"][table][1], untouched)
        self.assertEqual(result["delta"][table], {UNKNOWN: -1, DIFFERENCE: 1})
        self.assertEqual(result["code_correspondence"], dict(
            total=4, mapped_before=2, mapped_after=3,
            unresolved_references_before=2, unresolved_references_after=1))
        special = dict(row, direction="3", special=True)
        self.assertEqual(simultaneous_classification(
            special, dict(finding, direction="3", special=True), reference_review=True), UNKNOWN)

    def test_remaining_simultaneous_review_checks_baseline_and_preserves_other_rows(self):
        table = "exclusion_simultaneous"
        version = dict(as_of="2001-01-01", master_source="合成", table_source="合成")
        record = SimpleNamespace(division="D999", item=1, name="合成検査", point_kind="3",
                                 points_text="99", ref_division=None, ref_item=0)
        fields = dict(codes=["a", "b"], unit=table, limit=None, special=False, direction="3")
        row = dict(fields, classification=UNKNOWN, reason="合成の理由", lines=[11, 12],
                   candidate_clauses=[], lean_candidates=[])
        special = dict(row, lines=[21, 22], special=True)
        reviewed_earlier = dict(row, lines=[31, 32], source_review={"reason": "前工程"})
        previous = dict(version, rows={table: [row, special, reviewed_earlier]},
                        after={table: {UNKNOWN: 3}}, code_correspondence={}, references={})
        baseline = dict(version, rows={table: [row, special]})
        finding = dict(fields, position=row["lines"], clauses=[], lean_candidates=[],
                       master=[review_master_record(record)] * 2, pdf_pages={"notice": [2]},
                       reason="合成根拠", endpoint_review=["両端"], clause_review=["併施"],
                       table_review="同時", lean_review="確認済み群", source_scope="該当",
                       target_confirmed=True, unit_confirmed=True, direction_confirmed=True,
                       projection=DIFFERENCE)
        special_finding = dict(finding, position=special["lines"], special=True)
        reviewed = dict(version, findings={table: [finding, special_finding]}, source_search={})
        records = {"a": record, "b": record}

        self.assertEqual(remaining_simultaneous_rows(previous, baseline), [row, special])
        result = review_remaining_simultaneous(previous, version, records, reviewed, baseline)
        self.assertEqual(result["delta"][table], {UNKNOWN: -1, DIFFERENCE: 1})
        self.assertEqual(result["rows"][table][0]["source_review"], finding)
        self.assertEqual(result["rows"][table][1]["classification"], UNKNOWN)
        self.assertEqual(result["rows"][table][2], reviewed_earlier)
        with self.assertRaisesRegex(ValueError, "3a-5i"):
            remaining_simultaneous_rows(previous, dict(baseline, rows={table: [row]}))
        with self.assertRaisesRegex(ValueError, "固定分母"):
            review_remaining_simultaneous(
                previous, version, records, dict(reviewed, findings={table: [finding]}), baseline)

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
