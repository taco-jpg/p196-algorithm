"""Finite positive and rejection cases for exact frozen original-manifest roles."""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1]
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import audit_fixed_original_manifests as A

FIXTURES = None
FIXTURE_PIN = {"git_blob":"8f2d65c8837a540dd604034b8619930d6c5b2070","bytes":2754147,"sha256":"9a02482f9498fd4e237deb17428ab5256e4c38caf3897fa48d29ec3ba5d80825"}


class FixedOriginalManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        if FIXTURES is not None:
            raw = Path(FIXTURES).read_bytes()
            if A.identity(raw) != FIXTURE_PIN:
                raise ValueError("Exact whole fixture pack changed")
            pack = json.loads(raw)
            if pack["schema"] != "p196.fixed-original-manifest-test-fixtures.v1":
                raise ValueError("Fixture schema")
            cls.raw = {}
            for row in pack["records"]:
                body = row["complete_utf8"].encode("utf-8")
                pin = A.identity(body)
                if pin != row["identity"] or pin["git_blob"] in cls.raw:
                    raise ValueError("Whole fixture identity or uniqueness")
                cls.raw[pin["git_blob"]] = body
        else:
            cls.raw = {blob: A.read_regular(ROOT, row["canonical_path"], A.MAX_BODY)
                       for blob, row in cls.table.items()}
        if set(cls.raw) != set(cls.table):
            raise ValueError("Exact eighteen-fixture domain")
        for blob, body in cls.raw.items():
            if A.identity(body) != cls.table[blob]["identity"]:
                raise ValueError("Actual original fixture differs")
        cls.values = {blob: json.loads(body) for blob, body in cls.raw.items()}

    def blob(self, prefix):
        found = [blob for blob in self.table if blob.startswith(prefix)]
        self.assertEqual(len(found), 1)
        return found[0]

    def shaped(self, prefix, mutate):
        blob = self.blob(prefix)
        value = copy.deepcopy(self.values[blob])
        mutate(value)
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError)):
            A.verify_metadata(value, self.table[blob])

    def inspected(self, prefix, *, role=None, raw=None, value=None, path="payload/current.json", missing=False):
        blob = self.blob(prefix)
        role = role or self.table[blob]["original_roles"][0]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / path
            if not missing:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(self.raw[blob] if raw is None else raw)
            rows = []
            result = A.inspect(path, self.values[blob] if value is None else value, rows,
                               root=root, validator_role=role)
        return result, rows

    def rejected(self, result):
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertFalse(result["proof_promotion"])
        self.assertEqual(result["native_invocations"], 0)
        self.assertTrue(result["errors"])

    def test01_exact_eighteen_body_twenty_seven_role_domain(self):
        self.assertEqual(len(self.table), 18)
        roles = [role for row in self.table.values() for role in row["original_roles"]]
        self.assertEqual(len(roles), 27)
        self.assertEqual(len(set(roles)), 27)

    def test02_every_complete_original_role_passes_without_payload_credit(self):
        for blob, binding in self.table.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.inspected(blob, role=role)
                    self.assertEqual(result["status"], "inspected")
                    self.assertEqual(result["original_manifest_identity"], binding["identity"])
                    self.assertEqual(len(rows), 1)
                    self.assertFalse(result["external_payloads_rehashed"])
                    self.assertFalse(result["source_or_object_execution"])
                    self.assertFalse(result["runtime_authority_granted"])
                    self.assertFalse(result["canonical_module_verified"])
                    self.assertFalse(result["proof_promotion"])

    def test03_guard_compile_type_axiom_scope_keeps_official_checker_false(self):
        result, _ = self.inspected("1948e0a8")
        self.assertFalse(result["separate_official_object_checker_claimed_by_guard"])
        self.assertFalse(result["official_object_checker_executed_here"])
        self.assertEqual(len(result["source_identity_rows"]), 5)

    def test04_fresh_cache_receipt_remains_historical_metadata(self):
        result, _ = self.inspected("1354d416")
        kinds = [row["kind"] for row in result["source_identity_rows"]]
        self.assertEqual(kinds.count("copied-prior-object"), 43)
        self.assertEqual(kinds.count("recorded-fresh-object"), 2)
        self.assertFalse(result["external_payloads_rehashed"])
        self.assertFalse(result["official_object_checker_executed_here"])

    def test05_frozen_ffba_control_is_not_execution(self):
        result, _ = self.inspected("f991ef12")
        self.assertEqual(result["recorded_manifest_status"], "ROOT_FROZEN_FOR_ONE_EXECUTION")
        self.assertEqual(result["native_invocations"], 0)
        self.assertFalse(result["runtime_authority_granted"])

    def test06_diagnostic_outcome_stays_not_interpreted(self):
        result, _ = self.inspected("c03ae533")
        statuses = {row["pointer"]: row["value"] for row in result["recorded_status_fields"]}
        self.assertEqual(statuses["/native_outcome"], "NOT_INTERPRETED")
        self.assertEqual(statuses["/verified/native_outcome"], "NOT_INTERPRETED")

    def test07_all_177_provider_fingerprints_stay_external(self):
        result, _ = self.inspected("a807553a")
        self.assertEqual(len(result["source_identity_rows"]), 177)
        self.assertFalse(result["external_payloads_rehashed"])

    def test08_original_publication_manifest_is_not_a_new_native_pass(self):
        result, _ = self.inspected("cc415d64")
        self.assertEqual(result["recorded_manifest_status"], "ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION")
        self.assertFalse(result["canonical_module_verified"])

    def test09_renamed_cache_still_requires_its_original_manifest_role(self):
        blob = self.blob("9fbd7daf")
        result, _ = self.inspected(blob, path="subjects/cache.json")
        self.assertEqual(result["status"], "inspected")
        self.assertIn("MANIFEST", result["original_validator_path"])

    def test10_known_schema_wrong_original_role_fails(self):
        result, _ = self.inspected("60da1bd7", role="research/unrelated/MANIFEST.json")
        self.rejected(result)

    def test11_other_exact_body_cannot_occupy_a_selected_role(self):
        result, _ = self.inspected("60da1bd7", raw=self.raw[self.blob("752c4f58")],
                                   value=self.values[self.blob("752c4f58")])
        self.rejected(result)

    def test12_changed_whitespace_is_not_original_whole_bytes(self):
        blob = self.blob("60da1bd7")
        result, _ = self.inspected(blob, raw=self.raw[blob] + b" ")
        self.rejected(result)

    def test13_supplied_parsed_value_must_equal_whole_original(self):
        value = copy.deepcopy(self.values[self.blob("1948e0a8")])
        value["separate_official_object_checker"] = True
        result, _ = self.inspected("1948e0a8", value=value)
        self.rejected(result)

    def test14_missing_current_manifest_fails(self):
        result, _ = self.inspected("1948e0a8", missing=True)
        self.rejected(result)

    def test15_symbolic_link_leaf_fails(self):
        blob = self.blob("1948e0a8")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "real.json").write_bytes(self.raw[blob])
            (root / "link.json").symlink_to(root / "real.json")
            result = A.inspect("link.json", self.values[blob], [], root=root,
                               validator_role=self.table[blob]["original_roles"][0])
        self.rejected(result)

    def test16_symbolic_link_parent_fails(self):
        blob = self.blob("1948e0a8")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "real").mkdir()
            (root / "real" / "input.json").write_bytes(self.raw[blob])
            (root / "link").symlink_to(root / "real", target_is_directory=True)
            result = A.inspect("link/input.json", self.values[blob], [], root=root,
                               validator_role=self.table[blob]["original_roles"][0])
        self.rejected(result)

    def test17_absolute_read_path_fails(self):
        blob = self.blob("1948e0a8")
        result = A.inspect("/outside.json", self.values[blob], [], root=ROOT,
                           validator_role=self.table[blob]["original_roles"][0])
        self.rejected(result)

    def test18_parent_traversal_read_path_fails(self):
        blob = self.blob("1948e0a8")
        result = A.inspect("../outside.json", self.values[blob], [], root=ROOT,
                           validator_role=self.table[blob]["original_roles"][0])
        self.rejected(result)

    def test19_corrupted_binding_table_fails_before_dispatch(self):
        old_file, old_table = A.__file__, A._BINDINGS
        try:
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / A.DATA_FILE).write_bytes(b"{}\n")
                A.__file__ = str(root / "audit_fixed_original_manifests.py")
                A._BINDINGS = None
                with self.assertRaises(ValueError):
                    A.bindings()
        finally:
            A.__file__, A._BINDINGS = old_file, old_table

    def test20_unrelated_schema_is_left_to_existing_dispatch(self):
        rows = []
        result = A.inspect("elsewhere.json", {"schema": "another-existing-schema"}, rows, root=ROOT)
        self.assertIsNone(result)
        self.assertEqual(rows, [])

    def test21_boolean_byte_count_is_rejected(self):
        pin = dict(self.table[self.blob("1948e0a8")]["identity"], bytes=True)
        with self.assertRaises(ValueError):
            A.content_pin(pin)

    def test22_contradictory_git_aliases_are_rejected(self):
        pin = dict(self.table[self.blob("1948e0a8")]["identity"], blob="0" * 40)
        with self.assertRaises(ValueError):
            A.content_pin(pin)

    def test23_selected_source_identity_cannot_change(self):
        self.shaped("1948e0a8", lambda v: v["build_order"][0]["source"].update(git_blob="0" * 40))

    def test24_guard_official_checker_promotion_fails(self):
        self.shaped("1948e0a8", lambda v: v.update(separate_official_object_checker=True))

    def test25_guard_retry_promotion_fails(self):
        self.shaped("1948e0a8", lambda v: v.update(automatic_retry_allowed=True))

    def test26_guard_widened_resource_limit_fails(self):
        self.shaped("1948e0a8", lambda v: v["limits"].update(timeout_seconds=2400))

    def test27_guard_source_module_path_mismatch_fails(self):
        self.shaped("1948e0a8", lambda v: v["build_order"][0].update(relative_source="P196/Other.lean"))

    def test28_guard_ordered_axiom_count_mismatch_fails(self):
        self.shaped("1948e0a8", lambda v: v["counts"].update(new_guard_ordered_axioms=42))

    def test29_guard_imported_type_audit_mismatch_fails(self):
        self.shaped("1948e0a8", lambda v: v["build_order"][0]["public_type_audit"].update(public_type_count=999))

    def test30_guard_duplicate_source_index_fails(self):
        self.shaped("1948e0a8", lambda v: v["build_order"][1].update(index=0))

    def test31_cache_provider_work_cannot_be_invented(self):
        self.shaped("1354d416", lambda v: v["restored_rows"][0].update(provider_compiler_invocations=1))

    def test32_cache_original_member_identity_mismatch_fails(self):
        self.shaped("1354d416", lambda v: v["restored_rows"][0]["member_pins"]["source"].update(git_blob="0" * 40))

    def test33_cache_unsafe_receipt_path_fails(self):
        self.shaped("1354d416", lambda v: v["restored_rows"][0]["original_members"].update(receipt="../RECEIPT.json"))

    def test34_cache_fresh_object_wrong_generation_fails(self):
        self.shaped("1354d416", lambda v: v["verified_new_guard_objects"][0]["fresh"].update(origin="ORIGINAL_GUARD12_SOURCE_BUILD"))

    def test35_ffba_preparation_cannot_gain_native_entries(self):
        self.shaped("f991ef12", lambda v: v.update(native_source_entries_at_preparation=1))

    def test36_ffba_checker_identity_change_fails(self):
        self.shaped("f991ef12", lambda v: v["checker"].update(commit="0" * 40))

    def test37_ffba_axiom_policy_change_fails(self):
        self.shaped("f991ef12", lambda v: v["allowed_axioms"].append("sorryAx"))

    def test38_ffba_rejected_predecessor_cannot_be_accepted(self):
        self.shaped("eeb51fd6", lambda v: v["source_selection"][0]["predecessor"].update(disposition="ACCEPTED"))

    def test39_ffba_source_review_cannot_become_native_review(self):
        self.shaped("7fc200e7", lambda v: v["source_selection"][0]["source_review"].update(status="NATIVE_PASS"))

    def test40_ffba_duplicate_selected_source_fails(self):
        self.shaped("7fc200e7", lambda v: v["source_selection"][1].update(module=v["source_selection"][0]["module"]))

    def test41_provider_source_locator_identity_mismatch_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["source"]["kind"] == "public_git_utf8_source_blob")
            row["locators"]["source"]["pin"]["git_blob"] = "0" * 40
        self.shaped("a807553a", mutate)

    def test42_whole_embedded_archive_descriptor_mismatch_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["object"]["kind"] == "existing_archive_descriptor")
            row["locators"]["object"]["complete_descriptor_text"] += " "
        self.shaped("a807553a", mutate)

    def test43_opaque_literal_part_gap_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["object"]["kind"] == "existing_raw_base64_literal_parts")
            row["locators"]["object"]["literal_parts"][0]["start"] = 1
        self.shaped("a807553a", mutate)

    def test44_exporter_segment_outside_part_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["object"]["kind"] == "existing_exporter04_record_segments")
            segment = row["locators"]["object"]["complete_record_locator"]["segments"][0]
            segment["part_end_exclusive"] = segment["part"]["bytes"] + 1
        self.shaped("a807553a", mutate)

    def test45_encoded_original_object_binding_mismatch_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["object"]["kind"] == "existing_original_encoded_record")
            row["locators"]["object"]["complete_binding"]["raw"]["bytes"] += 1
        self.shaped("a807553a", mutate)

    def test46_partial_diagnostic_cannot_be_promoted_to_whole(self):
        def mutate(value):
            next(x for x in value["selected"] if not x["complete"])["complete"] = True
        self.shaped("c03ae533", mutate)

    def test47_diagnostic_census_source_binding_mismatch_fails(self):
        def mutate(value):
            row = value["selected"][0]["row"]
            value["rows"][row][3] = "0" * 40
        self.shaped("c03ae533", mutate)

    def test48_publication_alias_must_preserve_exact_payload(self):
        self.shaped("cc415d64", lambda v: v["identical_payload_aliases"][0]["original"].update(git_blob="0" * 40))

    def test49_publication_member_must_exist_in_both_censuses(self):
        self.shaped("cc415d64", lambda v: v["selected"][0].update(wrapper_member="missing/member.json"))

    def test50_other_schema_version_is_not_accepted_by_family_name(self):
        self.shaped("1948e0a8", lambda v: v.update(schema="P196_ORIGINAL_GUARD13_NATIVE_MANIFEST_V2"))

    def test51_failed_and_unentered_receipt_fields_stay_literal(self):
        blob = self.blob("eeb51fd6")
        value = self.values[blob]
        expected = self.table[blob]["status_fields"]
        self.assertEqual(A.status_fields(value), expected)
        self.assertTrue(any("REJECTED" in str(row["value"]) for row in expected))
        self.assertTrue(any("UNENTERED" in str(row["value"]) for row in expected))
        changed = copy.deepcopy(value)
        changed["prior_source_current_disposition"] = "ALL_ACCEPTED"
        with self.assertRaises(ValueError):
            A.verify_metadata(changed, self.table[blob])


    def test52_qualified_cache_receipt_pin_is_mandatory(self):
        def mutate(value):
            row = next(x for x in value["restored_rows"] if x["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT")
            del row["qualified_receipt"]
        self.shaped("1354d416", mutate)

    def test53_qualified_cache_cannot_gain_new_imported_type_execution(self):
        def mutate(value):
            row = next(x for x in value["restored_rows"] if x["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT")
            row["imported_type_audit_invocations"] = 1
        self.shaped("1354d416", mutate)

    def test54_fresh_provider_cannot_claim_original37_object_identity(self):
        self.shaped("1354d416", lambda v: v["restored_rows"][0].update(historical_original37_object_identity_claim=True))


    def test55_compact_encoded_identity_byte_count_mismatch_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["object"]["kind"] == "existing_original_encoded_record"
                       and "compact_record" in x["locators"]["object"]["complete_binding"])
            row["locators"]["object"]["complete_binding"]["encoded_characters"] += 1
        self.shaped("a807553a", mutate)

    def test56_original_core12_member_kind_mismatch_fails(self):
        def mutate(value):
            row = next(x for x in value if x["locators"]["object"]["kind"] == "existing_original_encoded_record"
                       and x["locators"]["object"]["complete_binding"].get("original_raw_manifest_member", {}).get("prefix_key")
                           == "core12OriginalCompletePrefix")
            row["locators"]["object"]["complete_binding"]["original_raw_manifest_member"]["kind"] = "source"
        self.shaped("a807553a", mutate)


def main():
    global FIXTURES
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures", type=Path)
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    FIXTURES = args.fixtures
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(FixedOriginalManifestTests)
    expected = suite.countTestCases()
    names = sorted(name for name in dir(FixedOriginalManifestTests) if name.startswith("test"))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"schema": "p196.fixed-original-manifest-cases.v1",
              "status": "PASS" if result.wasSuccessful() else "FAIL",
              "expected": expected, "tests_run": result.testsRun, "case_names": names,
              "failures": [test.id() for test, _ in result.failures],
              "errors": [test.id() for test, _ in result.errors],
              "skipped": [test.id() for test, _ in result.skipped],
              "helper": A.identity(Path(A.__file__).read_bytes()),
              "binding_table": A.DATA_PIN, "tests": A.identity(Path(__file__).read_bytes()),
              "fixture_pack": FIXTURE_PIN if args.fixtures else None,
              "native_invocations": 0, "original_endpoint_requests": 0,
              "qualification": "Only the exact historical metadata readers and refusal cases execute. No original Lean source, object, checker or transport workflow runs."}
    if args.evidence:
        args.evidence.parent.mkdir(parents=True, exist_ok=True)
        args.evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 0 if result.wasSuccessful() and result.testsRun == expected == 56 and not result.skipped else 1


if __name__ == "__main__":
    raise SystemExit(main())
