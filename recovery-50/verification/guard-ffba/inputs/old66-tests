"""Owned positive and refusal cases for the fixed-interval historical adapter."""
import argparse
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

TOOLS = Path(__file__).resolve().parents[1]
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import audit_fixed_interval_manifests as A

FIXTURES = None
FIXTURE_PIN = {"git_blob":"fec9915800f003ec9a7775f0f1945b188d9fffc0","bytes":6841393,"sha256":"4437c063edadfecd6f8e7a6fbf0286a712beb7c0e5355a4ca25d403e872de1a4"}


class FixedIntervalManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        if FIXTURES:
            raw = Path(FIXTURES).read_bytes()
            if A.B.identity(raw) != FIXTURE_PIN:
                raise ValueError("Whole interval fixture identity")
            pack = json.loads(raw)
            if pack["schema"] != "p196.fixed-interval-manifest-fixtures.v1":
                raise ValueError("Interval fixture schema")
            cls.raw = {}
            for row in pack["records"]:
                body = row["complete_utf8"].encode("utf-8")
                pin = A.B.identity(body)
                if pin != row["identity"] or pin["git_blob"] in cls.raw:
                    raise ValueError("Whole fixture identity/uniqueness")
                cls.raw[pin["git_blob"]] = body
        else:
            cls.raw = {blob: A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
                       for blob, row in cls.table.items()}
        if set(cls.raw) != set(cls.table):
            raise ValueError("Exact twenty-two whole fixtures")
        for blob, body in cls.raw.items():
            if A.B.identity(body) != cls.table[blob]["identity"]:
                raise ValueError("Actual whole original fixture differs")
        cls.values = {blob: json.loads(body) for blob, body in cls.raw.items()}

    def blob(self, prefix):
        hits = [blob for blob in self.table if blob.startswith(prefix)]
        self.assertEqual(len(hits), 1)
        return hits[0]

    def value(self, prefix):
        return copy.deepcopy(self.values[self.blob(prefix)])

    def shaped(self, prefix, mutate):
        value = self.value(prefix)
        mutate(value)
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            A.verify_metadata(value, self.table[self.blob(prefix)])

    def inspected(self, prefix, *, role=None, raw=None, value=None, path="payload/current.json", missing=False):
        blob = self.blob(prefix)
        role = role or self.table[blob]["original_roles"][0]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            if not missing:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(self.raw[blob] if raw is None else raw)
            rows = []
            result = A.inspect(path, self.values[blob] if value is None else value, rows,
                               root=root, validator_role=role)
        return result, rows

    def refused(self, result):
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertFalse(result["proof_promotion"])
        self.assertFalse(result["native_acceptance"])
        self.assertEqual(result["native_invocations"], 0)
        self.assertTrue(result["errors"])

    def test01_exact_twenty_two_bodies_thirty_one_new_roles(self):
        self.assertEqual(len(self.table), 22)
        roles = [role for row in self.table.values() for role in row["original_roles"]]
        self.assertEqual(len(roles), 31)
        self.assertEqual(len(set(roles)), 31)
        old = {role for row in A.B.bindings().values() for role in row["original_roles"]}
        self.assertFalse(set(roles) & old)

    def test02_complete_twenty_two_typed_metadata_bodies(self):
        for blob, row in self.table.items():
            with self.subTest(blob=blob):
                result = A.verify_metadata(self.values[blob], row)
                self.assertFalse(result["source_or_object_execution"])
                self.assertFalse(result["canonical_module_verified"])
                self.assertFalse(result["external_payloads_rehashed"])

    def test03_all_thirty_one_actual_original_roles(self):
        count = 0
        for blob, row in self.table.items():
            for role in row["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, receipts = self.inspected(blob, role=role)
                    self.assertEqual(result["status"], "inspected")
                    self.assertEqual(result["original_manifest_identity"], row["identity"])
                    self.assertFalse(result["runtime_authority_granted"])
                    self.assertEqual(len(receipts), 1)
                    count += 1
        self.assertEqual(count, 31)

    def test04_all_old_roles_remain_with_unchanged_inspector(self):
        old = A.B.bindings()
        count = 0
        for row in old.values():
            for role in row["original_roles"]:
                self.assertIsNone(A.inspect("not-read.json", {"schema": row["schema"]}, [],
                                            root="/missing", validator_role=role))
                count += 1
        self.assertEqual(count, 27)

    def test05_unrelated_schema_and_role_return_none(self):
        self.assertIsNone(A.inspect("unrelated.json", {"schema": "UNRELATED"}, [], root="/missing"))

    def test06_known_schema_without_original_role_refused(self):
        result, rows = self.inspected("c105", role="research/unbound/manifest.json")
        self.refused(result)
        self.assertEqual(rows, [])

    def test07_bound_role_with_wrong_schema_refused(self):
        value = self.value("c105")
        value["schema"] = "UNRELATED"
        self.refused(self.inspected("c105", value=value)[0])

    def test08_single_appended_byte_refused(self):
        blob = self.blob("c105")
        self.refused(self.inspected("c105", raw=self.raw[blob] + b" ")[0])

    def test09_parsed_value_must_match_actual_whole_bytes(self):
        value = self.value("c105")
        value["counts"]["source_bytes"] += 1
        self.refused(self.inspected("c105", value=value)[0])
        for field, replacement in (("jobs", True), ("timeout_seconds", 1200.0),
                                   ("timeout_seconds", float("nan"))):
            with self.subTest(field=field, replacement=repr(replacement)):
                typed = self.value("c105")
                typed["limits"][field] = replacement
                self.refused(self.inspected("c105", value=typed)[0])
        value = self.value("c105")
        reordered = {key: value[key] for key in reversed(value)}
        reordered["limits"] = dict(reversed(list(value["limits"].items())))
        result, receipts = self.inspected("c105", value=reordered)
        self.assertEqual(result["status"], "inspected")
        self.assertEqual(len(receipts), 1)

    def test10_missing_current_file_refused(self):
        self.refused(self.inspected("c105", missing=True)[0])

    def test11_path_traversal_refused(self):
        result = A.inspect("../manifest.json", self.value("c105"), [], root="/missing",
                           validator_role=self.table[self.blob("c105")]["original_roles"][0])
        self.refused(result)

    def test12_file_symlink_refused(self):
        blob = self.blob("c105")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "source").write_bytes(self.raw[blob])
            (root / "manifest.json").symlink_to(root / "source")
            result = A.inspect("manifest.json", self.values[blob], [], root=root,
                               validator_role=self.table[blob]["original_roles"][0])
            self.refused(result)

    def test13_parent_symlink_refused(self):
        blob = self.blob("c105")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "real").mkdir()
            (root / "real/manifest.json").write_bytes(self.raw[blob])
            (root / "alias").symlink_to(root / "real", target_is_directory=True)
            result = A.inspect("alias/manifest.json", self.values[blob], [], root=root,
                               validator_role=self.table[blob]["original_roles"][0])
            self.refused(result)

    def test14_selected_body_cap_is_exact(self):
        blob = self.blob("dde7")
        self.assertGreater(self.table[blob]["identity"]["bytes"], A.B.MAX_BODY)
        self.assertEqual(A.MAX_BODY, 1270677)
        self.refused(self.inspected(blob, raw=self.raw[blob] + b"\n")[0])

    def test15_binding_table_byte_change_refused(self):
        held = A._BINDINGS
        try:
            A._BINDINGS = None
            with mock.patch.object(A.B, "read_regular", return_value=b"{}"):
                with self.assertRaises(ValueError):
                    A.bindings()
        finally:
            A._BINDINGS = held

    def test16_another_bound_role_cannot_authorize_body(self):
        other = self.table[self.blob("de3b")]["original_roles"][0]
        self.refused(self.inspected("c105", role=other)[0])

    def test17_new_guard13_roles_preserve_old_body_and_scope(self):
        for prefix in ("1354", "1948"):
            result, rows = self.inspected(prefix)
            self.assertEqual(result["status"], "inspected")
            self.assertEqual(result["native_invocations"], 0)
            self.assertFalse(rows[0]["native_acceptance"])
            self.assertEqual(self.table[self.blob(prefix)]["identity"],
                             A.B.bindings()[self.blob(prefix)]["identity"])

    def test18_old_table_domain_and_one_mib_limit_unchanged(self):
        self.assertEqual(A.B.MAX_BODY, 1048576)
        self.assertEqual(len(A.B.bindings()), 18)
        self.assertEqual(sum(len(row["original_roles"]) for row in A.B.bindings().values()), 27)

    def test19_control_order_must_be_complete(self):
        self.shaped("c105", lambda v: v["build_order"][1].update(index=0))

    def test20_control_source_bytes_are_derived(self):
        self.shaped("c105", lambda v: v["counts"].update(source_bytes=v["counts"]["source_bytes"] + 1))

    def test21_no_guard_official_object_checker_promotion(self):
        self.shaped("de3b", lambda v: v.update(separate_official_object_checker=True))

    def test22_original_guard_limits_unchanged(self):
        self.shaped("e60c", lambda v: v["limits"].update(timeout_seconds=1201))

    def test23_control_module_source_path_corresponds(self):
        self.shaped("c105", lambda v: v["build_order"][0].update(relative_source="P196/Wrong.lean"))

    def test24_planned_source_not_promoted_to_pass(self):
        self.shaped("7eb3", lambda v: v["build_order"][0].update(status="PASS"))

    def test25_guard13_uninvoked_status_retained(self):
        def mutate(v):
            row = next(row for row in v["build_order"] if row["status"] == "ORIGINAL_GUARD13_EXPLICIT_UNINVOKED")
            row["status"] = "FRESH_NEW_SOURCE_UNCOMPILED"
        self.shaped("c105", mutate)

    def test26_held_object_is_counted_separately(self):
        self.shaped("e60c", lambda v: v["counts"].update(quarantined_original_objects=0))

    def test27_held_proof_recompilation_stays_zero(self):
        self.shaped("e60c", lambda v: v["counts"].update(quarantined_proof_source_recompilations=1))

    def test28_held_public_type_count_matches_audit(self):
        self.shaped("e60c", lambda v: v["quarantined_public_type_audit"].update(public_type_count=11))

    def test29_boolean_source_index_is_not_integer(self):
        self.shaped("c105", lambda v: v["build_order"][1].update(index=True))

    def test30_restored_provider_compilation_stays_zero(self):
        self.shaped("64ea", lambda v: v["restored_rows"][0].update(provider_compiler_invocations=1))

    def test31_original_fresh_object_origin_must_match_generation(self):
        self.shaped("0456", lambda v: v["verified_new_guard_objects"][0]["fresh"].update(origin="CURRENT_BUILD"))

    def test32_restored_member_tuple_cannot_change(self):
        self.shaped("0456", lambda v: v["restored_rows"][0]["source"].update(sha256="0" * 64))

    def test33_historical_held_qualification_not_overwritten(self):
        self.shaped("c437", lambda v: v["quarantined_object_qualification"].update(historical_qualification_overwritten=True))

    def test34_cache_partition_includes_one_later_qualified_object(self):
        self.shaped("c437", lambda v: v.update(prior_ready_object_count=v["copied_dependency_count"]))

    def test35_original_type_rejection_is_retained(self):
        self.shaped("c437", lambda v: v["quarantined_object_qualification"]["original_qualified_receipt"].update(status="PASS"))

    def test36_later_type_audit_is_not_official_object_replay(self):
        self.shaped("c437", lambda v: v["quarantined_object_qualification"]["corrected_imported_type_audit"].update(separate_official_object_checker=True))

    def test37_original_source_and_later_type_runs_do_not_collapse(self):
        def mutate(v):
            row = next(row for row in v["restored_rows"] if "original_run" not in row)
            row["original_type_run"] = dict(row["original_source_run"])
        self.shaped("64ea", mutate)

    def test38_original_rejected_qualification_pin_is_required(self):
        def mutate(v):
            row = next(row for row in v["restored_rows"] if "original_run" not in row)
            del row["historical_rejected_qualification"]
        self.shaped("64ea", mutate)

    def test39_held_source_identity_is_same_original_source(self):
        self.shaped("c437", lambda v: v["quarantined_object_qualification"]["source"].update(sha256="0" * 64))

    def test40_arbitrary_restored_run_cannot_be_omitted(self):
        def mutate(v):
            row = next(row for row in v["restored_rows"] if "original_run" in row)
            del row["original_run"]
        self.shaped("64ea", mutate)

    def test41_whole_inverse_before_pin_is_exact(self):
        self.shaped("dde7", lambda v: v["before_pin"].update(sha256="0" * 64))

    def test42_utf16_inverse_offset_must_match_exact_span(self):
        self.shaped("dde7", lambda v: v["edits"][0].update(before_start_utf16=36))

    def test43_utf16_inverse_cannot_omit_changed_span(self):
        self.shaped("dde7", lambda v: v.update(edits=[]))

    def test44_inverse_complete_field_domain_required(self):
        self.shaped("dde7", lambda v: v["changed_top_level_fields"].pop())

    def test45_inverse_presence_is_a_boolean(self):
        self.shaped("dde7", lambda v: v["changed_top_level_fields"][0].update(before_exists=1))

    def test46_json_inverse_before_value_is_exact(self):
        self.shaped("e05b", lambda v: v["top_level_changes"][0].update(before="WRONG"))

    def test47_whole_inverse_key_order_is_preserved(self):
        self.shaped("b607", lambda v: v.update(before_key_order=list(reversed(v["before_key_order"]))))

    def test48_whole_inverse_does_not_execute_sources(self):
        self.shaped("b607", lambda v: v.update(source_execution=1))

    def test49_published_selected_member_must_exist(self):
        self.shaped("62dd", lambda v: v["selected"][0].update(original_member="missing/report.json"))

    def test50_published_byte_alias_must_match(self):
        self.shaped("a017", lambda v: v["identical_payload_aliases"][0]["original"].update(sha256="0" * 64))

    def test51_published_original_inventory_is_unique(self):
        self.shaped("eb37", lambda v: v["original_inventory"].append(dict(v["original_inventory"][0])))

    def test52_publisher_compiler_calls_stay_zero(self):
        self.shaped("1f3e", lambda v: v["io_policy"].update(compiler_calls=1))

    def test53_original_null_hash_is_not_fabricated(self):
        self.shaped("a017", lambda v: v["original_links"]["object_sha256_authority"]["known_anchor"].update(sha256="0" * 64))

    def test54_recovered_object_matches_original_selected_object(self):
        self.shaped("eb37", lambda v: v["original_links"]["object_sha256_authority"]["recovered"].update(sha256="0" * 64))

    def test55_original_report_outcome_cannot_be_relabelled(self):
        self.shaped("62dd", lambda v: v["original_links"].update(original_report_status="CURRENT_CANONICAL_PASS"))

    def test56_ffba_source_only_preparation_has_no_native_entry(self):
        self.shaped("cc9f", lambda v: v.update(native_source_entries_at_preparation=1))

    def test57_ffba_unentered_supersession_is_not_compiler_failure(self):
        self.shaped("461c", lambda v: v["source_selection"][0]["predecessor"].update(observed_original_error=True))

    def test58_ffba_original_timeout_did_not_produce_object(self):
        self.shaped("461c", lambda v: v["source_selection"][2]["predecessor"].update(object_produced=True))

    def test59_ffba_unmeasured_performance_remains_unmeasured(self):
        self.shaped("cc9f", lambda v: v["performance_successor_qualification"].update(performance_improvement_established=True))

    def test60_ffba_original_checker_gate_is_literal(self):
        self.shaped("b16e", lambda v: v["checker"].update(tag="v4.20.0"))

    def test61_ffba_public_audit_scope_cannot_widen(self):
        self.shaped("e994", lambda v: v["source_selection"][0].update(proof_claim="UNIVERSAL_P196_THEOREM"))

    def test62_source_only_manifest_is_not_relabelled_frozen(self):
        self.shaped("cc9f", lambda v: v.update(status="ROOT_FROZEN_FOR_ONE_EXECUTION"))

    def test63_only_two_explicit_incomplete_prior_anchors(self):
        locations = []
        for blob, value in self.values.items():
            complete, partial = A.nested_identities(value)
            self.assertEqual(complete, self.table[blob]["complete_nested_identity_fields"])
            locations.extend((blob, row["pointer"], row["identity"]["sha256"]) for row in partial)
        self.assertEqual(len(locations), 2)
        self.assertEqual({blob for blob, _, _ in locations}, {self.blob("a017"), self.blob("eb37")})
        self.assertTrue(all(path == "/original_links/object_sha256_authority/known_anchor" and sha is None
                            for _, path, sha in locations))

    def test64_boolean_count_cannot_claim_zero_invocations(self):
        self.shaped("de3b", lambda v: v["counts"].update(quarantined_proof_source_recompilations=False))


    def test65_guard17_new_fields_have_explicit_absence(self):
        value = self.value("b607")
        absent = [row for row in value["operations"] if row["before_present"] is False]
        self.assertEqual(len(absent), 4)
        self.assertTrue(all("before" not in row for row in absent))
        self.assertIsNone(A.verify_inverse(value))

    def test66_present_inverse_value_cannot_be_omitted(self):
        def mutate(value):
            row = next(row for row in value["operations"] if row["before_present"] is True)
            del row["before"]
        self.shaped("b607", mutate)


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    names = unittest.defaultTestLoader.getTestCaseNames(FixedIntervalManifestTests)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(FixedIntervalManifestTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"schema": "p196.fixed-interval-manifest-tests.v1",
              "status": "PASS" if result.wasSuccessful() else "FAIL",
              "tests_expected": 66, "tests_run": result.testsRun, "methods": names,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "native_execution": False, "external_payload_acquisition": False}
    if args.evidence:
        Path(args.evidence).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if result.wasSuccessful() and result.testsRun == 66 and len(names) == 66 and not result.skipped else 1


if __name__ == "__main__":
    raise SystemExit(main())
