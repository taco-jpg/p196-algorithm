"""Owned fixed51 historical-metadata and whole-dispatcher syntax cases; no native entry."""
import argparse
import ast
import copy
import importlib.util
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
FIXTURE_PIN = {"bytes":730679,"sha256":"c820f68a2ee6c76627dddaeb8bbfac050ec80222b407d63742bdee1e901ee190","git_blob":"3cf586164aa69457529ad17bf4a55a1b698b0c27"}
OLD66_PIN = {"bytes":20404,"sha256":"4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c","git_blob":"9b29f60ba17990470adf30ffd5e0cd48407bc9ee"}
DISPATCHER_BEFORE = {"bytes":247005,"sha256":"a1d3b32133bb86e9dc0c581b1f3463480d4d6c1a847848981359e51f52d050de","git_blob":"6da2a676bb998e93f200560e82926c18db753898"}
DISPATCHER_AFTER = {"bytes":247013,"sha256":"fc71946a09e05cea43683ab09796459c3e14ccf950f191123f224ad8e38e0bbf","git_blob":"2d65a9ff4c05ac44d7f832d302ba65ff9cbf7d77"}
R627_PIN = {"bytes":25572,"sha256":"4559a16c4cb7505b35ef086533f5a82a6bdf195e9b460dd4e0b6dd1c59170716","git_blob":"32c346ffca100160642b7094c1b62d892694cf8e"}


class Fixed51ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.fixed51_bindings()
        if FIXTURES:
            raw = Path(FIXTURES).read_bytes()
            if A.B.identity(raw) != FIXTURE_PIN:
                raise ValueError("Whole fixed51 fixture identity")
            pack = json.loads(raw)
            if pack["schema"] != "p196.fixed51-manifest-fixtures.v1":
                raise ValueError("Fixed51 fixture schema")
            cls.raw = {}
            for row in pack["records"]:
                body = row["complete_utf8"].encode("utf-8")
                pin = A.B.identity(body)
                if pin != row["identity"] or pin["git_blob"] in cls.raw:
                    raise ValueError("Whole fixed51 fixture identity/uniqueness")
                cls.raw[pin["git_blob"]] = body
        else:
            cls.raw = {blob: A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
                       for blob, row in cls.table.items()}
        if set(cls.raw) != set(cls.table):
            raise ValueError("Exact four original fixed51 fixtures")
        for blob, body in cls.raw.items():
            if A.B.identity(body) != cls.table[blob]["identity"]:
                raise ValueError("Actual complete fixed51 body differs")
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
            A.verify_fixed51_metadata(value, self.table[self.blob(prefix)])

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
        self.assertIs(result["proof_promotion"], False)
        self.assertIs(result["native_acceptance"], False)
        self.assertIs(type(result["native_invocations"]), int)
        self.assertEqual(result["native_invocations"], 0)
        self.assertEqual(result["current_official_replay_credit"], 0)
        self.assertTrue(result["errors"])

    def test01_four_additional_bodies_five_roles_old22_unchanged(self):
        self.assertEqual(len(self.table), 4)
        roles = [role for row in self.table.values() for role in row["original_roles"]]
        self.assertEqual(len(roles), 5)
        self.assertEqual(len(set(roles)), 5)
        old = A.bindings()
        self.assertEqual(len(old), 22)
        self.assertEqual(sum(len(row["original_roles"]) for row in old.values()), 31)
        self.assertFalse(set(roles) & {role for row in old.values() for role in row["original_roles"]})
        self.assertEqual(A.B.identity((TOOLS / A.DATA_FILE).read_bytes()), A.DATA_PIN)

    def test02_all_four_complete_typed_metadata_bodies(self):
        for blob, row in self.table.items():
            with self.subTest(blob=blob):
                report = A.verify_fixed51_metadata(self.values[blob], row)
                for key in ("native_acceptance", "proof_promotion", "canonical_module_verified",
                            "source_or_object_execution", "external_payloads_rehashed",
                            "runtime_authority_granted", "separate_official_object_checker_executed_here"):
                    self.assertIs(report[key], False)
                self.assertEqual(report["native_invocations"], 0)
                self.assertEqual(report["current_official_replay_credit"], 0)

    def test03_all_five_original_roles_use_public_dispatch(self):
        count = 0
        for blob, row in self.table.items():
            for role in row["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, receipts = self.inspected(blob, role=role)
                    self.assertEqual(result["status"], "inspected")
                    self.assertEqual(result["original_manifest_identity"], row["identity"])
                    self.assertEqual(len(receipts), 1)
                    self.assertEqual(receipts[0]["declared_path"], role)
                    count += 1
        self.assertEqual(count, 5)

    def test04_all_prior_roles_delegate_without_new_body_read(self):
        count = 0
        for row in list(A.bindings().values()) + list(A.B.bindings().values()):
            for role in row["original_roles"]:
                self.assertIsNone(A.inspect_fixed51("not-read.json", {"schema": row["schema"]}, [],
                                                   root="/missing", validator_role=role))
                count += 1
        self.assertEqual(count, 58)

    def test05_unknown_schema_and_role_remain_unselected(self):
        self.assertIsNone(A.inspect("unrelated.json", {"schema": "UNRELATED"}, [], root="/missing"))

    def test06_known_schema_requires_exact_original_role(self):
        result, rows = self.inspected("f5cc", role="research/unbound/MANIFEST.json")
        self.refused(result)
        self.assertEqual(rows, [])

    def test07_other_selected_body_cannot_replace_role(self):
        self.refused(self.inspected("f5cc", raw=self.raw[self.blob("5648")],
                                    value=self.value("5648"))[0])

    def test08_appended_original_byte_refused(self):
        blob = self.blob("f5cc")
        self.refused(self.inspected(blob, raw=self.raw[blob] + b" ")[0])

    def test09_missing_body_refused(self):
        self.refused(self.inspected("f5cc", missing=True)[0])

    def test10_file_symlink_refused(self):
        blob = self.blob("f5cc")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "source").write_bytes(self.raw[blob])
            (root / "manifest.json").symlink_to(root / "source")
            result = A.inspect("manifest.json", self.values[blob], [], root=root,
                               validator_role=self.table[blob]["original_roles"][0])
            self.refused(result)


    def test11_parent_symlink_refused(self):
        blob = self.blob("f5cc")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "real").mkdir()
            (root / "real/manifest.json").write_bytes(self.raw[blob])
            (root / "alias").symlink_to(root / "real", target_is_directory=True)
            result = A.inspect("alias/manifest.json", self.values[blob], [], root=root,
                               validator_role=self.table[blob]["original_roles"][0])
            self.refused(result)

    def test12_unsafe_local_path_refused(self):
        blob = self.blob("f5cc")
        for path in ("../manifest.json", "/manifest.json", "bad\\manifest.json"):
            with self.subTest(path=path):
                result = A.inspect(path, self.values[blob], [], root="/missing",
                                   validator_role=self.table[blob]["original_roles"][0])
                self.refused(result)

    def test13_parsed_types_refused_and_key_order_accepted(self):
        for value in (True, 83.0, float("nan")):
            changed = self.value("5648")
            changed["copied_dependency_count"] = value
            self.refused(self.inspected("5648", value=changed)[0])
        for blob, original in self.values.items():
            reordered = dict(reversed(list(copy.deepcopy(original).items())))
            if "limits" in reordered:
                reordered["limits"] = dict(reversed(list(reordered["limits"].items())))
            result, receipts = self.inspected(blob, value=reordered)
            self.assertEqual(result["status"], "inspected")
            self.assertEqual(len(receipts), 1)

    def test14_wrong_parsed_schema_cannot_select_whole_body(self):
        changed = self.value("f5cc")
        changed["schema"] = A.FIXED51_SCHEMAS[1]
        self.refused(self.inspected("f5cc", value=changed)[0])

    def test15_all_other_original_metadata_remains_literal(self):
        self.shaped("5648", lambda v: v["root361_copy"].update(peer_status="UNSELECTED"))
        self.shaped("f5cc", lambda v: v.update(extra_current_acceptance=True))

    def test16_guard17_original_failed_position_is_not_a_fresh_object(self):
        value = self.value("f5cc")
        self.assertEqual([row["fresh"]["index"] for row in value["verified_new_guard_objects"]], [0, 1, 3])
        self.assertNotIn("P196.OriginalArithmeticGuard.EvenHeadOneContinuation",
                         [row["module"] for row in value["verified_new_guard_objects"]])
        report = A.verify_fixed51_metadata(value, self.table[self.blob("f5cc")])
        self.assertEqual(report["historical_qualification"]["restored_objects"], 59)
        self.assertEqual(report["historical_qualification"]["recorded_new_objects"], 3)
        self.assertIs(report["current_compilation_claimed"], False)

    def test17_cache_count_types_are_strict(self):
        for replacement in (True, 59.0, -1, 60):
            with self.subTest(replacement=replacement):
                self.shaped("f5cc", lambda v, x=replacement: v.update(copied_dependency_count=x))
        self.shaped("5648", lambda v: v.update(prior_ready_object_count=62))

    def test18_all_prior_invocations_remain_integer_zero(self):
        for field in ("dependency_compiler_invocations", "historical_registry_or_ledger_writes",
                      "prior_passed_type_audit_reexecutions", "quarantined_original_proof_recompilations"):
            for replacement in (False, 1):
                with self.subTest(field=field, replacement=replacement):
                    self.shaped("f5cc", lambda v, k=field, x=replacement: v.update({k: x}))

    def test19_same_object_source_and_type_runs_cannot_merge(self):
        def mutate(value):
            row = next(row for row in value["restored_rows"] if row["module"] == A.SAME_OBJECT)
            row["original_type_run"] = copy.deepcopy(row["original_source_run"])
        self.shaped("f5cc", mutate)

    def test20_original_rejected_qualification_cannot_disappear(self):
        def mutate(value):
            row = next(row for row in value["restored_rows"] if row["module"] == A.SAME_OBJECT)
            del row["historical_rejected_qualification"]
        self.shaped("f5cc", mutate)

    def test21_guard18_failed_slots_cannot_gain_fresh_rows(self):
        self.assertEqual([row["fresh"]["index"] for row in self.value("5648")["verified_new_guard_objects"]],
                         [1, 2, 4])
        self.shaped("5648", lambda v: v["verified_new_guard_objects"][0]["fresh"].update(index=0))
        self.shaped("f5cc", lambda v: v["verified_new_guard_objects"][0]["fresh"].update(index=True))

    def test22_original_fresh_member_source_and_object_joins(self):
        for key in ("source", "object"):
            with self.subTest(key=key):
                self.shaped("f5cc", lambda v, k=key:
                            v["restored_rows"][0]["member_pins"][k].update(git_blob="0" * 40))

    def test23_native_external_census_is_exact_and_lossless(self):
        value = self.value("5648")
        self.assertEqual(len(value["native_restored_rows"]), 62)
        self.assertEqual(len(value["root361_restored_rows"]), 21)
        self.assertEqual(value["restored_rows"], value["native_restored_rows"] + value["root361_restored_rows"])
        self.shaped("5648", lambda v: v["root361_restored_rows"].pop())
        self.shaped("5648", lambda v: v["restored_rows"].reverse())

    def test24_external_copy_cannot_gain_full_type_credit(self):
        self.shaped("5648", lambda v: v.update(root361_new_full_public_type_audits=1))
        self.shaped("5648", lambda v:
                    v["root361_restored_rows"][0]["origin"].update(full_public_type_audits_granted=1))
        self.shaped("5648", lambda v: v["root361_copy"].update(new_full_public_type_credit=False))

    def test25_external_no_compile_no_replay_flags_remain_true(self):
        for field in ("no_compile", "no_replay"):
            with self.subTest(field=field):
                self.shaped("5648", lambda v, k=field:
                            v["root361_restored_rows"][0]["origin"].update({k: False}))

    def test26_original_external_checker_claims_are_preserved_not_recredited(self):
        value = self.value("5648")
        claims = [row for row in value["root361_restored_rows"] if "official_checker_claim" in row["origin"]]
        self.assertEqual(len(claims), 18)
        self.assertEqual(sum(type(row["origin"]["official_checker_claim"]) is str for row in claims), 8)
        self.assertEqual(sum(type(row["origin"]["official_checker_claim"]) is dict for row in claims), 10)
        api_rows = [row for row in claims if row["origin"]["verification_scope"] == "EXISTING_CANONICAL_SOURCE_VALIDATION"]
        self.assertEqual(len(api_rows), 3)
        self.assertEqual(sum(len(row["origin"]["imported_api_type_checks"]) for row in api_rows), 17)
        report = A.verify_fixed51_metadata(value, self.table[self.blob("5648")])
        self.assertEqual(report["historical_qualification"]["external_original_checker_claims"], 18)
        self.assertIs(report["recorded_external_checker_claims_verified_here"], False)
        self.assertIs(report["separate_official_object_checker_executed_here"], False)
        self.assertEqual(report["current_official_replay_credit"], 0)

    def test27_original_external_claim_counters_and_receipt_are_exact(self):
        def mutate(value, field, replacement):
            row = next(row for row in value["root361_restored_rows"] if "official_checker_claim" in row["origin"])
            row["origin"]["official_checker_claim"][field] = replacement
        self.shaped("5648", lambda v: mutate(v, "checker_invocations", True))
        self.shaped("5648", lambda v: mutate(v, "checker_commit", "0" * 40))
        def wrong_receipt(value):
            row = next(row for row in value["root361_restored_rows"] if "official_checker_claim" in row["origin"])
            row["origin"]["official_checker_claim"]["receipt"]["git_blob"] = "0" * 40
        self.shaped("5648", wrong_receipt)
        def wrong_scalar(value, replacement):
            row = next(row for row in value["root361_restored_rows"]
                       if type(row["origin"].get("official_checker_claim")) is str)
            row["origin"]["official_checker_claim"] = replacement
        self.shaped("5648", lambda v: wrong_scalar(v, "PASS"))
        self.shaped("5648", lambda v: wrong_scalar(v, {"checker_invocations": 1}))
        def wrong_api(value):
            row = next(row for row in value["root361_restored_rows"]
                       if row["module"] == "P196.SaturatedProfile.TemplateStep")
            row["origin"]["imported_api_type_checks"].pop()
        self.shaped("5648", wrong_api)



    def test28_guard19_disabled_sources_cannot_be_relabelled_pass(self):
        self.shaped("4cb5", lambda v: v.update(status="PASS"))
        self.shaped("0f81", lambda v: v["build_order"][0].update(status="PASS"))
        self.shaped("4cb5", lambda v: v["build_order"][3].update(status="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"))

    def test29_guard19_limits_preserve_json_types_and_scope(self):
        for field, value in (("jobs", True), ("timeout_seconds", 1200.0),
                             ("address_space_bytes", 8589934592)):
            with self.subTest(field=field):
                self.shaped("0f81", lambda v, k=field, x=value: v["limits"].update({k: x}))
        self.shaped("0f81", lambda v: v.update(separate_official_object_checker=True))
        self.shaped("0f81", lambda v: v.update(automatic_retry_allowed=True))

    def test30_guard19_type_counts_and_audit_order_remain_exact(self):
        self.shaped("0f81", lambda v: v["counts"].update(new_public_types=75))
        self.shaped("0f81", lambda v: v["counts"].update(old_source_or_type_replays=False))
        self.shaped("0f81", lambda v: v["build_order"][0]["public_type_audit"]["audits"].reverse())

    def test31_guard19_whole_planned_source_identity_is_bound(self):
        self.shaped("0f81", lambda v: v["build_order"][0]["source"].update(git_blob="0" * 40))
        self.shaped("0f81", lambda v: v["build_order"][0].update(relative_source="P196/Other.lean"))
        self.shaped("0f81", lambda v: v["build_order"].reverse())

    def test32_guard19_source_review_and_driver_correspondence(self):
        self.shaped("0f81", lambda v: v["source_reviews"]["subjects"][0]["source"].update(git_blob="0" * 40))
        self.shaped("0f81", lambda v: v["source_reviews"]["subjects"].pop())

    def test33_guard19_original_failures_and_uncompiled_successors_are_distinct(self):
        value = self.value("0f81")
        self.assertEqual([row["historical_original_guard18_index"] for row in value["build_order"][3:]], [0, 3])
        self.assertTrue(all(row["status"] == "FRESH_MEASURED_SOURCE_REPAIR_UNCOMPILED"
                            for row in value["build_order"][3:]))
        def remove(value):
            del value["build_order"][3]["original_failed_evidence"]
        self.shaped("0f81", remove)
        self.shaped("0f81", lambda v:
                    v["build_order"][3]["original_failed_evidence"].update(git_blob="0" * 40))

    def test34_guard19_manifest_and_selection_have_one_whole_common_projection(self):
        control, selection = self.value("0f81"), self.value("4cb5")
        common = lambda v: {key: child for key, child in v.items() if key not in {"schema", "selection", "status"}}
        self.assertEqual(A.fixed51_json(common(control)), A.fixed51_json(common(selection)))
        self.assertEqual(A.B.identity(self.raw[self.blob("4cb5")]), control["selection"])
        self.shaped("0f81", lambda v: v["selection"].update(git_blob="0" * 40))
        self.shaped("4cb5", lambda v: v.update(task="different-original-selection"))

    def test35_guard19_local_subset_is_not_global_registry_replacement(self):
        value = self.value("0f81")
        self.assertEqual(value["counts"]["restored_qualified_objects"], 58)
        self.assertEqual(value["global_qualification_policy"]["prior_native_pool"], 65)
        self.assertEqual(value["global_qualification_policy"]["prior_external_pool"], 21)
        self.shaped("0f81", lambda v: v["counts"].update(restored_qualified_objects=86))
        self.shaped("0f81", lambda v: v["global_qualification_policy"].update(registry_replacement=True))
        self.shaped("0f81", lambda v:
                    v["global_qualification_policy"].update(external_new_full_public_type_credit=1))

    def test36_guard19_runtime_metadata_has_no_current_execution_credit(self):
        self.shaped("0f81", lambda v: v["runtime"].update(version="Lean (different version)"))
        self.shaped("0f81", lambda v: v["runtime"]["executable"].update(sha256="0" * 64))
        result = A.verify_fixed51_metadata(self.value("0f81"), self.table[self.blob("0f81")])
        self.assertEqual(result["historical_qualification"]["planned_sources"], 5)
        self.assertEqual(result["historical_qualification"]["current_source_entries"], 0)
        self.assertIs(result["runtime_authority_granted"], False)

    def test37_complete_nested_identities_cannot_be_partial_or_coerced(self):
        for field, value in (("bytes", True), ("bytes", 1.0), ("sha256", None), ("git_blob", 123)):
            with self.subTest(field=field):
                self.shaped("f5cc", lambda v, k=field, x=value:
                            v["guard14_pass_object_restoration"].update({k: x}))

    def test38_all_sixty_six_predecessor_methods_and_limits_are_literal(self):
        raw = (TOOLS / "tests/test_audit_fixed_interval_manifests.py").read_bytes()
        self.assertEqual(A.B.identity(raw), OLD66_PIN)
        tree = ast.parse(raw.decode("utf-8"))
        names = [node.name for node in ast.walk(tree)
                 if isinstance(node, ast.FunctionDef) and node.name.startswith("test")]
        self.assertEqual(len(names), 66)
        self.assertEqual(A.MAX_TABLE, 540582)
        self.assertEqual(A.MAX_BODY, 1270677)
        self.assertEqual(A.DATA_PIN["git_blob"], "0d97cc9270215aa8efcfd83b138e88d9f25c1ae6")

    def test39_complete_dispatcher_parse_and_exact_failure_inverse(self):
        raw = (TOOLS / "audit_checkpoints.py").read_bytes()
        self.assertEqual(A.B.identity(raw), DISPATCHER_AFTER)
        marker = b"\n        from audit_fixed_original_manifests import inspect as inspect_fixed_original_manifests\n"
        self.assertEqual(raw.count(marker), 1)
        original = raw.replace(marker, b"\nfrom audit_fixed_original_manifests import inspect as inspect_fixed_original_manifests\n", 1)
        self.assertEqual(A.B.identity(original), DISPATCHER_BEFORE)
        with self.assertRaises(IndentationError) as failure:
            ast.parse(original.decode("utf-8"), filename="original/audit_checkpoints.py")
        self.assertEqual(failure.exception.lineno, 3019)
        self.assertIn("unexpected indent", failure.exception.msg)
        parsed = ast.parse(raw.decode("utf-8"), filename="tools/audit_checkpoints.py")
        self.assertTrue(any(isinstance(node, ast.FunctionDef) and node.name == "run" for node in parsed.body))
        self.assertFalse(any(isinstance(node, ast.ImportFrom) and node.module == "audit_fixed_original_manifests"
                             for node in parsed.body))
        compile(parsed, "tools/audit_checkpoints.py", "exec")

    def test40_complete_dispatcher_import_with_literal_r627_dependency(self):
        path = TOOLS / "audit_checkpoints.py"
        self.assertEqual(A.B.identity(path.read_bytes()), DISPATCHER_AFTER)
        dependency = TOOLS / "audit_r627_checkpoint.py"
        self.assertEqual(A.B.identity(dependency.read_bytes()), R627_PIN)
        with mock.patch.object(sys, "dont_write_bytecode", True), \
                mock.patch("subprocess.run", side_effect=AssertionError("Import cannot execute a process")):
            dep_spec = importlib.util.spec_from_file_location("_fixed51_literal_r627", dependency)
            dep = importlib.util.module_from_spec(dep_spec)
            dep_spec.loader.exec_module(dep)
            with mock.patch.dict(sys.modules, {"audit_r627_checkpoint": dep}):
                spec = importlib.util.spec_from_file_location("_fixed51_whole_checkpoint_dispatcher", path)
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                self.assertTrue(callable(module.run))
                self.assertTrue(callable(module.main))
                self.assertIs(module.inspect_r627_checkpoint, dep.inspect)
                self.assertEqual(module.ROOT, ROOT)


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed51ManifestTests)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed51ManifestTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"schema": "p196.fixed51-manifest-tests.v1",
              "status": "PASS" if result.wasSuccessful() else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "native_execution": False, "external_payload_acquisition": False,
              "old66_methods_changed": False}
    if args.evidence:
        Path(args.evidence).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("FIXED51_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if result.wasSuccessful() and result.testsRun == 40 and len(names) == 40 and not result.skipped else 1


if __name__ == "__main__":
    raise SystemExit(main())
