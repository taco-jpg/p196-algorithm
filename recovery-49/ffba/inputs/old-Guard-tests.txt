"""Finite fixed99 historical JSON cases. No source/object execution or original acquisition."""
import argparse
import ast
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
FIXTURE_INDEX_PIN = {"bytes":4927,"sha256":"29e24f0e58410503f49d7d5f45a3d770c4dd6dabc880a22c699b620dbbc4a3c5","git_blob":"fa78e82f02b835d07b6a1d44bc27a319ba2d59f8"}
OLD_HELPER_PIN = {"bytes":64279,"sha256":"f8d502f30dd90ca40b2eef29e257222694be831c3c5bbab0e6928a2d3ec5bd03","git_blob":"eafe86ff53e330ccbeea8c96e093867586c597e1"}
OLD66_PIN = {"bytes":20404,"sha256":"4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c","git_blob":"9b29f60ba17990470adf30ffd5e0cd48407bc9ee"}
OLD40_PIN = {"bytes":26212,"sha256":"2d90bfb0dd816b5667a2847f3507b3ddf7b52849a87c9c0b00286638264c3b14","git_blob":"1d07c83520bd3c67f4d068bc06ec19fec222d05e"}
DISPATCHER_PIN = {"bytes":247013,"sha256":"fc71946a09e05cea43683ab09796459c3e14ccf950f191123f224ad8e38e0bbf","git_blob":"2d65a9ff4c05ac44d7f832d302ba65ff9cbf7d77"}
OLD_TABLE_PINS = {"fixed_original_manifest_bindings.json":{"bytes":332528,"sha256":"b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6","git_blob":"668fd69c1bce5c475fdb5017c77014af8919a9ad"},"fixed_interval_manifest_bindings.json":{"bytes":540582,"sha256":"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273","git_blob":"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6"},"fixed51_manifest_bindings.json":{"bytes":192487,"sha256":"945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907","git_blob":"60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8"}}


class Fixed99ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.fixed99_bindings()
        cls.raw = {}
        if FIXTURES:
            index_path = Path(FIXTURES)
            index_raw = A.B.read_regular(index_path.parent, index_path.name, FIXTURE_INDEX_PIN["bytes"])
            if A.B.identity(index_raw) != FIXTURE_INDEX_PIN:
                raise ValueError("Exact fixed99 fixture index")
            index = json.loads(index_raw)
            if index["schema"] != "p196.fixed99-complete-original-fixtures.v1":
                raise ValueError("Exact fixture schema")
            for entry in index["entries"]:
                pin = A.B.content_pin(entry["identity"])
                body = A.B.read_regular(index_path.parent, entry["file"], A.MAX_BODY)
                if A.B.identity(body) != pin or pin["git_blob"] in cls.raw:
                    raise ValueError("Whole original fixture identity or duplicate")
                cls.raw[pin["git_blob"]] = body
        else:
            for blob, row in cls.table.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], A.MAX_BODY)
        if set(cls.raw) != set(cls.table) or any(A.B.identity(raw) != cls.table[blob]["identity"]
                                              for blob, raw in cls.raw.items()):
            raise ValueError("Complete exact original body domain")
        cls.values = {blob: json.loads(raw) for blob, raw in cls.raw.items()}

    def blob(self, prefix):
        found = [blob for blob in self.table if blob.startswith(prefix)]
        self.assertEqual(len(found), 1)
        return found[0]

    def value(self, prefix):
        return copy.deepcopy(self.values[self.blob(prefix)])

    def binding(self, prefix):
        return copy.deepcopy(self.table[self.blob(prefix)])

    def shaped(self, prefix, mutate):
        value = self.value(prefix)
        mutate(value)
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            A.verify_fixed99_metadata(value, self.table[self.blob(prefix)], self.table)

    def control_refused(self, prefix, mutate):
        value, binding = self.value(prefix), self.binding(prefix)
        mutate(value)
        common = {key: child for key, child in value.items() if key not in {"schema", "selection", "status"}}
        binding["constraints"]["common_identity"] = A.B.identity(A.fixed51_json(common))
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            A.verify_fixed99_control(value, binding)

    def cache_refused(self, prefix, mutate, *, renew_rows=False, renew_scalars=False):
        value, binding = self.value(prefix), self.binding(prefix)
        mutate(value)
        if renew_rows:
            binding["constraints"]["restored_row_pins"] = [
                A.B.identity(A.fixed51_json(row)) for row in value["restored_rows"]]
        if renew_scalars:
            binding["constraints"]["scalar_fields"] = {
                key: child for key, child in value.items() if type(child) in (int, float, bool)}
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            A.verify_fixed99_cache(value, binding)

    def inspected(self, prefix, *, role=None, raw=None, value=None, path="payload/current.json", missing=False):
        blob = self.blob(prefix)
        role = role or self.table[blob]["original_roles"][0]
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            if not missing:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(self.raw[blob] if raw is None else raw)
            rows = []
            result = A.inspect(path, self.values[blob] if value is None else value, rows,
                               root=root, validator_role=role)
        return result, rows

    def refused(self, result, rows):
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(result["errors"])
        self.assertIs(result["proof_promotion"], False)
        self.assertIs(result["native_acceptance"], False)
        self.assertIs(type(result["native_invocations"]), int)
        self.assertEqual(result["native_invocations"], 0)
        self.assertEqual(result["current_official_replay_credit"], 0)
        self.assertEqual(rows, [])

    def test01_exact_body_role_domain_and_literal_prior_tables(self):
        self.assertEqual(len(self.table), 16)
        roles = {role: blob for blob, row in self.table.items() for role in row["original_roles"]}
        self.assertEqual(len(roles), 27)
        self.assertEqual(roles, A.FIXED99_ORIGINAL_ROLES)
        self.assertEqual(set(self.table), set(A.FIXED99_BODY_PINS))
        for filename, pin in OLD_TABLE_PINS.items():
            self.assertEqual(A.B.identity((TOOLS / filename).read_bytes()), pin)
        self.assertEqual(A.MAX_TABLE, 540582)
        self.assertEqual(A.MAX_BODY, 1270677)

    def test02_all_sixteen_whole_metadata_bodies_keep_no_current_credit(self):
        for blob, binding in self.table.items():
            with self.subTest(blob=blob):
                result = A.verify_fixed99_metadata(self.values[blob], binding, self.table)
                for key in ("native_acceptance", "proof_promotion", "canonical_module_verified",
                            "source_or_object_execution", "external_payloads_rehashed",
                            "runtime_authority_granted", "separate_official_object_checker_executed_here",
                            "recorded_external_checker_claims_verified_here"):
                    self.assertIs(result[key], False)
                self.assertEqual(result["native_invocations"], 0)
                self.assertEqual(result["current_official_replay_credit"], 0)

    def test03_every_original_role_reaches_exact_public_inspector(self):
        observed = []
        for blob, binding in self.table.items():
            for role in binding["original_roles"]:
                with self.subTest(role=role):
                    result, rows = self.inspected(blob, role=role)
                    self.assertEqual(result["status"], "inspected")
                    self.assertEqual(result["original_manifest_identity"], binding["identity"])
                    self.assertEqual(result["original_validator_path"], role)
                    self.assertEqual(len(rows), 1)
                    self.assertEqual(rows[0]["declared_path"], role)
                    self.assertEqual(rows[0]["actual_sha256"], binding["identity"]["sha256"])
                    if role.startswith("research/checkpoints/494839-cp586/disabled/"):
                        qualification = result["historical_qualification"]
                        self.assertEqual(qualification["kind"], "DISABLED_SOURCE_PREPARATION_ONLY")
                        self.assertEqual(qualification["planned_sources"], 5)
                        self.assertIs(qualification["current_source_or_object_execution"], False)
                        self.assertEqual(result["current_official_replay_credit"], 0)
                        self.assertIs(result["runtime_authority_granted"], False)
                        self.assertTrue(all(row["status"].endswith("UNCOMPILED")
                                            for row in self.values[blob]["build_order"]))
                    observed.append(role)
        self.assertEqual(set(observed), set(A.FIXED99_ORIGINAL_ROLES))

    def test04_all_sixty_three_prior_roles_delegate_without_new_sidecar_read(self):
        prior = list(A.B.bindings().values()) + list(A.bindings().values()) + list(A.fixed51_bindings().values())
        roles = [role for row in prior for role in row["original_roles"]]
        self.assertEqual(len(roles), 63)
        with mock.patch.object(A, "fixed99_bindings", side_effect=AssertionError("Old role must not read new table")):
            for row in prior:
                for role in row["original_roles"]:
                    self.assertIsNone(A.inspect_fixed99("missing.json", {"schema": row["schema"]}, [],
                                                        root="/missing", validator_role=role))

    def test05_unknown_schema_and_role_remain_unselected(self):
        with mock.patch.object(A, "fixed99_bindings", side_effect=AssertionError("No selection")):
            self.assertIsNone(A.inspect_fixed99("unrelated.json", {"schema": "UNRELATED"}, [], root="/missing"))
            self.assertIsNone(A.inspect_fixed99("unrelated.json", [], [], root="/missing"))

    def test06_known_schema_does_not_admit_an_unbound_original_role(self):
        for prefix in ("6575", "befc", "35eb"):
            self.refused(*self.inspected(prefix, role="research/unbound/MANIFEST.json"))

    def test07_body_from_another_guard_or_role_cannot_substitute(self):
        for left, right in (("6575", "5fb5"), ("6575", "d99a"), ("35eb", "d2d2"), ("0f81", "4cb5")):
            self.refused(*self.inspected(left, raw=self.raw[self.blob(right)], value=self.values[self.blob(right)]))

    def test08_appended_truncated_or_reformatted_original_bytes_refused(self):
        raw = self.raw[self.blob("6575")]
        for changed in (raw + b"\n", raw[:-1], A.fixed51_json(json.loads(raw))):
            self.refused(*self.inspected("6575", raw=changed))

    def test09_missing_file_is_not_fulfilled_by_embedded_metadata(self):
        self.refused(*self.inspected("6575", missing=True))

    def test10_file_and_parent_symlinks_refused(self):
        blob = self.blob("6575")
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "actual").mkdir()
            (root / "actual/body.json").write_bytes(self.raw[blob])
            (root / "file.json").symlink_to(root / "actual/body.json")
            (root / "alias").symlink_to(root / "actual", target_is_directory=True)
            for path in ("file.json", "alias/body.json"):
                rows = []
                result = A.inspect(path, self.values[blob], rows, root=root,
                                   validator_role=self.table[blob]["original_roles"][0])
                self.refused(result, rows)

    def test11_unsafe_local_and_original_role_paths_refused(self):
        blob = self.blob("6575")
        for path in ("../body.json", "/body.json", "a/../body.json"):
            rows = []
            result = A.inspect(path, self.values[blob], rows, root="/missing",
                               validator_role=self.table[blob]["original_roles"][0])
            self.refused(result, rows)
        self.refused(*self.inspected("6575", role="../MANIFEST.json"))

    def test12_parsed_bool_float_and_nonfinite_refused_key_order_accepted(self):
        for bad in (True, 1200.0, float("nan")):
            value = self.value("6575")
            key = "jobs" if bad is True else "timeout_seconds"
            value["limits"][key] = bad
            self.refused(*self.inspected("6575", value=value))
        value = self.value("6575")
        value["limits"] = dict(reversed(list(value["limits"].items())))
        value = dict(reversed(list(value.items())))
        result, rows = self.inspected("6575", value=value)
        self.assertEqual(result["status"], "inspected")
        self.assertEqual(len(rows), 1)

    def test13_all_original_fields_and_unknown_keys_remain_exact(self):
        self.shaped("6575", lambda v: v.update(unreviewed_admission=True))
        self.shaped("cf16", lambda v: v["owner_freeze"].update(latest_root_report="replaced"))
        self.shaped("befc", lambda v: v["restored_rows"][0].update(kind="PROMOTED"))
        self.shaped("35eb", lambda v: v.update(scope="CURRENT_NATIVE_ACCEPTANCE"))

    def test14_sidecar_complete_bytes_and_missing_authority_fail_closed(self):
        with mock.patch.object(A, "_FIXED99_BINDINGS", None), mock.patch.object(A, "FIXED99_DATA_PIN", None):
            with self.assertRaises(ValueError):
                A.fixed99_bindings()
        original_read = A.B.read_regular
        def corrupt(root, name, maximum):
            raw = original_read(root, name, maximum)
            return raw + b"\n" if name == A.FIXED99_DATA_FILE else raw
        with mock.patch.object(A, "_FIXED99_BINDINGS", None), mock.patch.object(A.B, "read_regular", side_effect=corrupt):
            with self.assertRaises(ValueError):
                A.fixed99_bindings()

    def test15_even_rebound_bad_role_or_path_tables_fail_structure_guards(self):
        variants = []
        for mode in ("old-role", "wrong-body", "unsafe-path", "duplicate-path"):
            table = copy.deepcopy(self.table)
            one, two = list(table)[:2]
            if mode == "old-role":
                table[one]["original_roles"] = [next(iter(A.fixed51_bindings().values()))["original_roles"][0]]
            elif mode == "wrong-body":
                table[one]["original_roles"] = table[two]["original_roles"]
            elif mode == "unsafe-path":
                table[one]["canonical_path"] = "../body.json"
            else:
                table[one]["canonical_path"] = table[two]["canonical_path"]
            variants.append((mode, A.fixed51_json(table)))
        original_read = A.B.read_regular
        for mode, raw in variants:
            with self.subTest(mode=mode):
                def selected(root, name, maximum, raw=raw):
                    return raw if name == A.FIXED99_DATA_FILE else original_read(root, name, maximum)
                with mock.patch.object(A, "_FIXED99_BINDINGS", None), \
                        mock.patch.object(A, "FIXED99_DATA_PIN", A.B.identity(raw)), \
                        mock.patch.object(A.B, "read_regular", side_effect=selected):
                    with self.assertRaises((ValueError, TypeError, KeyError)):
                        A.fixed99_bindings()

    def test16_copied_guard19_roles_keep_the_old_disabled_control(self):
        for prefix in ("0f81", "4cb5"):
            blob = self.blob(prefix)
            self.assertEqual(self.table[blob]["identity"], A.fixed51_bindings()[blob]["identity"])
            with mock.patch.object(A, "verify_fixed51_guard19", wraps=A.verify_fixed51_guard19) as delegated:
                A.verify_fixed99_metadata(self.values[blob], self.table[blob], self.table)
                delegated.assert_called_once()
        self.shaped("4cb5", lambda v: v.update(status="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"))

    def test17_each_control_selection_common_projection_is_complete(self):
        for left, right in (("6575", "d99a"), ("5fb5", "a9b6"), ("6b4f", "21ea"), ("cf16", "50b8")):
            a, b = self.value(left), self.value(right)
            project = lambda v: {k: x for k, x in v.items() if k not in {"schema", "selection", "status"}}
            self.assertTrue(A.fixed51_equal(project(a), project(b)))
            self.assertEqual(A.B.identity(A.fixed51_json(project(a))), self.binding(left)["constraints"]["common_identity"])
        self.shaped("6575", lambda v: v["selection"].update(git_blob=self.blob("a9b6")))

    def test18_original_disabled_selections_cannot_be_relabelled_accepted(self):
        for prefix in ("d99a", "a9b6", "21ea", "50b8"):
            self.control_refused(prefix, lambda v: v.update(status="PASS"))

    def test19_planned_indices_are_ordered_strict_integers(self):
        for bad in (True, 0.0, -1, 99):
            self.control_refused("6575", lambda v, x=bad: v["build_order"][0].update(index=x))
        self.control_refused("6575", lambda v: v["build_order"].reverse())
        self.control_refused("cf16", lambda v: v["build_order"].pop())

    def test20_original_limits_checker_and_retry_remain_literal(self):
        for key, value in (("jobs", True), ("timeout_seconds", 1200.0),
                           ("address_space_bytes", 8589934592)):
            self.control_refused("6575", lambda v, k=key, x=value: v["limits"].update({k: x}))
        self.control_refused("6575", lambda v: v.update(separate_official_object_checker=True))
        self.control_refused("6575", lambda v: v.update(automatic_retry_allowed=True))

    def test21_complete_planned_source_type_and_provider_arithmetic(self):
        for key in ("source_bytes", "new_public_types", "driver_bytes", "total_source_ordered_axioms",
                    "native_qualified_objects", "external_original_objects", "restored_object_bytes"):
            self.control_refused("cf16", lambda v, k=key: v["counts"].update({k: v["counts"][k] + 1}))
        self.control_refused("6575", lambda v: v["build_order"][0]["public_type_audit"].update(public_type_count=True))

    def test22_imported_type_audits_and_literal_source_labels_remain_ordered(self):
        self.control_refused("6575", lambda v: v["build_order"][0]["public_type_audit"]["audits"].reverse())
        self.control_refused("6575", lambda v: v["build_order"][0]["literal_ordered_audits"].reverse())
        self.control_refused("cf16", lambda v: v["public_type_audits_by_module"].pop(v["build_order"][0]["module"]))

    def test23_original_source_review_and_driver_authority_join(self):
        self.control_refused("6575", lambda v: v["source_reviews"]["subjects"][0]["source"].update(sha256="0" * 64))
        self.control_refused("cf16", lambda v: v["source_reviews"]["subjects"][0].update(driver_authority={}))
        self.control_refused("5fb5", lambda v: v["runtime"].update(version="different runtime"))

    def test24_guard23_ownership_text_never_becomes_current_authority(self):
        self.control_refused("cf16", lambda v: v["owner_freeze"].update(root_rechecks_first_native_ownership_before_activation=False))
        self.control_refused("cf16", lambda v: v["owner_freeze"].update(source_status="all compiled"))
        self.control_refused("cf16", lambda v: v["build_order"][0].update(status="PASS"))
        result = A.verify_fixed99_metadata(self.value("cf16"), self.binding("cf16"), self.table)
        self.assertIs(result["runtime_authority_granted"], False)
        self.assertEqual(result["historical_qualification"]["planned_sources"], 7)

    def test25_original_local_provider_cone_does_not_drop_omitted_qualifications(self):
        self.control_refused("6b4f", lambda v: v["global_pool_accounting"].update(omitted_qualified_objects=0))
        self.control_refused("6b4f", lambda v: v["global_pool_accounting"]["unselected_current_native_objects"].pop())
        self.cache_refused("15c7", lambda v: v.update(omitted_qualified_objects=0))
        self.cache_refused("0d16", lambda v: v.update(historical_qualified_omissions_retained=0))

    def test26_only_original_successful_cache_positions_have_objects(self):
        expected = {"befc": [0, 3, 4], "15c7": [0, 1, 4, 5], "0d16": [2, 3], "50f8": [0, 1, 2, 3, 4]}
        for prefix, indices in expected.items():
            self.assertEqual([r["fresh"]["index"] for r in self.value(prefix)["verified_new_guard_objects"]], indices)
            self.cache_refused(prefix, lambda v: v["verified_new_guard_objects"][0]["fresh"].update(index=True))
        self.cache_refused("15c7", lambda v: v["verified_new_guard_objects"][0]["fresh"].update(index=2))
        self.cache_refused("0d16", lambda v: v["verified_new_guard_objects"][0]["fresh"].update(index=0))

    def test27_accepted_guard22_objects_cannot_recredit_rejected_source_versions(self):
        value = self.value("50f8")
        self.assertEqual(value["verified_new_guard_objects"][0]["fresh"]["source"]["git_blob"],
                         "78063b4e9720f7b66c2478bc00d833915a8d9cd0")
        self.assertEqual(value["verified_new_guard_objects"][1]["fresh"]["source"]["git_blob"],
                         "40bf1604264d2b2453235d20b1b3357c02d6b562")
        self.cache_refused("50f8", lambda v: v["verified_new_guard_objects"][0]["fresh"]["source"].update(
            git_blob="47fc40f4583221285b16323a96bb438d5bda28a6"))
        self.cache_refused("50f8", lambda v: v["verified_new_guard_objects"][1]["fresh"]["source"].update(
            git_blob="a7f4b79505d2f1e890231da441592c3abbc48319"))

    def test28_all_copy_execution_counters_remain_typed_zero(self):
        for bad in (True, 0.0, 1):
            self.cache_refused("15c7", lambda v, x=bad: v.update(dependency_compiler_invocations=x), renew_scalars=True)
        self.cache_refused("befc", lambda v: v.update(old_original_endpoint_requests=1), renew_scalars=True)
        self.cache_refused("0d16", lambda v: v.update(historical_registry_or_ledger_writes=1), renew_scalars=True)

    def test29_original_interleaved_provider_order_and_partition_are_preserved(self):
        value = self.value("befc")
        self.assertNotEqual(value["restored_rows"], value["native_restored_rows"] + value["root361_restored_rows"])
        A.verify_fixed99_cache(value, self.binding("befc"))
        self.cache_refused("befc", lambda v: v.update(restored_rows=v["native_restored_rows"] + v["root361_restored_rows"]))
        self.cache_refused("15c7", lambda v: v["native_restored_rows"].append(v["root361_restored_rows"][0]))

    def test30_exact_carrier_objects_and_payload_qualifications_remain_literal(self):
        self.shaped("15c7", lambda v: v["restored_rows"][0]["retained_carrier"]["object"].update(sha256="0" * 64))
        self.shaped("befc", lambda v: v["restored_rows"][0]["retained_carrier"].update(algorithm="different"))
        self.shaped("0d16", lambda v: v["restored_rows"][-1]["retained_carrier"]["payload"].update(bytes=0))

    def test31_digest_locators_preserve_typed_index_components(self):
        for bad in (True, 0.0, -1, None):
            self.shaped("15c7", lambda v, x=bad: v["restored_rows"][0]["original_snapshot_locator"].update(path=["restored_rows", x]))
        self.shaped("0d16", lambda v: v["restored_rows"][0]["original_qualification_digest"].update(sha256=None))

    def test32_all_cache_census_fields_retain_exact_integer_types(self):
        for prefix in ("befc", "15c7", "0d16", "50f8"):
            self.cache_refused(prefix, lambda v: v.update(copied_dependency_count=float(v["copied_dependency_count"])))
            self.cache_refused(prefix, lambda v: v.update(native_objects_copied=True))
        self.cache_refused("50f8", lambda v: v.update(required_prior_object_bytes=0))

    def test33_first_carrier_named_audit_scopes_do_not_gain_full_type_credit(self):
        value = self.value("50f8")
        self.assertEqual(len(value["first_carrier_import_rows"]), 3)
        self.assertEqual(value["restored_rows"], value["saved_git_restored_rows"] + value["first_carrier_import_rows"])
        for bad in (True, 0.0, 1):
            row = copy.deepcopy(value["first_carrier_import_rows"][0])
            row["new_full_public_type_credit"] = bad
            with self.assertRaises(ValueError):
                A.fixed99_copy_only_row(row)
        row = copy.deepcopy(value["first_carrier_import_rows"][0])
        row["verification_scope"] = "FULL_PUBLIC_TYPE_AUDIT"
        with self.assertRaises(ValueError):
            A.fixed99_copy_only_row(row)

    def test34_three_original_first_copy_acquisitions_cannot_become_current_requests(self):
        self.shaped("50f8", lambda v: v["copy_only_carrier_import_counts"].update(official_checker_invocations=1))
        self.shaped("50f8", lambda v: v["copy_only_carrier_import_counts"].update(new_external_archive_acquisitions=4))
        self.shaped("50f8", lambda v: v["first_carrier_import_rows"][0].update(existing_guard_1_through_21_endpoint_rereads=1))
        result = A.verify_fixed99_metadata(self.value("50f8"), self.binding("50f8"), self.table)
        self.assertEqual(result["current_official_replay_credit"], 0)
        self.assertIs(result["external_payloads_rehashed"], False)

    def test35_complete_nested_identity_types_and_values_are_required(self):
        for key, value in (("bytes", True), ("bytes", 1.0), ("sha256", None), ("git_blob", 123)):
            self.shaped("6575", lambda v, k=key, x=value: v["source_bundle"].update({k: x}))
        self.shaped("befc", lambda v: v["restored_rows"][0]["object"].update(git_blob="0" * 40))

    def test36_both_complete_inverse_envelopes_restore_guard22_exactly(self):
        for prefix in ("35eb", "d2d2"):
            value = self.value(prefix)
            A.verify_fixed99_inverse(value, self.binding(prefix), self.table)
            operation = value["operations"][0]
            before, after = operation["before"].encode("utf-8"), operation["after"].encode("utf-8")
            self.assertEqual(A.B.identity(before), value["before"])
            self.assertEqual(A.B.identity(after), value["after"])
            self.assertEqual(before, self.raw[value["before"]["git_blob"]])
            self.assertEqual(after, self.raw[value["after"]["git_blob"]])
            self.assertEqual(operation["start_utf16"], 0)

    def test37_inverse_offset_type_region_count_and_trailing_bytes_are_exact(self):
        for bad in (True, 0.0, -1, 1):
            self.shaped("35eb", lambda v, x=bad: v["operations"][0].update(start_utf16=x))
        self.shaped("35eb", lambda v: v["operations"].append(copy.deepcopy(v["operations"][0])))
        self.shaped("d2d2", lambda v: v["operations"][0].update(before=v["operations"][0]["before"].rstrip()))

    def test38_inverse_roles_whole_pins_and_before_images_cannot_be_crossed(self):
        self.shaped("35eb", lambda v: v.update(role="selection"))
        self.shaped("35eb", lambda v: v.update(before=v["after"]))
        self.shaped("d2d2", lambda v: v["operations"][0].pop("before"))
        self.shaped("35eb", lambda v: v["operations"][0].update(after=self.value("35eb")["operations"][0]["before"]))

    def test39_all_106_old_test_bodies_dispatcher_and_helper_inverse_are_literal(self):
        for filename, pin, count in (
                ("test_audit_fixed_interval_manifests.py", OLD66_PIN, 66),
                ("test_audit_fixed51_manifests.py", OLD40_PIN, 40)):
            raw = (TOOLS / "tests" / filename).read_bytes()
            self.assertEqual(A.B.identity(raw), pin)
            names = [node.name for node in ast.walk(ast.parse(raw.decode("utf-8")))
                     if isinstance(node, ast.FunctionDef) and node.name.startswith("test")]
            self.assertEqual(len(names), count)
        dispatcher = (TOOLS / "audit_checkpoints.py").read_bytes()
        self.assertEqual(A.B.identity(dispatcher), DISPATCHER_PIN)
        compile(ast.parse(dispatcher.decode("utf-8")), "tools/audit_checkpoints.py", "exec")
        raw = (TOOLS / "audit_fixed_interval_manifests.py").read_bytes()
        marker = b"\n\n# Additive fixed99 inspection."
        self.assertEqual(raw.count(marker), 1)
        prefix = raw.split(marker)[0]
        inserted = (b"    extra99 = inspect_fixed99(name, value, rows, root=root, validator_role=validator_role)\n"
                    b"    if extra99 is not None:\n        return extra99\n")
        self.assertEqual(prefix.count(inserted), 1)
        self.assertEqual(A.B.identity(prefix.replace(inserted, b"", 1)), OLD_HELPER_PIN)

    def test40_late_semantic_refusal_emits_no_partial_receipt_or_authority(self):
        blob = self.blob("6575")
        with mock.patch.object(A, "verify_fixed99_metadata", side_effect=ValueError("owned late refusal")):
            result, rows = self.inspected(blob)
        self.refused(result, rows)
        with mock.patch("subprocess.run", side_effect=AssertionError("Read-only inspector cannot execute a process")):
            result, rows = self.inspected(blob)
        self.assertEqual(result["status"], "inspected")
        self.assertEqual(len(rows), 1)
        self.assertIs(result["runtime_authority_granted"], False)


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed99ManifestTests)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed99ManifestTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"schema": "p196.fixed99-manifest-tests.v1",
              "status": "PASS" if result.wasSuccessful() else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "native_execution": False, "external_payload_acquisition": False,
              "old106_methods_changed": False}
    if args.evidence:
        Path(args.evidence).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("FIXED99_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if (result.wasSuccessful() and result.testsRun == 40 and len(names) == 40
                 and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses) else 1


if __name__ == "__main__":
    raise SystemExit(main())
