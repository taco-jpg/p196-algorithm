"""Forty exact FFBA/fixed-five metadata cases. No original endpoint or native execution."""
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
import audit_fixed99_ffba_manifests as A
import audit_fixed_interval_manifests as G

FIXTURES = None
FIXTURE_PIN = {"bytes":4989,"sha256":"2a3331c11ec8d9e9677f958709472268ca0abc2fc37562d2f0d216431a18db71","git_blob":"818f45304de671427f6217a5c36cb0a3e35c0b2b"}
GUARD_BEFORE = {"bytes":105184,"sha256":"47221da004e7effc9a8560817e64cc9fae9690691952b245305e5b2c5e660b27","git_blob":"2bad48cd6eea20496cd1b46c038594511f53f980"}
GUARD_AFTER = {"bytes":105699,"sha256":"3925e2029368353cd78a0ac9db6c51b24f422845dff2956f0f59da5acdb1d38d","git_blob":"818316053b573d9e77ace323d6ac32645639cdf0"}
CURRENT_GUARD_AFTER = {"bytes":106205,"sha256":"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3","git_blob":"c3e41c58c57ec13cbf34a8979dd3a44bde50443d"}
GUARD177_SUFFIX = "\n\n# Additive fixed177 historical admission; the complete predecessor remains literal.\n_fixed177_predecessor_inspect = inspect\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    from audit_fixed177_manifests import inspect as inspect_fixed177\n    observed = inspect_fixed177(name, value, rows, root=root, validator_role=validator_role)\n    if observed is not None:\n        return observed\n    return _fixed177_predecessor_inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
DISPATCHER_PIN = {"bytes":247013,"sha256":"fc71946a09e05cea43683ab09796459c3e14ccf950f191123f224ad8e38e0bbf","git_blob":"2d65a9ff4c05ac44d7f832d302ba65ff9cbf7d77"}
OLD_TESTS = [
    [
        "test_audit_fixed_interval_manifests.py",
        {
            "bytes": 20404,
            "sha256": "4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c",
            "git_blob": "9b29f60ba17990470adf30ffd5e0cd48407bc9ee"
        },
        66
    ],
    [
        "test_audit_fixed51_manifests.py",
        {
            "bytes": 26212,
            "sha256": "2d90bfb0dd816b5667a2847f3507b3ddf7b52849a87c9c0b00286638264c3b14",
            "git_blob": "1d07c83520bd3c67f4d068bc06ec19fec222d05e"
        },
        40
    ],
    [
        "test_audit_fixed99_manifests.py",
        {
            "bytes": 31300,
            "sha256": "c7bc5f3b26c55890c2f6bbdbc470cadbbb7a957286d08f84f09687536c34ef75",
            "git_blob": "d00019fcb18e1389fb7b1e7e3bbabff20035f69a"
        },
        40
    ]
]


class Fixed99FFBAManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            raw = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.equal(A.B.identity(raw), FIXTURE_PIN):
                raise ValueError("Whole FFBA fixture index changed")
            payload = A.strict(raw)
            if payload["schema"] != "p196.fixed99.FFBA.exact-fixtures.v1" or len(payload["files"]) != 16:
                raise ValueError("Exact sixteen original FFBA fixture files")
            for row in payload["files"]:
                identity = A.B.content_pin(row["identity"])
                body = A.B.read_regular(index.parent, row["file"], identity["bytes"])
                if not A.equal(A.B.identity(body), identity):
                    raise ValueError("Complete original FFBA fixture changed")
                cls.raw[identity["git_blob"]] = body
        else:
            for blob, row in cls.table.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.table):
            raise ValueError("Complete fixture body domain")
        for blob, raw in cls.raw.items():
            if not A.equal(A.B.identity(raw), cls.table[blob]["identity"]):
                raise ValueError("Fixture is not the exact historical body")

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-ffba-metadata-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def blob(self, prefix):
        values = [b for b in self.table if b.startswith(prefix)]
        self.assertEqual(len(values), 1)
        return values[0]

    def value(self, prefix):
        return A.strict(self.raw[self.blob(prefix)])

    def binding(self, prefix):
        return self.table[self.blob(prefix)]

    def install(self, prefix, raw=None, name=None):
        blob = self.blob(prefix)
        path = self.root / (name or self.table[blob]["canonical_path"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(self.raw[blob] if raw is None else raw)
        return path

    def call(self, prefix, *, raw=None, value=None, role=None, name=None, installed=False, public=False):
        binding = self.binding(prefix)
        selected_name = name or binding["canonical_path"]
        if not installed:
            self.install(prefix, raw=raw, name=selected_name)
        rows = []
        result = (G.inspect if public else A.inspect)(
            selected_name, self.value(prefix) if value is None else value, rows, root=self.root,
            validator_role=role if role is not None else binding["original_roles"][0])
        return result, rows

    def refuse(self, prefix, mutate, *, semantic=False):
        value = self.value(prefix)
        mutate(value)
        if semantic:
            with self.assertRaises((ValueError, TypeError, KeyError, IndexError, AttributeError)):
                A.verify_metadata(value, self.binding(prefix))
        else:
            result, rows = self.call(prefix, value=value)
            self.assertEqual(result["status"], "needs-schema-review")
            self.assertEqual(rows, [])
            self.assertFalse(result["native_acceptance"])

    def test01_exact_sixteen_bodies_seventeen_role_versions_and_bounds(self):
        self.assertEqual(len(self.table), 16)
        self.assertEqual(len(A.ROLE_BODIES), 16)
        self.assertEqual(sum(map(len, A.ROLE_BODIES.values())), 17)
        self.assertEqual(sum(row["counts"]["sources"] for row in self.table.values()), 40)
        self.assertEqual(A.MAX_BODY, 1270677)
        self.assertEqual(A.MAX_TABLE, 540582)
        self.assertEqual(A.DATA_PIN["bytes"], 497451)
        self.assertEqual((A.MAX_DEPTH, A.MAX_NODES), (64, 200000))

    def test02_all_whole_originals_keep_status_and_zero_current_credit(self):
        for blob, binding in self.table.items():
            with self.subTest(blob=blob):
                result, rows = self.call(blob)
                self.assertEqual(result["status"], "inspected")
                self.assertEqual(result["recorded_manifest_status"], binding["recorded_status"])
                self.assertEqual(len(rows), 1)
                self.assertFalse(result["native_acceptance"])
                self.assertFalse(result["runtime_authority_granted"])
                self.assertFalse(result["source_or_object_execution"])
                self.assertFalse(result["external_payloads_rehashed"])
                self.assertEqual(result["current_official_replay_credit"], 0)
                self.assertEqual(result["native_invocations"], 0)

    def test03_every_original_role_reaches_the_public_appended_entry(self):
        for blob, binding in self.table.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, public=True)
                    self.assertEqual(result["status"], "inspected")
                    self.assertEqual(result["original_validator_path"], role)
                    self.assertEqual(result["original_manifest_identity"], binding["identity"])
                    self.assertEqual(len(rows), 1)

    def test04_shared_original_role_retains_both_complete_versions(self):
        first, second = self.binding("00b3"), self.binding("d2e8")
        role = first["original_roles"][0]
        self.assertIn(role, second["original_roles"])
        self.assertNotEqual(first["identity"], second["identity"])
        for prefix in ("00b3", "d2e8"):
            result, _ = self.call(prefix, role=role)
            self.assertEqual(result["status"], "inspected")
        result, rows = self.call("00b3", raw=self.raw[self.blob("d2e8")], role=role)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test05_all_prior_roles_delegate_without_reading_new_sidecar(self):
        old = (list(G.B.bindings().values()) + list(G.bindings().values())
               + list(G.fixed51_bindings().values()) + list(G.fixed99_bindings().values()))
        roles = {p for row in old for p in row["original_roles"]}
        self.assertFalse(roles.intersection(A.ROLE_BODIES))
        with mock.patch.object(A, "bindings", side_effect=AssertionError("unrelated sidecar read")):
            for role in roles:
                self.assertIsNone(A.inspect(role, {"schema": "unrelated"}, [], root=self.root, validator_role=role))

    def test06_unknown_role_and_schema_do_not_claim_inspection(self):
        with mock.patch.object(A, "bindings", side_effect=AssertionError("unselected table")):
            self.assertIsNone(A.inspect("unrelated.json", {"schema": "unrelated"}, [], root=self.root))

    def test07_exclusive_schema_requires_selected_original_role(self):
        for prefix in ("00b3", "214e", "258b"):
            result, rows = self.call(prefix, role="research/unbound/MANIFEST.json")
            self.assertEqual(result["status"], "needs-schema-review")
            self.assertEqual(rows, [])

    def test08_shared_old_schema_still_uses_old_fail_closed_role_gate(self):
        result, rows = self.call("09f5", role="research/unbound/MANIFEST.json", public=True)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test09_canonical_path_is_not_interchangeable_with_a_copy(self):
        result, rows = self.call("09f5", name="research/copied/MANIFEST.json")
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test10_other_whole_body_cannot_replace_selected_role(self):
        result, rows = self.call("09f5", raw=self.raw[self.blob("e17a")])
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test11_appended_truncated_and_reformatted_originals_refused(self):
        original = self.raw[self.blob("09f5")]
        for raw in (original + b"\n", original[:-1], A.canonical(self.value("09f5"))):
            with self.subTest(identity=A.B.identity(raw)):
                result, rows = self.call("09f5", raw=raw)
                self.assertEqual(result["status"], "needs-schema-review")
                self.assertEqual(rows, [])

    def test12_missing_original_is_not_recovered_from_metadata(self):
        result, rows = self.call("09f5", installed=True)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test13_symlinks_traversal_and_nonstrings_fail_closed(self):
        path = self.root / self.binding("09f5")["canonical_path"]
        path.parent.mkdir(parents=True)
        actual = self.root / "actual.json"
        actual.write_bytes(self.raw[self.blob("09f5")])
        path.symlink_to(actual)
        result, rows = self.call("09f5", installed=True)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])
        base = self.root
        self.root = base / "parent-case"
        self.root.mkdir()
        outside = base / "outside"
        outside.mkdir()
        (self.root / "research").symlink_to(outside, target_is_directory=True)
        result, rows = self.call("09f5", installed=True)
        self.assertEqual(result["status"], "needs-schema-review")
        for name in ("../escape.json", "/absolute.json", "bad\\name.json"):
            rows = []
            result = A.inspect(name, self.value("00b3"), rows, root=self.root,
                               validator_role=self.binding("00b3")["original_roles"][0])
            self.assertEqual(result["status"], "needs-schema-review")
            self.assertEqual(rows, [])
        for role in (1, ["bad"], {"bad": True}):
            result = A.inspect("missing.json", self.value("00b3"), [], root=self.root, validator_role=role)
            self.assertEqual(result["status"], "needs-schema-review")

    def test14_parsed_bool_float_nonfinite_refused_key_order_accepted(self):
        for bad in (False, 0.0, float("nan"), float("inf")):
            self.refuse("09f5", lambda v: v.update(repository_api_mutations=bad))
        value = self.value("09f5")
        reordered = dict(reversed(list(value.items())))
        reordered["limits"] = dict(reversed(list(value["limits"].items())))
        result, _ = self.call("09f5", value=reordered)
        self.assertEqual(result["status"], "inspected")

    def test15_duplicate_json_keys_and_nonfinite_constants_refused(self):
        for raw in (b'{"x":1,"x":1}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}'):
            with self.assertRaises(ValueError):
                A.strict(raw)
        for raw in self.raw.values():
            self.assertEqual(type(A.strict(raw)), dict)

    def test16_sidecar_byte_identity_and_missing_file_are_not_optional(self):
        original = A.B.read_regular
        for replacement in (b"{}", b"", None):
            def reader(root, name, maximum):
                if name == A.DATA_FILE:
                    if replacement is None:
                        raise FileNotFoundError("owned missing sidecar")
                    return replacement
                return original(root, name, maximum)
            with mock.patch.object(A, "_BINDINGS", None), mock.patch.object(A.B, "read_regular", side_effect=reader):
                with self.assertRaises((ValueError, FileNotFoundError)):
                    A.bindings()

    def test17_rebound_sidecar_still_requires_exact_roles_paths_and_types(self):
        blob = self.blob("09f5")
        def bad_role(table):
            table[blob]["original_roles"] = ["research/changed/MANIFEST.json"]
        def bad_path(table):
            table[blob]["canonical_path"] = "research/changed/MANIFEST.json"
        def bad_type(table):
            table[blob]["identity"]["bytes"] = float(table[blob]["identity"]["bytes"])
        def extra(table):
            table[blob]["unselected"] = True
        original = A.B.read_regular
        for mutate in (bad_role, bad_path, bad_type, extra):
            table = copy.deepcopy(self.table)
            mutate(table)
            raw = A.canonical(table)
            def reader(root, name, maximum):
                return raw if name == A.DATA_FILE else original(root, name, maximum)
            with mock.patch.object(A, "_BINDINGS", None), mock.patch.object(A, "DATA_PIN", A.B.identity(raw)), \
                    mock.patch.object(A.B, "read_regular", side_effect=reader):
                with self.assertRaises(ValueError):
                    A.bindings()

    def test18_every_selected_field_and_unknown_key_stays_exact(self):
        for prefix in ("09f5", "258b"):
            for key in self.value(prefix):
                with self.subTest(prefix=prefix, field=key):
                    self.refuse(prefix, lambda v, k=key: v.update({k: {"changed": True}}), semantic=True)
            self.refuse(prefix, lambda v: v.update(unselected_authority=True), semantic=True)

    def test19_preparation_and_provider_zero_counters_keep_integer_type(self):
        for bad in (False, 0.0, 1):
            self.refuse("09f5", lambda v: v.update(repository_api_mutations=bad), semantic=True)
            self.refuse("09f5", lambda v: v["provider_policy"].update(source_compiles=bad), semantic=True)
            self.refuse("8189", lambda v: v["provider_policy"].update(accepted_provider_replays=bad), semantic=True)
            self.refuse("09f5", lambda v: v["preparation"].update(host_calls=bad), semantic=True)

    def test20_original_resource_checker_axiom_and_request_gates_literal(self):
        self.refuse("09f5", lambda v: v["limits"].update(threads=True), semantic=True)
        self.refuse("09f5", lambda v: v["limits"].update(per_process_seconds=1201), semantic=True)
        self.refuse("09f5", lambda v: v["checker"].update(tag="v4.20.0"), semantic=True)
        self.refuse("09f5", lambda v: v["allowed_axioms"].append("unproved"), semantic=True)
        self.refuse("09f5", lambda v: v["read_only_route"].update(api_methods=["GET", "POST"]), semantic=True)
        self.refuse("8189", lambda v: v["read_only_route"].update(request_hard_cap=751), semantic=True)

    def test21_runtime_and_source_identities_are_not_replaceable(self):
        self.refuse("09f5", lambda v: v["runtime"].update(version="4.20.0"), semantic=True)
        self.refuse("09f5", lambda v: v["source_selection"][0]["source"].update(git_blob="0" * 40), semantic=True)
        self.refuse("09f5", lambda v: v["controller_identity"].update(git_blob=123), semantic=True)
        self.refuse("8189", lambda v: v["source_selection"]["source_order"][0]["source_peer"].update(bytes=True),
                    semantic=True)
        dependency = A.B.read_regular(TOOLS, "audit_fixed_original_manifests.py", A.DEPENDENCY_PIN["bytes"])
        self.assertEqual(A.B.identity(dependency), A.DEPENDENCY_PIN)

    def test22_module_uniqueness_and_exact_public_audit_order(self):
        self.refuse("09f5", lambda v: v["source_selection"][1].update(module=v["source_selection"][0]["module"]),
                    semantic=True)
        self.refuse("09f5", lambda v: v["source_selection"][0]["ordered_audits"].reverse(), semantic=True)
        self.refuse("09f5", lambda v: v["source_selection"][0].update(ordered_audits=[]), semantic=True)
        self.refuse("09f5", lambda v: v["source_selection"][0].update(verification_scope="ALL_THEOREMS"),
                    semantic=True)
        self.refuse("09f5", lambda v: v["source_selection"][0].update(proof_claim="CURRENT_FULL_PASS"),
                    semantic=True)

    def test23_source_reviews_and_predecessors_do_not_become_native_pass(self):
        self.refuse("09f5", lambda v: v["source_selection"][0]["source_review"].update(status="FULL_PASS"),
                    semantic=True)
        self.refuse("09f5", lambda v: v["source_selection"][0].update(predecessor="not-a-blob"), semantic=True)
        self.refuse("8189", lambda v: v["source_selection"]["source_order"][0].update(predecessor=1),
                    semantic=True)
        value = self.value("09f5")
        result = A.verify_metadata(value, self.binding("09f5"))
        self.assertFalse(result["current_compilation_claimed"])
        self.assertEqual(result["current_official_replay_credit"], 0)
        self.assertTrue(all(r["kind"] == "planned-or-qualified-historical-source"
                            for r in result["original_source_rows"]))

    def test24_later_source_order_count_and_audit_vectors_are_typed(self):
        for bad in (True, 2.0, 3):
            value = self.value("8189")
            value["source_selection"]["source_count"] = bad
            with self.assertRaises(ValueError):
                A.selected_sources(value)
        for field in ("inline_audit_vector", "imported_audit_vector"):
            value = self.value("8189")
            value["source_selection"][field][0] = True
            with self.assertRaises(ValueError):
                A.selected_sources(value)
        value = self.value("8189")
        value["source_selection"]["native_entries_at_preparation"] = 1
        with self.assertRaises(ValueError):
            A.selected_sources(value)
        self.assertEqual(len(A.selected_sources(self.value("ffdc"))), 6)

    def test25_planned_dependency_requires_exact_prior_supplier(self):
        mutations = (
            lambda d: d.update(provider_target=True),
            lambda d: d.update(provider_target=1.0),
            lambda d: d.update(provider_target=2),
            lambda d: d.update(consumer_target=1),
            lambda d: d.update(module="P196.Unselected"),
            lambda d: d["source"].update(git_blob="0" * 40),
            lambda d: d.update(required_status="FULL_PASS"),
            lambda d: d.update(extra_authority=True),
        )
        for mutate in mutations:
            value = self.value("8189")
            mutate(value["source_selection"]["selected_target_dependencies"][0])
            with self.assertRaises(ValueError):
                A.selected_sources(value)
        value = self.value("8189")
        value["source_selection"]["selected_target_dependencies"].append(
            copy.deepcopy(value["source_selection"]["selected_target_dependencies"][0]))
        with self.assertRaises(ValueError):
            A.selected_sources(value)

    def test26_zero_entry_proposal_keeps_once_only_and_source_identity(self):
        for prefix in ("00b3", "214e"):
            for field in ("recursive_continuation", "original_file_mutation", "source_identity_change"):
                self.refuse(prefix, lambda v, k=field: v["zero_entry_continuation_policy"].update({k: True}),
                            semantic=True)
            for bad in (True, 1.0, 2):
                self.refuse(prefix, lambda v, x=bad: v["zero_entry_continuation_policy"].update(
                    maximum_total_selected_source_native_entries=x), semantic=True)
            self.refuse(prefix, lambda v: v["zero_entry_continuation_policy"]["source_contracts"][0].update(
                proposed_once_only_continuation_path=v["zero_entry_continuation_policy"]["source_contracts"][0][
                    "original_global_path"]), semantic=True)
            result = A.verify_metadata(self.value(prefix), self.binding(prefix))
            self.assertTrue(result["historical_continuation_proposal"])
            self.assertFalse(result["current_continuation_authority"])

    def test27_original_timeout_keeps_no_object_or_improvement_claim(self):
        value = self.value("00b3")
        prior = value["source_selection"][1]["predecessor"]
        self.assertEqual(prior["disposition"], "CONSUMED_COMPILE_WALL_TIMEOUT_NO_DIAGNOSTIC")
        self.assertEqual(prior["exit_code"], -9)
        for field in ("object_produced", "checker_entered", "imported_audit_entered",
                      "timeout_declaration_identified", "performance_improvement_established"):
            self.refuse("00b3", lambda v, k=field: v["source_selection"][1]["predecessor"].update({k: True}),
                        semantic=True)
        self.refuse("00b3", lambda v: v["source_selection"][1]["predecessor"].update(elapsed_seconds=1199.9),
                    semantic=True)
        self.refuse("00b3", lambda v: v["performance_successor_qualification"].update(
            performance_improvement_established=True), semantic=True)
        self.refuse("00b3", lambda v: v["performance_successor_qualification"].update(native_limit_increased=True),
                    semantic=True)

    def test28_prepared_frozen_and_failed_statuses_are_not_interchangeable(self):
        expected = {
            "09f5": "ROOT_FROZEN_FOR_ONE_EXECUTION",
            "3178": "INACTIVE_PREPARED_PENDING_DISTINCT_CONTROL_AND_ROOT_FREEZE",
            "e17a": "SOURCE_ONLY_REVIEW_REQUIRED",
            "258b": "ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION",
        }
        for prefix, status in expected.items():
            self.assertEqual(self.value(prefix)["status"], status)
            self.refuse(prefix, lambda v: v.update(status="CURRENT_FULL_NATIVE_PASS"), semantic=True)
            self.refuse(prefix, lambda v: v.update(current_execution_authorized=True), semantic=True)
        self.refuse("258b", lambda v: v["original_artifact"].update(conclusion="success"), semantic=True)

    def test29_fixed_five_inventory_names_crc_and_tuples_stay_complete(self):
        mutations = (
            lambda v: v["original_inventory"].pop(),
            lambda v: v["original_inventory"][1].update(name=v["original_inventory"][0]["name"]),
            lambda v: v["original_inventory"][0].update(name="../escape"),
            lambda v: v["original_inventory"][0].update(is_directory=True),
            lambda v: v["original_inventory"][0].update(zip_crc32=True),
            lambda v: v["original_inventory"][0].update(zip_crc32=4294967296),
            lambda v: v["original_inventory"][0].update(compression=99),
            lambda v: v["original_inventory"][0].update(header_offset=-1),
            lambda v: v["original_inventory"][0].update(bytes=1.0),
        )
        for mutate in mutations:
            self.refuse("258b", mutate, semantic=True)

    def test30_selected_original_roles_require_whole_inventory_members(self):
        self.refuse("258b", lambda v: v["selected"][0].update(original_member="missing/member"), semantic=True)
        self.refuse("258b", lambda v: v["selected"][0]["original"].update(git_blob="0" * 40), semantic=True)
        self.refuse("258b", lambda v: v["selected"][1].update(role=v["selected"][0]["role"]), semantic=True)
        self.refuse("258b", lambda v: v["selected"].pop(), semantic=True)
        result = A.verify_metadata(self.value("258b"), self.binding("258b"))
        self.assertEqual(result["historical_inventory_members"], 776)
        self.assertEqual(result["historical_selected_roles"], 73)
        self.assertFalse(result["external_original_members_rehashed_here"])

    def test31_identical_payload_aliases_keep_complete_first_role_inverse(self):
        value = self.value("258b")
        self.assertEqual(len(value["identical_payload_aliases"]), 13)
        self.refuse("258b", lambda v: v["identical_payload_aliases"].pop(), semantic=True)
        self.refuse("258b", lambda v: v["identical_payload_aliases"][0].update(same_post_as="unselected"),
                    semantic=True)
        self.refuse("258b", lambda v: v["identical_payload_aliases"][0]["original"].update(bytes=1),
                    semantic=True)
        result = A.verify_metadata(value, self.binding("258b"))
        self.assertEqual(result["historical_unique_selected_payloads"], 60)
        self.assertEqual(result["historical_aliases"], 13)

    def test32_auxiliary_controls_are_bound_data_without_execution(self):
        self.refuse("258b", lambda v: v["auxiliary_original_members_verified_not_posted"].pop(), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["controls"]["native_code"]["adapter"].update(
            git_blob="0" * 40), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["controls"].update(original_provider_count=True),
                    semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["controls"].update(native_entry_controls_required=False),
                    semantic=True)
        with mock.patch("subprocess.run", side_effect=AssertionError("No archived control may execute")):
            result, _ = self.call("258b")
        self.assertEqual(result["historical_auxiliary_roles"], 43)
        self.assertFalse(result["source_or_object_execution"])

    def test33_presence_absence_and_publication_roles_do_not_infer_entry(self):
        value = self.value("258b")
        index = next(i for i, row in enumerate(value["original_links"]["presence"]) if not row["present"])
        self.refuse("258b", lambda v: v["original_links"]["presence"][index].update(will_publish=True),
                    semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["presence"][index].update(
            original=v["original_archive"]), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["presence"][0].update(present=1), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["presence"][0].update(suffix="missing/member"),
                    semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["presence"].pop(), semantic=True)
        self.assertTrue(all(row["absence_qualification"] for row in value["original_links"]["leaf_outcomes"]))

    def test34_exact_four_original_passes_keep_ordered_stages_and_objects(self):
        value = self.value("258b")
        outcomes = value["original_links"]["leaf_outcomes"]
        self.assertEqual([r["original_four_gate_accepted"] for r in outcomes], [True, True, False, True, True])
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][0]["stages"].reverse(), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][0]["stages"][0].update(returncode=False),
                    semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][0]["stages"][0].update(started=False),
                    semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][0]["object"].update(git_blob="0" * 40),
                    semantic=True)
        result = A.verify_metadata(value, self.binding("258b"))
        self.assertEqual(result["historical_accepted_sources"], [value["fixed_source_order"][i] for i in (0, 1, 3, 4)])
        self.assertFalse(result["native_acceptance"])
        self.assertEqual(result["current_official_replay_credit"], 0)

    def test35_consumed_compile_failure_cannot_gain_object_or_later_stage(self):
        value = self.value("258b")
        failed = value["original_links"]["leaf_outcomes"][2]
        self.assertEqual(failed["source"], "41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0")
        self.assertEqual(failed["observed_aggregate_state"], "FAILED_CONSUMED")
        self.assertIsNone(failed["object"])
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][2].update(
            object=v["original_links"]["leaf_outcomes"][0]["object"]), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][2].update(
            original_four_gate_accepted=True), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][2]["stages"].append(
            copy.deepcopy(v["original_links"]["leaf_outcomes"][0]["stages"][1])), semantic=True)
        self.refuse("258b", lambda v: v["original_links"]["leaf_outcomes"][2]["stages"][0].update(returncode=0),
                    semantic=True)

    def test36_disabled_original_specs_and_source_contracts_remain_literal(self):
        self.refuse("258b", lambda v: v["fixed_source_contracts"][0]["spec"].update(enabled=True), semantic=True)
        self.refuse("258b", lambda v: v["fixed_source_contracts"][0]["spec"].update(source_status="COMPILED"),
                    semantic=True)
        self.refuse("258b", lambda v: v["fixed_source_contracts"][0]["spec"].update(required_leaf_stage_count=3),
                    semantic=True)
        self.refuse("258b", lambda v: v["fixed_source_contracts"][0].update(index=True), semantic=True)
        self.refuse("258b", lambda v: v["fixed_source_contracts"][0]["files"]["source"]["pin"].update(bytes=1),
                    semantic=True)
        self.refuse("258b", lambda v: v["fixed_source_order"].reverse(), semantic=True)

    def test37_old_io_policy_is_not_current_write_or_retry_authority(self):
        for key in ("compiler_calls", "runtime_calls", "test_calls", "target_calls", "other_git_writes"):
            self.refuse("258b", lambda v, k=key: v["io_policy"].update({k: 1}), semantic=True)
        self.refuse("258b", lambda v: v["io_policy"].update(automatic_retry=True), semantic=True)
        self.refuse("258b", lambda v: v["write_policy"].update(maximum_post_attempts_including_manifest=100),
                    semantic=True)
        self.refuse("258b", lambda v: v["write_policy"].update(unknown_outcome="RETRY"), semantic=True)
        result, _ = self.call("258b")
        self.assertFalse(result["current_publication_authority"])
        self.assertFalse(result["runtime_authority_granted"])
        self.assertEqual(result["native_invocations"], 0)

    def test38_all_prior_methods_dispatcher_and_complete_hook_inverse(self):
        total = 0
        for filename, pin, count in OLD_TESTS:
            raw = A.B.read_regular(TOOLS / "tests", filename, pin["bytes"])
            self.assertEqual(A.B.identity(raw), pin)
            tree = ast.parse(raw.decode("utf-8"), filename=filename)
            methods = [node.name for node in ast.walk(tree)
                       if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test")]
            self.assertEqual(len(methods), count)
            total += count
        self.assertEqual(total, 146)
        dispatcher = A.B.read_regular(TOOLS, "audit_checkpoints.py", DISPATCHER_PIN["bytes"])
        self.assertEqual(A.B.identity(dispatcher), DISPATCHER_PIN)
        compile(ast.parse(dispatcher.decode("utf-8")), "tools/audit_checkpoints.py", "exec")
        raw = A.B.read_regular(TOOLS, "audit_fixed_interval_manifests.py", CURRENT_GUARD_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), CURRENT_GUARD_AFTER)
        self.assertTrue(raw.endswith(GUARD177_SUFFIX))
        self.assertEqual(len(raw), GUARD_AFTER["bytes"] + len(GUARD177_SUFFIX))
        raw = raw[:-len(GUARD177_SUFFIX)]
        self.assertEqual(A.B.identity(raw), GUARD_AFTER)
        self.assertEqual(A.B.identity(raw[:GUARD_BEFORE["bytes"]]), GUARD_BEFORE)
        suffix = raw[GUARD_BEFORE["bytes"]:]
        self.assertEqual(len(suffix), 515)
        self.assertTrue(suffix.startswith(b"\n\n# Separate fixed99 FFBA/fixed-five entry."))
        self.assertEqual(raw.count(b"_fixed99_guard_inspect = inspect"), 1)
        self.assertIn(b"return _fixed99_guard_inspect(name, value, rows, root=root, validator_role=validator_role)", suffix)
        compile(ast.parse(raw.decode("utf-8")), "tools/audit_fixed_interval_manifests.py", "exec")
        own = A.B.read_regular(TOOLS, "audit_fixed99_ffba_manifests.py", 65536)
        compile(ast.parse(own.decode("utf-8")), "tools/audit_fixed99_ffba_manifests.py", "exec")
        self.assertTrue(callable(G.inspect) and callable(G._fixed99_guard_inspect))

    def test39_nested_identity_types_and_unchanged_finite_bounds(self):
        pin = copy.deepcopy(self.binding("09f5")["identity"])
        for key, bad in (("git_blob", 123), ("bytes", True), ("bytes", 1.0), ("sha256", 123)):
            item = copy.deepcopy(pin)
            item[key] = bad
            with self.assertRaises((ValueError, TypeError)):
                A.scan({"nested": item})
        for bad in (float("nan"), float("inf"), 9007199254740992):
            with self.assertRaises(ValueError):
                A.scan({"nested": bad})
        value = None
        for _ in range(65):
            value = [value]
        with self.assertRaises(ValueError):
            A.scan(value)
        with self.assertRaises(ValueError):
            A.scan([None] * 200001)
        (self.root / "over.bin").write_bytes(b"123456789")
        with self.assertRaises(ValueError):
            A.B.read_regular(self.root, "over.bin", 8)
        self.assertEqual(A.MAX_BODY, 1270677)
        self.assertEqual(A.MAX_TABLE, 540582)

    def test40_late_refusal_has_no_partial_receipt_or_current_authority(self):
        with mock.patch.object(A, "verify_metadata", side_effect=ValueError("owned late semantic refusal")):
            result, rows = self.call("258b", public=True)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])
        self.assertFalse(result["native_acceptance"])
        with mock.patch("subprocess.run", side_effect=AssertionError("No child process")):
            result, rows = self.call("258b", public=True)
        self.assertEqual(result["status"], "inspected")
        self.assertEqual(len(rows), 1)
        self.assertFalse(result["runtime_authority_granted"])
        self.assertFalse(result["proof_promotion"])
        self.assertFalse(result["current_publication_authority"])


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed99FFBAManifestTests)
    expected_numbers = ["test%02d_" % n for n in range(1, 41)]
    if len(names) != 40 or any(not name.startswith(prefix) for name, prefix in zip(names, expected_numbers)):
        raise ValueError("Exact forty FFBA method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed99FFBAManifestTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 40 and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses)
    report = {"schema": "p196.fixed99-ffba-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "whole_original_bodies": 16, "original_role_versions": 17, "old146_methods_changed": False,
              "native_execution": False, "external_payload_acquisition": False, "current_authority": None}
    if args.evidence:
        Path(args.evidence).write_text(json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    print("FIXED99_FFBA_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
