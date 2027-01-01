"""Forty exact fixed177 historical admission cases; no native or network work."""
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
import audit_fixed177_manifests as A
import audit_fixed_interval_manifests as G

FIXTURES = None
FIXTURE_PIN = {"bytes":4757,"sha256":"28293858fd724cd138c4c28bd00703708b6bfc7904585c3c06ee63dcbbc0d1f2","git_blob":"238cd04a3de59f56bdf48c68b9a780c6914cfcf4"}
INTERVAL_BEFORE = {"bytes":105699,"sha256":"3925e2029368353cd78a0ac9db6c51b24f422845dff2956f0f59da5acdb1d38d","git_blob":"818316053b573d9e77ace323d6ac32645639cdf0"}
INTERVAL_AFTER = {"bytes":106205,"sha256":"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3","git_blob":"c3e41c58c57ec13cbf34a8979dd3a44bde50443d"}
DISPATCH_SUFFIX = "\n\n# Additive fixed177 historical admission; the complete predecessor remains literal.\n_fixed177_predecessor_inspect = inspect\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    from audit_fixed177_manifests import inspect as inspect_fixed177\n    observed = inspect_fixed177(name, value, rows, root=root, validator_role=validator_role)\n    if observed is not None:\n        return observed\n    return _fixed177_predecessor_inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
OLD_TABLES = {
    "fixed_original_manifest_bindings.json": {
        "bytes": 332528,
        "sha256": "b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6",
        "git_blob": "668fd69c1bce5c475fdb5017c77014af8919a9ad"
    },
    "fixed_interval_manifest_bindings.json": {
        "bytes": 540582,
        "sha256": "1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273",
        "git_blob": "0d97cc9270215aa8efcfd83b138e88d9f25c1ae6"
    },
    "fixed51_manifest_bindings.json": {
        "bytes": 192487,
        "sha256": "945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907",
        "git_blob": "60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8"
    },
    "fixed99_manifest_bindings.json": {
        "bytes": 464602,
        "sha256": "ab3511c86552af3ea3f78f3f2a7d23c07badd3d9c25c4c71d72037714a9f5d0e",
        "git_blob": "08d7aed30883d6a57fa321840026206d40f53134"
    },
    "fixed99_ffba_manifest_bindings.json": {
        "bytes": 497451,
        "sha256": "84def7d205c6d0282b36e32fc8b4b6e6315fb9309f8073703479468c6684eece",
        "git_blob": "0d88c0097174371a2625402531c00c564721c917"
    }
}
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
FFBA_AFTER = {"bytes":38397,"sha256":"7d983410172527fe8124a64aa365265c6d9ce0d226dd1865095721b35c1fa202","git_blob":"ceb3e5072b03886721aa636c5c333024559741e7"}
_UNSET = object()

class Fixed177ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        table = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        cls.records = {row["identity"]["git_blob"]: row
                       for row in table["manifests"] + table["nonautomatic"]}
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            raw = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.F.equal(A.B.identity(raw), FIXTURE_PIN):
                raise ValueError("Complete fixed177 fixture index changed")
            value = A.F.strict(raw)
            if value["schema"] != "p196.fixed177.exact-fixtures.v1" or len(value["files"]) != 11:
                raise ValueError("Exact eleven original fixture bodies")
            for row in value["files"]:
                pin = A.exact_pin(row["identity"])
                raw = A.B.read_regular(index.parent, row["file"], pin["bytes"])
                if not A.F.equal(A.B.identity(raw), pin):
                    raise ValueError("Complete fixed177 fixture changed")
                if pin["git_blob"] in cls.raw:
                    raise ValueError("Duplicate fixture")
                cls.raw[pin["git_blob"]] = raw
        else:
            for blob, row in cls.records.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.records):
            raise ValueError("Complete fixed177 fixture domain")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Historical fixture byte identity")
            A.F.strict(raw)

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed177-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def blob(self, prefix):
        matches = [blob for blob in self.records if blob.startswith(prefix)]
        self.assertEqual(len(matches), 1)
        return matches[0]

    def value(self, prefix):
        return A.F.strict(self.raw[self.blob(prefix)])

    def binding(self, prefix):
        return self.table[self.blob(prefix)]

    def write(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return path

    def install(self, prefix, *, role=None, source_view=False, name=None, raw=None):
        blob = self.blob(prefix)
        binding = self.table[blob]
        role = role or binding["original_roles"][0]
        selected_name = name or (role if source_view else binding["canonical_path"])
        self.write(selected_name, self.raw[blob] if raw is None else raw)
        for dep in binding["dependencies"]:
            dep_name = dep["original_paths"][role] if source_view else dep["canonical_path"]
            self.write(dep_name, self.raw[dep["identity"]["git_blob"]])
        return selected_name

    def call(self, prefix, *, role=_UNSET, source_view=False, name=None,
             value=None, raw=None, installed=False, public=False):
        binding = self.binding(prefix)
        actual_role = binding["original_roles"][0] if role is _UNSET else role
        selected_name = name or (actual_role if source_view else binding["canonical_path"])
        if not installed:
            self.install(prefix, role=actual_role or binding["original_roles"][0],
                         source_view=source_view, name=selected_name, raw=raw)
        rows = []
        result = (G.inspect if public else A.inspect)(
            selected_name, self.value(prefix) if value is None else value, rows,
            root=self.root, validator_role=actual_role)
        return result, rows

    def refused(self, result, rows):
        self.assertEqual(result["status"], "needs-schema-review", str(result))
        self.assertEqual(rows, [])
        self.assertFalse(result["native_acceptance"])
        self.assertFalse(result["runtime_authority_granted"])
        self.assertFalse(result["current_origin_profile_admitted"])
        self.assertEqual(result["native_invocations"], 0)

    def shaped(self, prefix, mutate):
        binding = self.binding(prefix)
        name = self.install(prefix)
        dependencies, _ = A.local_dependencies(self.root, name, binding["original_roles"][0], binding)
        value = self.value(prefix)
        mutate(value)
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            A.verify_metadata(value, binding, dependencies)

    def test01_exact_six_bodies_seven_roles_and_five_nonautomatic_selections(self):
        self.assertEqual(len(self.table), 6)
        self.assertEqual(len(A.ROLE_BODIES), 7)
        self.assertEqual(sum(len(row["original_roles"]) for row in self.table.values()), 7)
        self.assertEqual(len(A.NONAUTOMATIC), 5)
        self.assertEqual(set(self.table).intersection(A.NONAUTOMATIC), set())
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE), (1270677, 540582))
        self.assertEqual((A.F.MAX_NODES, A.F.MAX_DEPTH), (200000, 64))

    def test02_all_six_exact_current_paths_authenticate_without_native_credit(self):
        for blob, binding in self.table.items():
            with self.subTest(blob=blob):
                result, rows = self.call(blob)
                self.assertEqual(result["status"], "inspected", str(result))
                self.assertEqual(result["original_manifest_identity"], binding["identity"])
                self.assertTrue(result["current_payload_authenticated"])
                self.assertFalse(result["historical_source_view"])
                self.assertEqual(result["recorded_manifest_status"], binding["recorded_status"])
                self.assertEqual(len(rows), 1)
                for field in ("current_compilation_claimed", "native_acceptance",
                              "proof_promotion", "runtime_authority_granted",
                              "source_or_object_execution", "external_payloads_rehashed",
                              "current_origin_profile_admitted"):
                    self.assertIs(result[field], False)
                self.assertEqual(result["current_official_replay_credit"], 0)

    def test03_all_seven_original_source_views_preserve_their_role(self):
        for blob, binding in self.table.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True)
                    self.assertEqual(result["status"], "inspected", str(result))
                    self.assertEqual(result["original_validator_path"], role)
                    self.assertFalse(result["current_payload_authenticated"])
                    self.assertTrue(result["historical_source_view"])
                    self.assertFalse(rows[0]["current_payload_authenticated"])

    def test04_all_seven_roles_reach_the_appended_public_entry(self):
        for blob, binding in self.table.items():
            for role in binding["original_roles"]:
                result, rows = self.call(blob, role=role, public=True)
                self.assertEqual(result["status"], "inspected", str(result))
                self.assertEqual(result["original_validator_path"], role)
                self.assertEqual(len(rows), 1)

    def test05_canonical_paths_require_an_explicit_exact_original_role(self):
        self.refused(*self.call("f1986", role=None))
        self.refused(*self.call("51b7", role="research/unselected/MANIFEST.json"))
        self.refused(*self.call("f1986", role=False))
        self.refused(*self.call("f1986", role=[]))

    def test06_same_bytes_at_an_unselected_path_do_not_gain_admission(self):
        self.refused(*self.call("380c", name="research/unselected/manifest.json"))
        self.refused(*self.call("f1986", name=self.binding("380c")["canonical_path"]))
        self.refused(*self.call("51b7", name="../escape.json", installed=True))

    def test07_guard_and_ffba_versions_cannot_be_crossed(self):
        self.refused(*self.call("380c", raw=self.raw[self.blob("f1986")]))
        self.refused(*self.call("f1986", raw=self.raw[self.blob("380c")]))
        self.refused(*self.call("51b7", raw=self.raw[self.blob("d10a")]))
        self.refused(*self.call("d10a", raw=self.raw[self.blob("51b7")]))

    def test08_append_truncation_and_reformatting_refuse(self):
        for raw in (self.raw[self.blob("f198b")] + b"\n",
                    self.raw[self.blob("f198b")][:-1],
                    A.F.canonical(self.value("f198b"))):
            self.refused(*self.call("f198b", raw=raw))

    def test09_missing_manifest_or_directory_is_not_reconstructed(self):
        self.refused(*self.call("51b7", installed=True))
        path = self.root / self.binding("51b7")["canonical_path"]
        path.mkdir(parents=True)
        self.refused(*self.call("51b7", installed=True))

    def test10_symbolic_links_and_parent_aliases_refuse(self):
        binding = self.binding("51b7")
        path = self.root / binding["canonical_path"]
        path.parent.mkdir(parents=True)
        real = self.write("real.json", self.raw[self.blob("51b7")])
        path.symlink_to(real)
        self.refused(*self.call("51b7", installed=True))
        path.unlink()
        old_parent = path.parent
        actual = self.root / "actual-directory"
        old_parent.rename(actual)
        old_parent.symlink_to(actual, target_is_directory=True)
        self.refused(*self.call("51b7", installed=True))

    def test11_parsed_bool_float_nonfinite_and_numeric_identity_refuse(self):
        for bad in (True, 1.0, float("nan"), float("inf")):
            value = self.value("f1986")
            value["limits"]["jobs"] = bad
            self.refused(*self.call("f1986", value=value))
        value = self.value("f1986")
        value["selection"]["git_blob"] = 123
        self.refused(*self.call("f1986", value=value))

    def test12_parsed_mapping_order_is_irrelevant_but_list_order_is_bound(self):
        value = dict(reversed(list(self.value("f1986").items())))
        value["limits"] = dict(reversed(list(value["limits"].items())))
        result, _ = self.call("f1986", value=value)
        self.assertEqual(result["status"], "inspected", str(result))
        value["build_order"].reverse()
        self.refused(*self.call("f1986", value=value))

    def test13_duplicate_keys_and_nonfinite_raw_json_are_rejected(self):
        for raw in (b'{"x":1,"x":1}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}'):
            self.write("owned.json", raw)
            with self.assertRaises(ValueError):
                A.load_object(self.root, "owned.json", A.B.identity(raw))

    def test14_whole_sidecar_and_literal_helper_bytes_are_mandatory(self):
        original = A.B.read_regular
        for selected in (A.DATA_FILE, *A.DEPENDENCIES):
            def reader(root, name, maximum):
                return b"{}" if name == selected else original(root, name, maximum)
            with mock.patch.object(A, "_TABLE", None), mock.patch.object(A.B, "read_regular", side_effect=reader):
                with self.assertRaises(ValueError):
                    A.bindings()

    def test15_rebound_table_cannot_change_role_path_tuple_or_type(self):
        raw = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        for mutate in (
            lambda v: v["manifests"][0].update(canonical_path="research/wrong.json"),
            lambda v: v["manifests"][0].update(original_roles=["research/wrong/MANIFEST.json"]),
            lambda v: v["manifests"][0]["identity"].update(bytes=True),
            lambda v: v["manifests"][0]["identity"].update(bytes=143789.0),
            lambda v: v["manifests"][0].update(extra=True),
            lambda v: v["selection"].update(bodies=True),
            lambda v: v["nonautomatic"][0].update(automatic_manifest_admission=True),
        ):
            value = copy.deepcopy(raw)
            mutate(value)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                A.validate_table(value)

    def test16_missing_selection_dependency_refuses_without_partial_receipt(self):
        name = self.install("380c")
        (self.root / self.binding("380c")["dependencies"][0]["canonical_path"]).unlink()
        self.refused(*self.call("380c", name=name, installed=True))

    def test17_crossed_dependency_body_and_symlink_refuse(self):
        binding = self.binding("380c")
        self.install("380c")
        dep = binding["dependencies"][0]
        path = self.root / dep["canonical_path"]
        path.write_bytes(self.raw[self.blob("25ef")])
        self.refused(*self.call("380c", installed=True))
        path.unlink()
        target = self.write("selection.json", self.raw[self.blob("03b4")])
        path.symlink_to(target)
        self.refused(*self.call("380c", installed=True))

    def test18_original_source_view_cannot_borrow_a_current_dependency(self):
        binding = self.binding("f1986")
        role = binding["original_roles"][1]
        self.install("f1986", role=role, source_view=True)
        dep = binding["dependencies"][0]
        (self.root / dep["original_paths"][role]).unlink()
        self.write(dep["canonical_path"], self.raw[dep["identity"]["git_blob"]])
        self.refused(*self.call("f1986", role=role, source_view=True, installed=True))

    def test19_complete_guard_selection_join_preserves_every_field(self):
        binding = self.binding("380c")
        value = self.value("380c")
        self.install("380c")
        deps, _ = A.local_dependencies(self.root, binding["canonical_path"], binding["original_roles"][0], binding)
        with self.assertRaises(ValueError):
            changed = copy.deepcopy(deps)
            changed["selection"]["current_ownership"] = True
            A.verify_guard_control(value, binding, changed)
        with self.assertRaises(ValueError):
            changed = copy.deepcopy(deps)
            changed["selection"]["status"] = "PASS"
            A.verify_guard_control(value, binding, changed)

    def test20_guard_counts_indices_and_original_limits_are_exact(self):
        self.shaped("f1986", lambda v: v["counts"].update(new_guard_sources=True))
        self.shaped("f1986", lambda v: v["counts"].update(new_public_types=81))
        self.shaped("f1986", lambda v: v["build_order"][0].update(index=False))
        self.shaped("f1986", lambda v: v["limits"].update(timeout_seconds=1201))
        self.shaped("f1986", lambda v: v.update(separate_official_object_checker=True))

    def test21_original_source_driver_and_named_audit_joins_are_exact(self):
        self.shaped("f1986", lambda v: v["build_order"][0]["public_type_audit"].update(public_type_count=8))
        self.shaped("f1986", lambda v: v["public_type_audits_by_module"].pop(next(iter(v["public_type_audits_by_module"]))))
        self.shaped("f1986", lambda v: v["source_reviews"]["subjects"][0]["source"].update(git_blob="0" * 40))
        self.shaped("380c", lambda v: v["build_order"][0].update(status="ACCEPTED"))

    def test22_cache_partition_order_and_complete_copied_bytes_are_bound(self):
        self.shaped("f198b", lambda v: v["native_restored_rows"].reverse())
        self.shaped("f198b", lambda v: v["restored_rows"].pop())
        self.shaped("f198b", lambda v: v.update(required_prior_object_bytes=34252225))
        self.shaped("f198b", lambda v: v["saved_git_restored_rows"].reverse())

    def test23_cache_cannot_gain_guard29_objects_or_current_replay(self):
        self.shaped("f198b", lambda v: v["verified_new_guard_objects"].append(v["restored_rows"][0]))
        self.shaped("f198b", lambda v: v.update(dependency_compiler_invocations=1))
        self.shaped("f198b", lambda v: v.update(dependency_compiler_invocations=False))
        self.shaped("f198b", lambda v: v.update(global_prior_qualification_scope_unchanged=False))

    def test24_cache_original_qualification_and_retained_object_are_exact(self):
        self.shaped("f198b", lambda v: v["restored_rows"][0]["retained_carrier"]["object"].update(git_blob="0" * 40))
        self.shaped("f198b", lambda v: v["restored_rows"][0]["original_qualification_locator"].update(path=[True]))
        self.shaped("f198b", lambda v: v["restored_rows"][0].update(original_qualification_scope_unchanged=False))
        self.shaped("f198b", lambda v: v["restored_rows"][0].update(new_full_public_type_credit=1))

    def test25_cache_control_link_is_mandatory_and_cannot_substitute_preapproach(self):
        binding = self.binding("f198b")
        self.install("f198b")
        self.write(binding["dependencies"][0]["canonical_path"], self.raw[self.blob("380c")])
        self.refused(*self.call("f198b", installed=True))
        result, _ = self.call("f198b")
        self.assertEqual(result["status"], "inspected", str(result))
        self.assertEqual(result["historical_copied_objects"], 47)
        self.assertEqual(result["historical_new_guard_objects"], 0)

    def test26_all_three_ffba_controls_keep_frozen_and_prepared_statuses(self):
        for prefix in ("51b7", "caf2", "d10a"):
            result, _ = self.call(prefix)
            self.assertEqual(result["status"], "inspected", str(result))
            self.assertEqual(result["historical_manifest_status"], self.value(prefix)["status"])
            self.assertFalse(result["current_continuation_authority"])
        self.shaped("d10a", lambda v: v.update(status="ROOT_FROZEN_FOR_ONE_EXECUTION"))
        self.shaped("51b7", lambda v: v.update(status="PASS"))

    def test27_ffba_original_source_only_selection_remains_exact_and_inactive(self):
        binding = self.binding("51b7")
        self.install("51b7")
        deps, _ = A.local_dependencies(self.root, binding["canonical_path"], binding["original_roles"][0], binding)
        value = self.value("51b7")
        for mutate in (
            lambda v: v.update(status="ACCEPTED"),
            lambda v: v["ordered_sources"][0].update(native_entries=1),
            lambda v: v["ordered_sources"][0].update(audits=[]),
            lambda v: v.update(source_count=True),
        ):
            changed = copy.deepcopy(deps["source-selection"])
            mutate(changed)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                A.verify_ffba_selection(value, value["source_selection"]["source_order"], changed)

    def test28_ffba_dependency_requires_the_original_prior_target(self):
        self.shaped("caf2", lambda v: v["source_selection"]["selected_target_dependencies"][0].update(parent=2))
        self.shaped("caf2", lambda v: v["source_selection"]["selected_target_dependencies"][0].update(child=True))
        self.shaped("caf2", lambda v: v["source_selection"]["source_order"][1]["imports"].clear())
        self.shaped("51b7", lambda v: v["source_selection"]["selected_target_dependencies"].append({"parent": 1, "child": 2}))

    def test29_ffba_runtime_checker_axiom_and_readonly_fields_are_literal(self):
        self.shaped("51b7", lambda v: v["limits"].update(threads=True))
        self.shaped("51b7", lambda v: v["runtime"].update(version="4.20.0"))
        self.shaped("51b7", lambda v: v["allowed_axioms"].append("new_axiom"))
        self.shaped("51b7", lambda v: v["read_only_route"].update(API_methods="POST"))
        self.shaped("51b7", lambda v: v["read_only_route"].update(request_hard_cap=751))

    def test30_ffba_preparation_and_copied_provider_execution_remain_zero(self):
        for bad in (False, 0.0, 1):
            self.shaped("51b7", lambda v, x=bad: v["preparation"].update(controller_native_executions=x))
            self.shaped("51b7", lambda v, x=bad: v["provider_policy"].update(accepted_source_replays=x))
            self.shaped("51b7", lambda v, x=bad: v.update(repository_api_mutations=x))
        self.shaped("51b7", lambda v: v["source_selection"].update(native_entries_at_preparation=1))

    def test31_original_continuation_binding_has_a_whole_string_inverse(self):
        value = self.value("caf2")
        policy = value["zero_entry_continuation_policy"]
        A.verify_continuation(policy, value["source_selection"]["source_order"])
        raw = policy["source_contracts"][0]["original_binding_full_utf8"].encode("utf-8")
        self.assertEqual(A.B.identity(raw), policy["source_contracts"][0]["original_binding_identity"])
        changed = copy.deepcopy(policy)
        changed["source_contracts"][0]["original_binding_full_utf8"] += "\n"
        with self.assertRaises(ValueError):
            A.verify_continuation(changed, value["source_selection"]["source_order"])

    def test32_original_zero_entry_continuation_stays_unentered_and_nonrecursive(self):
        self.shaped("caf2", lambda v: v["zero_entry_continuation_policy"].update(recursive_continuation=True))
        self.shaped("caf2", lambda v: v["zero_entry_continuation_policy"].update(old_run_retry=True))
        self.shaped("caf2", lambda v: v["zero_entry_continuation_policy"]["source_contracts"][0].update(original_native_entries=1))
        self.shaped("caf2", lambda v: v["zero_entry_continuation_policy"]["source_contracts"][0]["Root_adoption_outcome"].update(status="PASS"))

    def test33_five_selection_bodies_get_no_automatic_admission(self):
        for blob in A.NONAUTOMATIC:
            value = self.value(blob)
            record = self.records[blob]
            self.assertEqual(type(value), dict)
            for role in record["original_roles"]:
                self.assertIsNone(A.inspect(record["canonical_path"], value, [], root=self.root, validator_role=role))
                self.assertIsNone(A.inspect(role, value, [], root=self.root, validator_role=role))
        self.assertEqual(self.value("20f3")["native_entries"], 0)
        self.assertEqual(self.value("39ff")["native_calls"], 0)

    def test34_unrelated_roles_do_not_load_the_new_sidecar_or_claim_results(self):
        old = (list(G.B.bindings().values()) + list(G.bindings().values())
               + list(G.fixed51_bindings().values()) + list(G.fixed99_bindings().values())
               + list(A.F.bindings().values()))
        roles = {role for row in old for role in row["original_roles"]}
        self.assertFalse(roles.intersection(A.ROLE_BODIES))
        with mock.patch.object(A, "bindings", side_effect=AssertionError("Unselected sidecar")):
            for role in roles:
                self.assertIsNone(A.inspect(role, {"schema": "unrelated"}, [], root=self.root, validator_role=role))
            self.assertIsNone(A.inspect("other.json", {"schema": []}, [], root=self.root))
        marker = {"status": "prior-delegation"}
        with mock.patch.object(G, "_fixed177_predecessor_inspect", return_value=marker) as prior:
            self.assertIs(G.inspect("other.json", {"schema": "other"}, [], root=self.root), marker)
            prior.assert_called_once()

    def test35_unknown_guard_schema_roles_fail_closed_without_generic_exemption(self):
        for schema in A.EXCLUSIVE_SCHEMAS:
            result = A.inspect("unknown/MANIFEST.json", {"schema": schema}, [], root=self.root)
            self.assertEqual(result["status"], "needs-schema-review")
        self.assertIsNone(A.inspect("unknown/MANIFEST.json", {"schema": "UNKNOWN_FROZEN_SCHEMA"}, [], root=self.root))
        self.refused(*self.call("f1986", value={"schema": "UNKNOWN_FROZEN_SCHEMA"}))

    def test36_finite_body_depth_identity_and_local_path_guards_remain(self):
        for bad in (True, 1.0, -1, A.MAX_BODY + 1):
            pin = copy.deepcopy(self.binding("380c")["identity"])
            pin["bytes"] = bad
            with self.assertRaises(ValueError):
                A.exact_pin(pin)
        value = None
        for _ in range(65):
            value = [value]
        with self.assertRaises(ValueError):
            A.F.scan(value)
        with self.assertRaises(ValueError):
            A.F.scan([None] * 200001)
        self.write("over.bin", b"123456789")
        with self.assertRaises(ValueError):
            A.B.read_regular(self.root, "over.bin", 8)
        for bad in (True, 1.0, "0"):
            with self.assertRaises(ValueError):
                A.required_zero({"calls": bad}, ("calls",), "Owned typed-zero refusal")

    def test37_all_five_old_tables_and_146_old_method_bodies_stay_literal(self):
        for filename, pin in OLD_TABLES.items():
            self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, filename, pin["bytes"])), pin)
        total = 0
        for filename, pin, count in OLD_TESTS:
            raw = A.B.read_regular(TOOLS / "tests", filename, pin["bytes"])
            self.assertEqual(A.B.identity(raw), pin)
            names = [n.name for n in ast.walk(ast.parse(raw.decode("utf-8")))
                     if isinstance(n, ast.FunctionDef) and n.name.startswith("test")]
            self.assertEqual(len(names), count)
            total += count
        self.assertEqual(total, 146)
        raw = A.B.read_regular(TOOLS / "tests", "test_audit_fixed99_ffba_manifests.py", FFBA_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), FFBA_AFTER)
        names = [n.name for n in ast.walk(ast.parse(raw.decode("utf-8")))
                 if isinstance(n, ast.FunctionDef) and n.name.startswith("test")]
        self.assertEqual(len(names), 40)

    def test38_complete_dispatch_suffix_inverse_and_python_parse(self):
        raw = A.B.read_regular(TOOLS, "audit_fixed_interval_manifests.py", INTERVAL_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), INTERVAL_AFTER)
        self.assertTrue(raw.endswith(DISPATCH_SUFFIX))
        self.assertEqual(A.B.identity(raw[:-len(DISPATCH_SUFFIX)]), INTERVAL_BEFORE)
        self.assertEqual(raw.count(b"_fixed177_predecessor_inspect = inspect"), 1)
        for name in ("audit_fixed_interval_manifests.py", "audit_fixed177_manifests.py"):
            body = A.B.read_regular(TOOLS, name, 131072)
            compile(ast.parse(body.decode("utf-8")), name, "exec")
        self.assertTrue(callable(G._fixed177_predecessor_inspect))
        self.assertTrue(callable(A.inspect))

    def test39_late_semantic_refusal_emits_no_partial_receipt(self):
        with mock.patch.object(A, "verify_metadata", side_effect=ValueError("Owned late refusal")):
            result, rows = self.call("51b7", public=True)
        self.refused(result, rows)

    def test40_validation_never_executes_network_source_or_object_code(self):
        with mock.patch("subprocess.run", side_effect=AssertionError("No process")), \
             mock.patch("subprocess.Popen", side_effect=AssertionError("No process")), \
             mock.patch("urllib.request.urlopen", side_effect=AssertionError("No network")):
            for prefix in ("f1986", "f198b", "caf2", "51b7"):
                result, rows = self.call(prefix, public=True)
                self.assertEqual(result["status"], "inspected", str(result))
                self.assertFalse(result["source_or_object_execution"])
                self.assertEqual(result["native_invocations"], 0)
                self.assertFalse(result["runtime_authority_granted"])
                self.assertEqual(len(rows), 1)


class TrackingResult(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.started_ids = []
        self.passed_ids = []

    def startTest(self, test):
        self.started_ids.append(test.id())
        super().startTest(test)

    def addSuccess(self, test):
        self.passed_ids.append(test.id())
        super().addSuccess(test)


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed177ManifestTests)
    if len(names) != 40 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty fixed177 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed177ManifestTests)
    expected = [test.id() for test in suite]
    result = unittest.TextTestRunner(verbosity=2, resultclass=TrackingResult).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 40
                and result.started_ids == expected and result.passed_ids == expected
                and not result.failures and not result.errors and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses)
    report = {"schema": "p196.fixed177-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "whole_original_bodies": 11, "automatic_bodies": 6, "automatic_original_roles": 7,
              "nonautomatic_selection_bodies": 5, "native_execution": False,
              "external_payload_acquisition": False, "current_authority": None}
    encoded = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    if len(encoded) > 16 * 1024 * 1024:
        raise ValueError("Finite complete test report exceeded; full stderr remains diagnostic evidence")
    if args.evidence:
        path = Path(args.evidence)
        path.write_bytes(encoded)
        if path.read_bytes() != encoded:
            raise ValueError("Complete test report readback")
    print("FIXED177_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
