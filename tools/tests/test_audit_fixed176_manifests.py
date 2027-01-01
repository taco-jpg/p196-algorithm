"""Forty exact fixed176 historical admission cases; no native or network work."""
import argparse
import ast
import copy
import importlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

TOOLS = Path(__file__).resolve().parents[1]
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import audit_fixed176_manifests as A
import audit_fixed177_manifests as P
import audit_fixed_interval_manifests as G

FIXTURES = None
FIXTURE_PIN = {"bytes":15354,"sha256":"fe3ff43a96300f9f1f52160208e42d3087b3b39b62191290b78cc8dc5108957f","git_blob":"54e0378ac76f644335a75483cab3fb03de78ba95"}
PARENT_BEFORE = {"bytes":41191,"sha256":"7eb5e2484b15dbb74b519d5ef44d01b8200dc564e2326a6dd57226945159567c","git_blob":"e618294ac4bbbadf3a0513793be6bd3ba7d61a6f"}
PARENT_AFTER = {"bytes":41697,"sha256":"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20","git_blob":"61a1ffbab46a347ff6e045416a5759c15de1e17e"}
DISPATCH_SUFFIX = "\n\n# Additive fixed176 historical admission; the complete predecessor remains literal.\n_fixed176_predecessor_inspect = inspect\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    from audit_fixed176_manifests import inspect as inspect_fixed176\n    observed = inspect_fixed176(name, value, rows, root=root, validator_role=validator_role)\n    if observed is not None:\n        return observed\n    return _fixed176_predecessor_inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
UNCHANGED_CONTROLS = {"audit_checkpoints.py":{"bytes":247013,"sha256":"fc71946a09e05cea43683ab09796459c3e14ccf950f191123f224ad8e38e0bbf","git_blob":"2d65a9ff4c05ac44d7f832d302ba65ff9cbf7d77"},"audit_fixed_interval_manifests.py":{"bytes":106205,"sha256":"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3","git_blob":"c3e41c58c57ec13cbf34a8979dd3a44bde50443d"}}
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
    },
    "fixed177_manifest_bindings.json": {
        "bytes": 309938,
        "sha256": "9cd4e72b3c0a4fa702e337ed138d4018636bd69029d42006e96e26cafc15d616",
        "git_blob": "bc91cee61aa9309b6647ba64708ac7925a784b93"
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
    ],
    [
        "test_audit_fixed99_ffba_manifests.py",
        {
            "bytes": 38397,
            "sha256": "7d983410172527fe8124a64aa365265c6d9ce0d226dd1865095721b35c1fa202",
            "git_blob": "ceb3e5072b03886721aa636c5c333024559741e7"
        },
        40
    ],
    [
        "test_audit_fixed177_manifests.py",
        {
            "bytes": 34036,
            "sha256": "39b6391051b360a3803c52fdefbe2d83dd5c046b1ca9bdc25481dd80b7337853",
            "git_blob": "69bf1d2462e229cbd76317e8cedfaf1aeb4fd506"
        },
        40
    ]
]
_UNSET = object()

class Fixed176ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        cls.records = {row["identity"]["git_blob"]: row
                       for row in document["manifests"] + document["nonautomatic"] + document["local_dependencies"]}
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            raw = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.F.equal(A.B.identity(raw), FIXTURE_PIN):
                raise ValueError("Complete fixed176 fixture index changed")
            value = A.F.strict(raw)
            if value["schema"] != "p196.fixed176.exact-fixtures.v1" or len(value["files"]) != 23:
                raise ValueError("Exact twenty-three original fixture bodies")
            for row in value["files"]:
                pin = A.exact_pin(row["identity"])
                raw = A.B.read_regular(index.parent, row["file"], pin["bytes"])
                if not A.F.equal(A.B.identity(raw), pin):
                    raise ValueError("Complete fixed176 fixture changed")
                if pin["git_blob"] in cls.raw:
                    raise ValueError("Duplicate fixture")
                cls.raw[pin["git_blob"]] = raw
        else:
            for blob, row in cls.records.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.records) or sum(map(len, cls.raw.values())) != 4236874:
            raise ValueError("Complete fixed176 fixture domain and byte count")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Historical fixture byte identity")
            A.F.strict(raw)

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed176-test-")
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
        for dep in binding["links"]:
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
        self.assertIs(result["native_acceptance"], False)
        self.assertIs(result["runtime_authority_granted"], False)
        self.assertIs(result["current_origin_profile_admitted"], False)
        self.assertEqual(result["native_invocations"], 0)

    def semantic_inputs(self, prefix):
        binding = copy.deepcopy(self.binding(prefix))
        name = self.install(prefix)
        dependencies, raws, receipts = A.local_dependencies(
            self.root, name, binding["original_roles"][0], binding, self.table)
        self.assertEqual(len(receipts), len(binding["links"]))
        return self.value(prefix), binding, dependencies, raws

    def assert_semantic_refusal(self, prefix, method, mutate):
        value, binding, dependencies, raws = self.semantic_inputs(prefix)
        mutate(value, binding, dependencies)
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            getattr(A, method)(value, binding, dependencies)

    def test01_exact_fifteen_bodies_nineteen_roles_and_eight_local_dependencies(self):
        self.assertEqual(len(A.EXPECTED), 15)
        self.assertEqual(len(A.ROLE_BODIES), 19)
        self.assertEqual(sum(len(row["original_roles"]) for row in A.EXPECTED.values()), 19)
        self.assertEqual(len(A.NONAUTOMATIC), 8)
        self.assertEqual(len(self.table), 23)
        self.assertFalse(set(A.EXPECTED).intersection(A.NONAUTOMATIC))
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE, A.MAX_NODES, A.MAX_DEPTH),
                         (1270677, 540582, 200000, 64))
        self.assertEqual(sum(map(len, self.raw.values())), 4236874)

    def test02_all_fifteen_current_paths_pass_public_dispatch_without_native_credit(self):
        for blob, expected in A.EXPECTED.items():
            with self.subTest(blob=blob):
                result, rows = self.call(blob, public=True)
                self.assertEqual(result["status"], "inspected", str(result))
                self.assertEqual(result["original_manifest_identity"], expected["identity"])
                self.assertIs(result["current_payload_authenticated"], True)
                self.assertIs(result["historical_source_view"], False)
                self.assertEqual(result["recorded_manifest_status"], expected["recorded_status"])
                self.assertEqual(len(rows), 1)
                for field in ("current_compilation_claimed", "native_acceptance", "proof_promotion",
                              "runtime_authority_granted", "source_or_object_execution",
                              "external_payloads_rehashed", "current_origin_profile_admitted"):
                    self.assertIs(result[field], False)
                self.assertEqual(result["current_official_replay_credit"], 0)
                self.assertEqual(result["native_invocations"], 0)

    def test03_all_nineteen_original_role_views_retain_exact_local_dependencies(self):
        total = 0
        for blob, binding in A.EXPECTED.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True, public=True)
                    self.assertEqual(result["status"], "inspected", str(result))
                    self.assertIs(result["historical_source_view"], True)
                    self.assertIs(result["current_payload_authenticated"], False)
                    self.assertEqual(result["original_validator_path"], role)
                    self.assertEqual(len(result["local_dependency_receipts"]),
                                     len(self.binding(blob)["links"]))
                    self.assertEqual(len(rows), 1)
                    total += 1
        self.assertEqual(total, 19)

    def test04_nonautomatic_selection_and_local_dependency_bodies_gain_no_manifest_role(self):
        for blob, binding in A.NONAUTOMATIC.items():
            for name in [binding["canonical_path"]] + binding["original_roles"]:
                rows = []
                self.assertIsNone(A.inspect(name, self.value(blob), rows, root=self.root,
                                            validator_role=binding["original_roles"][0]))
                self.assertEqual(rows, [])
        self.assertEqual(sum(len(row["original_roles"]) for row in A.NONAUTOMATIC.values()), 11)

    def test05_canonical_path_requires_its_exact_original_manifest_role(self):
        for role in (None, "", "research/unknown/MANIFEST.json", True, 1):
            with self.subTest(role=role):
                name = self.install("60e7")
                rows = []
                result = A.inspect(name, self.value("60e7"), rows, root=self.root, validator_role=role)
                self.refused(result, rows)

    def test06_wrong_role_and_lookalike_current_destination_refuse(self):
        name = self.install("60e7")
        wrong_role = self.binding("3cdd")["original_roles"][0]
        rows = []
        self.refused(A.inspect(name, self.value("60e7"), rows, root=self.root,
                               validator_role=wrong_role), rows)
        result, rows = self.call("60e7", name="research/other/MANIFEST.json")
        self.refused(result, rows)

    def test07_raw_byte_changes_missing_files_and_symlink_payloads_refuse(self):
        blob = self.blob("60e7")
        for raw in (self.raw[blob] + b" ", self.raw[blob][:-1], self.raw[blob].replace(b"1200", b"1201", 1)):
            with self.subTest(length=len(raw)):
                self.refused(*self.call(blob, raw=raw))
        name = self.install(blob)
        path = self.root / name
        path.unlink()
        self.refused(*self.call(blob, installed=True))
        target = self.write("same-body.json", self.raw[blob])
        path.symlink_to(target)
        self.refused(*self.call(blob, installed=True))

    def test08_typed_parsed_join_rejects_bool_float_and_nan_but_accepts_key_order(self):
        for bad in (True, 1.0, float("nan")):
            value = self.value("60e7")
            value["limits"]["jobs"] = bad
            self.refused(*self.call("60e7", value=value))
        value = self.value("60e7")
        value["limits"] = dict(reversed(list(value["limits"].items())))
        value = dict(reversed(list(value.items())))
        result, rows = self.call("60e7", value=value)
        self.assertEqual(result["status"], "inspected", str(result))
        self.assertEqual(len(rows), 1)

    def test09_strict_json_duplicate_keys_nonfinite_and_body_bound_refuse(self):
        for raw in (b'{"schema":1,"schema":2}', b'{"x":NaN}', b'{"x":Infinity}'):
            with self.assertRaises(ValueError):
                A.F.strict(raw)
        self.write("large.json", b"123456789")
        with self.assertRaises(ValueError):
            A.B.read_regular(self.root, "large.json", 8)
        for bad in (True, 1.0, -1, A.MAX_BODY + 1):
            pin = dict(self.binding("60e7")["identity"], bytes=bad)
            with self.assertRaises(ValueError):
                A.exact_pin(pin)

    def test10_missing_changed_or_swapped_local_dependency_refuses(self):
        for fault in ("missing", "changed", "swapped"):
            name = self.install("60e7")
            dep = self.binding("60e7")["links"][0]
            path = self.root / dep["canonical_path"]
            if fault == "missing":
                path.unlink()
            elif fault == "changed":
                path.write_bytes(path.read_bytes() + b" ")
            else:
                path.write_bytes(self.raw[self.blob("f29ac")])
            self.refused(*self.call("60e7", installed=True))

    def test11_wrong_original_dependency_context_refuses(self):
        binding = self.binding("60e7")
        role = binding["original_roles"][0]
        name = self.install("60e7", source_view=True, role=role)
        path = self.root / binding["links"][0]["original_paths"][role]
        raw = path.read_bytes()
        path.unlink()
        self.write(binding["links"][0]["canonical_path"], raw)
        self.refused(*self.call("60e7", source_view=True, role=role, installed=True))

    def test12_exact_table_rejects_extra_role_payload_path_and_typed_count(self):
        original = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        mutations = [
            lambda x: x["manifests"][0]["original_roles"].append("research/new/MANIFEST.json"),
            lambda x: x["manifests"][0].update(canonical_path="research/other/MANIFEST.json"),
            lambda x: x["manifests"][0]["identity"].update(git_blob="0" * 40),
            lambda x: x["selection"].update(automatic_bodies=True),
            lambda x: x["selection"].update(automatic_bodies=15.0),
            lambda x: x["manifests"].append(copy.deepcopy(x["manifests"][0])),
        ]
        for mutate in mutations:
            value = copy.deepcopy(original)
            mutate(value)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                A.validate_table(value)

    def test13_whole_dependency_and_sidecar_readbacks_are_mandatory(self):
        saved = A._TABLE
        original_read = A.B.read_regular
        try:
            for target in list(A.DEPENDENCIES) + [A.DATA_FILE]:
                A._TABLE = None
                def read(root, name, limit, selected=target):
                    raw = original_read(root, name, limit)
                    return raw + b" " if name == selected else raw
                with mock.patch.object(A.B, "read_regular", side_effect=read):
                    with self.assertRaises(ValueError):
                        A.bindings()
        finally:
            A._TABLE = saved

    def test14_all_complete_top_level_fields_remain_bound(self):
        for prefix in ("60e7", "38fea", "aceb", "b2b72", "1f995", "f677"):
            value = self.value(prefix)
            value["unselected_new_claim"] = True
            with self.assertRaises(ValueError):
                A.compare_record(value, self.binding(prefix))
            value = self.value(prefix)
            key = next(key for key in value if key not in ("schema", "status"))
            value[key] = None
            with self.assertRaises((ValueError, KeyError, TypeError)):
                A.compare_record(value, self.binding(prefix))

    def test15_guard_controls_keep_disabled_status_limits_and_original_checker_scope(self):
        for prefix in ("60e7", "3cdd", "0e174"):
            value, binding, dependencies, _ = self.semantic_inputs(prefix)
            result = A.verify_guard_control(value, binding, dependencies)
            self.assertIs(result["recorded_separate_official_checker"], False)
            self.assertEqual(result["historical_planned_sources"], 17 if prefix == "0e174" else 14)
        mutations = [
            lambda v, b, d: v.update(separate_official_object_checker=True),
            lambda v, b, d: v.update(automatic_retry_allowed=True),
            lambda v, b, d: d["selection"].update(status="PASS"),
            lambda v, b, d: v["limits"].update(jobs=True),
            lambda v, b, d: v["limits"].update(timeout_seconds=1201),
        ]
        for mutate in mutations:
            self.assert_semantic_refusal("60e7", "verify_guard_control", mutate)

    def test16_guard_source_indices_imports_and_type_driver_links_refuse_drift(self):
        mutations = [
            lambda v, b, d: v["build_order"][0].update(index=True),
            lambda v, b, d: v["build_order"][0].update(new_subject_index=0.0),
            lambda v, b, d: v["build_order"][0].update(status="PASS"),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(audits=[]),
            lambda v, b, d: v["build_order"][0].update(relative_source="different.lean"),
        ]
        for mutate in mutations:
            self.assert_semantic_refusal("60e7", "verify_guard_control", mutate)

    def test17_guard_count_arithmetic_and_zero_claims_are_independently_checked(self):
        value, binding, dependencies, _ = self.semantic_inputs("60e7")
        value["counts"]["source_bytes"] += 1
        binding["constraints"]["counts"]["source_bytes"] += 1
        dependencies["selection"]["counts"]["source_bytes"] += 1
        with self.assertRaises(ValueError):
            A.verify_guard_control(value, binding, dependencies)
        for bad in (True, 0.0, 1):
            with self.assertRaises(ValueError):
                P.required_zero({"calls": bad}, ("calls",), "Typed original zero")

    def test18_cache_keeps_copied_partitions_and_recorded_original_fresh_objects_separate(self):
        for prefix, count, copied in (("38fea", 2, 47), ("c254", 1, 49), ("90d18", 4, 50)):
            value, binding, dependencies, _ = self.semantic_inputs(prefix)
            result = A.verify_guard_cache(value, binding, dependencies)
            self.assertEqual(result["historical_copied_objects"], copied)
            self.assertEqual(result["historical_recorded_new_guard_objects"], count)
            self.assertEqual(result["historical_fresh_object_records"], value["verified_new_guard_objects"])
            self.assertIs(result["fresh_object_records_are_original_claims_only"], True)
            self.assertIs(result["original_outcomes_require_separate_adoption_records"], True)

    def test19_recorded_fresh_objects_require_their_exact_original_source_indices(self):
        for fault in ("bool-index", "duplicate-index", "source", "origin"):
            value, binding, dependencies, _ = self.semantic_inputs("90d18")
            fresh = value["verified_new_guard_objects"]
            if fault == "bool-index":
                fresh[0]["fresh"]["index"] = False
            elif fault == "duplicate-index":
                fresh[1]["fresh"]["index"] = fresh[0]["fresh"]["index"]
            elif fault == "source":
                fresh[0]["fresh"]["source"] = copy.deepcopy(fresh[1]["fresh"]["source"])
            else:
                fresh[0]["fresh"]["origin"] = "CURRENT_NATIVE_PASS"
            binding["constraints"]["recorded_fresh_objects"] = copy.deepcopy(fresh)
            with self.assertRaises(ValueError):
                A.verify_guard_cache(value, binding, dependencies)

    def test20_copied_cache_counts_and_no_new_calls_keep_strict_types(self):
        mutations = [
            lambda v, b, d: v.update(dependency_compiler_invocations=True),
            lambda v, b, d: v.update(saved_git_objects_copied=0),
            lambda v, b, d: v["restored_rows"][0].update(provider_compiler_invocations=1),
            lambda v, b, d: v["restored_rows"][0].update(original_qualification_scope_unchanged=False),
        ]
        for mutate in mutations:
            self.assert_semantic_refusal("38fea", "verify_guard_cache", mutate)

    def test21_copied_carrier_links_and_route_names_are_exact(self):
        mutations = [
            lambda v, b, d: v["restored_rows"][0]["retained_carrier"].update(module="P196.Other"),
            lambda v, b, d: v["restored_rows"][0]["retained_carrier"].update(route="DOWNLOAD_ANY"),
            lambda v, b, d: v["restored_rows"][0]["original_qualification_locator"].update(path=[True]),
        ]
        for mutate in mutations:
            self.assert_semantic_refusal("38fea", "verify_guard_cache", mutate)

    def test22_ffba_prepared_frozen_and_continuation_statuses_remain_distinct(self):
        statuses = set()
        for prefix in ("1f995", "4a804", "5fbd6", "66a2", "b1c2", "d125", "f677"):
            value, binding, dependencies, _ = self.semantic_inputs(prefix)
            result = A.verify_ffba(value, binding, dependencies)
            self.assertEqual(result["historical_manifest_status"], value["status"])
            self.assertEqual(result["historical_planned_sources"], 1 if prefix in ("d125", "f677") else 5)
            self.assertIs(result["current_continuation_authority"], False)
            statuses.add(value["status"])
        self.assertEqual(len(statuses), 4)

    def test23_ffba_pin_only_and_named_selection_joins_refuse_source_or_audit_drift(self):
        mutations = [
            lambda v, b, d: v["source_selection"]["source_order"].reverse(),
            lambda v, b, d: v["source_selection"]["inline_audit_vector"].__setitem__(0, 999),
            lambda v, b, d: d["source-selection"]["ordered_sources"][0]["source"].update(git_blob="0" * 40),
            lambda v, b, d: d["source-selection"].update(activation=True),
        ]
        for mutate in mutations:
            self.assert_semantic_refusal("1f995", "verify_ffba", mutate)
        value, binding, dependencies, _ = self.semantic_inputs("66a2")
        value["source_selection"]["source_order"][0]["imports"].append("P196.Other")
        with self.assertRaises(ValueError):
            A.verify_ffba(value, binding, dependencies)

    def test24_planned_selected_parent_requires_exact_earlier_source_and_full_pass_condition(self):
        for fault in ("status", "backedge", "source"):
            value, binding, dependencies, _ = self.semantic_inputs("66a2")
            edge = value["source_selection"]["selected_target_dependencies"][0]
            if fault == "status":
                edge["required_status"] = "PASS"
            elif fault == "backedge":
                edge["provider_target"] = edge["consumer_target"]
            else:
                edge["source"] = copy.deepcopy(value["source_selection"]["source_order"][2]["source"])
            dependencies["source-selection"]["source_dependency_edges"] = copy.deepcopy(
                value["source_selection"]["selected_target_dependencies"])
            with self.assertRaises(ValueError):
                A.verify_ffba(value, binding, dependencies)

    def test25_continuation_preserves_unentered_original_and_full_binding_bytes(self):
        value, binding, dependencies, _ = self.semantic_inputs("d125")
        A.verify_continuation(value, value["source_selection"]["source_order"])
        mutations = [
            lambda v: v["zero_entry_continuation_policy"].update(recursive_continuation=True),
            lambda v: v["zero_entry_continuation_policy"].update(old_run_retry=True),
            lambda v: v["zero_entry_continuation_policy"]["source_contracts"][0].update(original_native_entries=1),
            lambda v: v["zero_entry_continuation_policy"]["source_contracts"][0]["Root_adoption_outcome"].update(status="PASS"),
            lambda v: v["zero_entry_continuation_policy"]["source_contracts"][0].update(original_binding_full_utf8="{}\n"),
        ]
        for mutate in mutations:
            changed = copy.deepcopy(value)
            mutate(changed)
            with self.assertRaises(ValueError):
                A.verify_continuation(changed, changed["source_selection"]["source_order"])

    def test26_original_request_resource_and_metadata_bounds_are_not_relaxed(self):
        mutations = [
            lambda v, b, d: v["read_only_route"].update(request_hard_cap=751),
            lambda v, b, d: v["read_only_route"].update(standard_token_only=False),
            lambda v, b, d: v["limits"].update(threads=True),
            lambda v, b, d: v["provider_policy"].update(accepted_source_replays=1),
            lambda v, b, d: v["preparation"].update(source_entries=1),
        ]
        for mutate in mutations:
            self.assert_semantic_refusal("1f995", "verify_ffba", mutate)
        nested = None
        for _ in range(66):
            nested = [nested]
        for value in (nested, [None] * 200001, {"x": float("inf")}):
            with self.assertRaises(ValueError):
                A.encoding_census(value)

    def test27_guard31_manifest_and_selection_reconstruct_complete_intermediate_bytes(self):
        for prefix in ("aceb", "8924"):
            envelope = self.value(prefix)
            before_raw = self.raw[envelope["before"]["git_blob"]]
            before = A.F.strict(before_raw)
            after = A.apply_guard31(before, envelope)
            self.assertEqual(A.B.identity(A.json_bytes(after)), envelope["after"])
            self.assertEqual(A.json_bytes(A.apply_guard31(after, envelope, True)), before_raw)
            final = self.binding("3cdd" if prefix == "aceb" else "f29ac")["identity"]
            self.assertNotEqual(envelope["after"], final)
        result, rows = self.call("aceb")
        self.assertEqual(result["status"], "inspected", str(result))
        self.assertIs(result["intermediate_guard31_afterimage_not_final_control"], True)
        self.assertEqual(len(rows), 1)

    def test28_guard31_wrong_preimage_duplicate_overlap_and_typed_paths_refuse(self):
        original = self.value("aceb")
        before = A.F.strict(self.raw[original["before"]["git_blob"]])
        variants = []
        changed = copy.deepcopy(original)
        changed["edits"][0]["before"] = {"present": False}
        variants.append(changed)
        changed = copy.deepcopy(original)
        changed["edits"].append(copy.deepcopy(changed["edits"][0]))
        variants.append(changed)
        changed = copy.deepcopy(original)
        changed["edits"][0]["path"].append(True)
        variants.append(changed)
        for envelope in variants:
            with self.assertRaises(ValueError):
                A.apply_guard31(before, envelope)
        envelope = {"schema": original["schema"], "coordinate_system": original["coordinate_system"],
                    "forward_reverse_byte_exact": True, "key_order_regions": [], "edits": [
                        {"path": ["a"], "before": {"present": True, "value": {"b": 1}},
                         "after": {"present": True, "value": {"b": 2}}},
                        {"path": ["a", "b"], "before": {"present": True, "value": 1},
                         "after": {"present": True, "value": 2}}]}
        with self.assertRaises(ValueError):
            A.apply_guard31({"a": {"b": 1}}, envelope)

    def test29_guard31_source_and_target_object_orders_are_mandatory(self):
        original = self.value("aceb")
        before = A.F.strict(self.raw[original["before"]["git_blob"]])
        for fault in ("source-order", "target-domain", "duplicate-region"):
            envelope = copy.deepcopy(original)
            if fault == "source-order":
                envelope["key_order_regions"][0]["before"].reverse()
            elif fault == "target-domain":
                envelope["key_order_regions"][0]["after"].append("invented")
            else:
                envelope["key_order_regions"].append(copy.deepcopy(envelope["key_order_regions"][0]))
            with self.assertRaises(ValueError):
                A.apply_guard31(before, envelope)

    def test30_guard32_both_complete_structured_inverses_match_retained_endpoints(self):
        for prefix in ("b2b72", "f2d8"):
            envelope = self.value(prefix)
            before_raw = self.raw[envelope["before"]["git_blob"]]
            after_raw = self.raw[envelope["after"]["git_blob"]]
            before = A.F.strict(before_raw)
            after = A.apply_guard32(before, envelope["patch"])
            self.assertEqual(A.json_bytes(after), after_raw)
            self.assertEqual(A.json_bytes(A.apply_guard32(after, envelope["patch"], True)), before_raw)
        result, rows = self.call("b2b72")
        self.assertEqual(result["status"], "inspected", str(result))
        self.assertIs(result["complete_original_data_inverse"], True)
        self.assertIs(result["data_codec_executed"], False)
        self.assertEqual(len(rows), 1)

    def test31_guard32_object_domains_values_and_order_refuse_unbound_changes(self):
        before = {"a": 1, "b": 2}
        patch = {"op": "object", "before_keys": ["a", "b"], "after_keys": ["b", "c"],
                 "fields": {"a": {"op": "removed", "value": 1},
                            "b": {"op": "replace", "before": 2, "after": 3},
                            "c": {"op": "added", "value": 4}}}
        after = A.apply_guard32(before, patch)
        self.assertEqual(list(after), ["b", "c"])
        self.assertEqual(after, {"b": 3, "c": 4})
        self.assertEqual(A.apply_guard32(after, patch, True), before)
        mutations = [
            lambda p: p["before_keys"].reverse(),
            lambda p: p["fields"].update(unselected=None),
            lambda p: p["fields"]["a"].update(value=True),
            lambda p: p["fields"]["b"].update(op="unknown"),
            lambda p: p["after_keys"].append("c"),
        ]
        for mutate in mutations:
            bad = copy.deepcopy(patch)
            mutate(bad)
            with self.assertRaises((ValueError, TypeError, AttributeError)):
                A.apply_guard32(before, bad)

    def test32_guard32_array_cover_order_and_strict_indices_have_full_inverse(self):
        before = ["x", "y"]
        patch = {"op": "array", "before_length": 2, "after_length": 2,
                 "items": [{"from": 1, "change": {"op": "replace", "before": "y", "after": "Y"}},
                           {"added": "z"}], "removed": [{"index": 0, "value": "x"}]}
        after = A.apply_guard32(before, patch)
        self.assertEqual(after, ["Y", "z"])
        self.assertEqual(A.apply_guard32(after, patch, True), before)
        mutations = [
            lambda p: p["items"][0].update({"from": True}),
            lambda p: p["items"][0].update({"from": 1.0}),
            lambda p: p["items"][0].update({"from": 0}),
            lambda p: p.update(removed=[]),
            lambda p: p["removed"][0].update(value="wrong"),
            lambda p: p.update(before_length=True),
            lambda p: p.update(op="unselected"),
        ]
        for mutate in mutations:
            bad = copy.deepcopy(patch)
            mutate(bad)
            with self.assertRaises((ValueError, TypeError)):
                A.apply_guard32(before, bad)
        with self.assertRaises(ValueError):
            A.apply_guard32(["Y", "wrong"], patch, True)

    def test33_structured_patch_field_names_are_not_mistaken_for_literal_identities(self):
        value = self.value("b2b72")
        with self.assertRaises(ValueError):
            A.F.scan(value)
        census = A.typed_census(value)
        self.assertEqual(census, self.binding("b2b72")["metadata_census"])
        before = A.F.strict(self.raw[value["before"]["git_blob"]])
        A.F.scan(A.apply_guard32(before, value["patch"]))
        wrong_schema = copy.deepcopy(value)
        wrong_schema["schema"] = "UNSELECTED_STRUCTURED_SCHEMA"
        with self.assertRaises(ValueError):
            A.typed_census(wrong_schema)
        changed = copy.deepcopy(value)
        changed["codec"]["bytes"] = True
        with self.assertRaises(ValueError):
            A.typed_census(changed)

    def test34_inverse_endpoint_codec_status_and_whole_byte_claims_refuse_drift(self):
        value, binding, dependencies, raws = self.semantic_inputs("b2b72")
        mutations = [
            lambda v: v.update(status="PASS"),
            lambda v: v["codec"].update(git_blob="0" * 40),
            lambda v: v["before"].update(bytes=True),
            lambda v: v["after"].update(sha256="0" * 64),
            lambda v: v.update(forward_reverse_byte_exact=False),
        ]
        for mutate in mutations:
            changed = copy.deepcopy(value)
            mutate(changed)
            with self.assertRaises(ValueError):
                A.verify_inverse(changed, binding, dependencies, raws)
        wrong = dict(raws, before=raws["before"] + b" ")
        with self.assertRaises(ValueError):
            A.verify_inverse(value, binding, dependencies, wrong)

    def test35_validation_never_executes_network_source_object_or_data_codec(self):
        with mock.patch("subprocess.run", side_effect=AssertionError("No process")), \
             mock.patch("subprocess.Popen", side_effect=AssertionError("No process")), \
             mock.patch("urllib.request.urlopen", side_effect=AssertionError("No network")):
            for prefix in ("60e7", "38fea", "aceb", "b2b72", "1f995", "d125"):
                result, rows = self.call(prefix, public=True)
                self.assertEqual(result["status"], "inspected", str(result))
                self.assertIs(result["source_or_object_execution"], False)
                self.assertEqual(result["native_invocations"], 0)
                self.assertIs(result["runtime_authority_granted"], False)
                self.assertEqual(len(rows), 1)

    def test36_late_refusal_never_emits_partial_verified_rows(self):
        with mock.patch.object(A, "verify_metadata", side_effect=ValueError("Owned late refusal")):
            self.refused(*self.call("60e7", public=True))
        with mock.patch.object(A, "local_dependencies", side_effect=OSError("Owned dependency refusal")):
            self.refused(*self.call("60e7", public=True))

    def test37_six_prior_tables_and_all_226_old_methods_remain_byte_literal(self):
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
        self.assertEqual(total, 226)
        for name, pin in UNCHANGED_CONTROLS.items():
            self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, name, pin["bytes"])), pin)

    def test38_parent_hook_has_complete_inverse_and_all_sources_parse_import(self):
        raw = A.B.read_regular(TOOLS, "audit_fixed177_manifests.py", PARENT_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), PARENT_AFTER)
        self.assertTrue(raw.endswith(DISPATCH_SUFFIX))
        self.assertEqual(A.B.identity(raw[:-len(DISPATCH_SUFFIX)]), PARENT_BEFORE)
        self.assertEqual(raw.count(b"_fixed176_predecessor_inspect = inspect"), 1)
        for name in ("audit_checkpoints.py", "audit_fixed_interval_manifests.py",
                     "audit_fixed177_manifests.py", "audit_fixed176_manifests.py"):
            body = A.B.read_regular(TOOLS, name, 300000)
            compile(ast.parse(body.decode("utf-8")), name, "exec")
            self.assertIsNotNone(importlib.import_module(name[:-3]))
        self.assertTrue(callable(P._fixed176_predecessor_inspect))
        self.assertTrue(callable(P.inspect))
        self.assertTrue(callable(G.inspect))

    def test39_io_errors_and_unsafe_paths_fail_closed_without_partial_receipt(self):
        self.install("60e7")
        for error in (PermissionError("owned EACCES"), OSError("owned EIO")):
            with mock.patch.object(A.B, "read_regular", side_effect=error):
                self.refused(*self.call("60e7", installed=True))
        role = self.binding("60e7")["original_roles"][0]
        for name in ("../MANIFEST.json", "/MANIFEST.json", "a\\MANIFEST.json", "./MANIFEST.json"):
            rows = []
            result = A.inspect(name, self.value("60e7"), rows, root=self.root, validator_role=role)
            self.refused(result, rows)

    def test40_unrelated_inputs_delegate_to_literal_parent_without_new_admission(self):
        value = {"schema": "UNRELATED_HISTORICAL_SCHEMA", "status": "OPEN"}
        marker = {"owned": "literal-parent-result"}
        rows = []
        with mock.patch.object(P, "_fixed176_predecessor_inspect", return_value=marker) as prior:
            result = P.inspect("research/other/MANIFEST.json", value, rows, root=self.root,
                               validator_role="research/other/MANIFEST.json")
            self.assertIs(result, marker)
            prior.assert_called_once_with("research/other/MANIFEST.json", value, rows, root=self.root,
                                          validator_role="research/other/MANIFEST.json")
        self.assertEqual(rows, [])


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
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed176ManifestTests)
    if len(names) != 40 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty fixed176 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed176ManifestTests)
    expected = [test.id() for test in suite]
    result = unittest.TextTestRunner(verbosity=2, resultclass=TrackingResult).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 40
                and result.started_ids == expected and result.passed_ids == expected
                and not result.failures and not result.errors and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses)
    report = {"schema": "p196.fixed176-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "whole_original_bodies": 23, "whole_original_bytes": 4236874,
              "automatic_bodies": 15, "automatic_original_roles": 19,
              "nonautomatic_selection_bodies": 5, "local_selection_dependencies": 3, "native_execution": False,
              "external_payload_acquisition": False, "current_authority": None}
    encoded = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    if len(encoded) > 16 * 1024 * 1024:
        raise ValueError("Finite complete test report exceeded; full stderr remains diagnostic evidence")
    if args.evidence:
        path = Path(args.evidence)
        path.write_bytes(encoded)
        if path.read_bytes() != encoded:
            raise ValueError("Complete test report readback")
    print("FIXED176_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
