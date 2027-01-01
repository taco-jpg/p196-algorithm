"""Forty-eight exact fixed210 historical admission cases; no native or network work."""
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
import audit_fixed210_manifests as A
import audit_fixed176_manifests as P
import audit_fixed_interval_manifests as G

FIXTURES = None
FIXTURE_PIN = json.loads("{\"bytes\":20178,\"sha256\":\"1f8a96977f5dccd1d3436a335476983c9a94ce2ef2dfe4abdc6b88a89e3daba5\",\"git_blob\":\"c77f5973d8378f50c00b64ff1ff266aa146db1ad\"}")
PARENT_BEFORE = json.loads("{\"bytes\":71698,\"sha256\":\"536c9af427363b65d904b30deb2d6c729c129f5b7e3ce96e2c740431933512f0\",\"git_blob\":\"cd71d1b5e43572bb8755d50259158d8d71e3b8ab\"}")
PARENT_AFTER = json.loads("{\"bytes\":72129,\"sha256\":\"b86bbb2b44740e4e1ca0f06a6f420997ff6f528bd97ea5d03358c377ea3aa24a\",\"git_blob\":\"9fb2b80c39ca015240b746fb02e3ce70eade1b7e\"}")
DISPATCH_SUFFIX = "\n\n# The complete fixed176 inspector above remains literal.\n_fixed176_inspect = inspect\n\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    result = _fixed176_inspect(name, value, rows, root=root, validator_role=validator_role)\n    if result is not None:\n        return result\n    import audit_fixed210_manifests as extension\n    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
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
EXTRA_OLD_TABLES = json.loads("{\"fixed176_manifest_bindings.json\":{\"bytes\":385770,\"sha256\":\"dd0506f68398f2e68bc82cf354b2e722f027c3c83d4c234dd5e6fc758c52d706\",\"git_blob\":\"e560f87e22c27d9e25209beb4cac10012282de22\"}}")
EXTRA_OLD_TESTS = json.loads("[[\"test_audit_fixed176_manifests.py\",{\"bytes\":43908,\"sha256\":\"6b913a05f3c2c74f70be3b13316e0fb134429cb9569e9176cec286caadc2972d\",\"git_blob\":\"643f0646042b7b45350072ee589d0491b932d11d\"},40]]")
UNCHANGED_CONTROLS = json.loads("{\"audit_checkpoints.py\":{\"bytes\":247013,\"sha256\":\"fc71946a09e05cea43683ab09796459c3e14ccf950f191123f224ad8e38e0bbf\",\"git_blob\":\"2d65a9ff4c05ac44d7f832d302ba65ff9cbf7d77\"},\"audit_fixed_interval_manifests.py\":{\"bytes\":106205,\"sha256\":\"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3\",\"git_blob\":\"c3e41c58c57ec13cbf34a8979dd3a44bde50443d\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"}}")
OLD_TABLES.update(EXTRA_OLD_TABLES)
OLD_TESTS += EXTRA_OLD_TESTS
_UNSET = object()


class Fixed210ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        cls.document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        cls.records = {row["identity"]["git_blob"]: row
                       for row in cls.document["manifests"] + cls.document["dependencies"]}
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            raw = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.F.equal(A.B.identity(raw), FIXTURE_PIN):
                raise ValueError("Complete fixed210 fixture index changed")
            value = A.F.strict(raw)
            if value["schema"] != "p196.fixed210.exact-fixtures.v1" or len(value["files"]) != 47:
                raise ValueError("Exact forty-seven original fixture bodies")
            for row in value["files"]:
                pin = A.exact_pin(row["identity"])
                raw = A.B.read_regular(index.parent, row["file"], pin["bytes"])
                if not A.F.equal(A.B.identity(raw), pin) or pin["git_blob"] in cls.raw:
                    raise ValueError("Changed or duplicate whole fixed210 fixture")
                cls.raw[pin["git_blob"]] = raw
        else:
            for blob, row in cls.records.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.records) or sum(map(len, cls.raw.values())) != 21461913:
            raise ValueError("Complete fixed210 fixture domain and byte count")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Historical fixture byte identity")
            A.F.strict(raw)

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed210-test-")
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
        selected = name or (role if source_view else binding["canonical_path"])
        self.write(selected, self.raw[blob] if raw is None else raw)
        for dep in binding["links"]:
            path = dep["original_paths"][role] if source_view else dep["canonical_path"]
            self.write(path, self.raw[dep["identity"]["git_blob"]])
        return selected

    def call(self, prefix, *, role=_UNSET, source_view=False, name=None,
             value=None, raw=None, installed=False, public=False):
        binding = self.binding(prefix)
        actual_role = binding["original_roles"][0] if role is _UNSET else role
        selected = name or (actual_role if source_view else binding["canonical_path"])
        if not installed:
            self.install(prefix, role=actual_role or binding["original_roles"][0],
                         source_view=source_view, name=selected, raw=raw)
        rows = []
        result = (G.inspect if public else A.inspect)(
            selected, self.value(prefix) if value is None else value, rows,
            root=self.root, validator_role=actual_role)
        return result, rows

    def refused(self, result, rows):
        self.assertEqual(result["status"], "needs-schema-review", str(result))
        self.assertEqual(rows, [])
        self.assertIs(result["native_acceptance"], False)
        self.assertIs(result["runtime_authority_granted"], False)
        self.assertIs(result["current_origin_profile_admitted"], False)
        self.assertEqual(result["native_invocations"], 0)

    def accepted(self, result, rows):
        self.assertEqual(result["status"], "inspected", str(result))
        self.assertEqual(len(rows), 1)
        for key in ("current_compilation_claimed", "native_acceptance", "proof_promotion",
                    "runtime_authority_granted", "source_or_object_execution",
                    "external_payloads_rehashed", "current_origin_profile_admitted"):
            self.assertIs(result[key], False)
        self.assertEqual(result["current_official_replay_credit"], 0)
        self.assertEqual(result["native_invocations"], 0)

    def semantic_inputs(self, prefix):
        binding = copy.deepcopy(self.binding(prefix))
        name = self.install(prefix)
        value = self.value(prefix)
        dependencies, raws, receipts = A.local_dependencies(
            self.root, name, binding["original_roles"][0], binding, self.table, value)
        self.assertEqual(len(receipts), len(binding["links"]))
        return value, binding, dependencies, raws

    def semantic_call(self, method, value, binding, dependencies, raws):
        if method == "verify_inverse":
            return A.verify_inverse(value, binding, dependencies, raws)
        if method == "verify_native_provider":
            return A.verify_native_provider(value, binding)
        return getattr(A, method)(value, binding, dependencies)

    def semantic_refusal(self, prefix, method, mutate):
        value, binding, dependencies, raws = self.semantic_inputs(prefix)
        mutate(value, binding, dependencies, raws)
        with self.assertRaises((ValueError, KeyError, TypeError, IndexError, AttributeError)):
            self.semantic_call(method, value, binding, dependencies, raws)

    @staticmethod
    def find(value, predicate):
        stack = [value]
        while stack:
            item = stack.pop()
            if isinstance(item, dict):
                if predicate(item):
                    return item
                stack.extend(reversed(list(item.values())))
            elif isinstance(item, list):
                stack.extend(reversed(item))
        raise AssertionError("Exact fixture subrecord not found")

    def provider_locator(self, kind):
        for blob, binding in self.table.items():
            if binding.get("kind") != "native-provider-metadata":
                continue
            value = self.value(blob)
            for provider in value[binding["constraints"]["providers_key"]]:
                for side in ("source", "object"):
                    records = provider["locators"][side]
                    records = [records] if isinstance(records, dict) else records
                    for locator in records:
                        if locator["kind"] == kind:
                            return provider, side, locator
        raise AssertionError("Original locator kind absent")

    def test01_exact_37_bodies_40_roles_and_10_local_dependencies(self):
        self.assertEqual(len(A.EXPECTED), 37)
        self.assertEqual(len(A.ROLE_BODIES), 40)
        self.assertEqual(len(A.LOCAL), 10)
        self.assertEqual(len(self.table), 47)
        self.assertEqual(len(self.document["nonautomatic"]), 18)
        self.assertEqual(sum(len(r["original_roles"]) for r in self.document["nonautomatic"]), 21)
        self.assertEqual(sum(map(len, self.raw.values())), 21461913)
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE, A.MAX_NODES, A.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))

    def test02_all_37_current_paths_pass_public_dispatch_without_new_credit(self):
        for blob, expected in A.EXPECTED.items():
            with self.subTest(blob=blob):
                result, rows = self.call(blob, public=True)
                self.accepted(result, rows)
                self.assertEqual(result["original_manifest_identity"], expected["identity"])
                self.assertEqual(result["recorded_manifest_status"], expected["recorded_status"])
                self.assertIs(result["current_payload_authenticated"], True)
                self.assertIs(result["historical_source_view"], False)
                for receipt in result["local_dependency_receipts"]:
                    self.assertIs(receipt["automatic_admission_granted"], False)

    def test03_all_40_original_role_views_require_complete_local_dependencies(self):
        total = 0
        for blob, binding in A.EXPECTED.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True, public=True)
                    self.accepted(result, rows)
                    self.assertIs(result["historical_source_view"], True)
                    self.assertIs(result["current_payload_authenticated"], False)
                    self.assertEqual(result["original_validator_path"], role)
                    self.assertEqual(len(result["local_dependency_receipts"]), len(self.table[blob]["links"]))
                    total += 1
        self.assertEqual(total, 40)

    def test04_four_guard_plans_retain_source_type_axiom_and_resource_scopes(self):
        expected = {"93ade": (14, 63, 49), "491c": (19, 75, 60),
                    "b048": (19, 75, 61), "2d409": (19, 75, 61)}
        for prefix, counts in expected.items():
            result, rows = self.call(prefix)
            self.accepted(result, rows)
            self.assertEqual((result["historical_planned_sources"],
                              result["historical_planned_public_types"],
                              result["historical_planned_ordered_axioms"]), counts)
            self.assertIs(result["recorded_separate_official_checker"], False)
            self.assertEqual(self.value(prefix)["limits"],
                             {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1})

    def test05_three_guard_caches_keep_copied_and_original_fresh_scopes(self):
        for prefix, fresh in (("87c4", 0), ("40b8", 4), ("61489", 1)):
            result, rows = self.call(prefix)
            self.accepted(result, rows)
            self.assertEqual(result["historical_recorded_new_guard_objects"], fresh)
            self.assertEqual(result["historical_external_copies"], 25)
            self.assertIs(result["fresh_object_records_are_original_claims_only"], True)
            self.assertIs(result["original_outcomes_require_separate_adoption_records"], True)
            self.assertIs(result["original_failed_or_unentered_sources_not_admitted"], True)

    def test06_fourteen_native_metadata_records_preserve_pending_and_partial_evidence(self):
        count, partial, kinds = 0, set(), set()
        for blob, binding in self.table.items():
            if binding.get("kind") != "native-provider-metadata":
                continue
            result, rows = self.call(blob)
            self.accepted(result, rows)
            self.assertEqual(result["historical_provider_records"], binding["constraints"]["provider_count"])
            self.assertEqual(result["historical_pending_records"], binding["constraints"]["pending_count"])
            self.assertIs(result["original_status_claims_only"], True)
            self.assertIs(result["pending_or_failed_versions_not_promoted"], True)
            self.assertEqual(result["provider_execution_credit"], 0)
            if result["historical_ledger_lacks_sha256"]:
                partial.add(blob)
            kinds.update(result["original_locator_kinds"])
            count += 1
        self.assertEqual(count, 14)
        self.assertEqual(partial, {self.blob("540ac"), self.blob("659c")})
        self.assertEqual(kinds, {"existing_archive_descriptor", "public_git_utf8_source_blob",
            "existing_exporter04_record_segments", "existing_original_encoded_record",
            "existing_gzip_base64_literal_parts", "existing_raw_base64_literal_parts",
            "existing_native_zlib_json_packet"})

    def test07_ten_ffba_prepared_and_frozen_controls_remain_inactive(self):
        count, continuations, sizes = 0, 0, set()
        for blob, binding in self.table.items():
            if binding.get("kind") != "ffba-control":
                continue
            result, rows = self.call(blob)
            self.accepted(result, rows)
            self.assertEqual(result["historical_manifest_status"], binding["recorded_status"])
            self.assertIs(result["current_continuation_authority"], False)
            continuations += int(result["historical_continuation_proposal"])
            sizes.add(result["historical_planned_sources"])
            count += 1
        self.assertEqual((count, continuations, sizes), (10, 4, {2, 5, 6}))

    def test08_four_real_structured_inverses_require_complete_both_endpoint_bytes(self):
        for prefix in ("ff173", "1ccc", "fea83", "b549"):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            result = A.verify_inverse(value, binding, dependencies, raws)
            self.assertIs(result["complete_original_data_inverse"], True)
            self.assertIs(result["data_codec_executed"], False)
            field = binding["constraints"]["delta_field"]
            forward = A.A.apply_guard32(dependencies["before"], value[field])
            backward = A.A.apply_guard32(forward, value[field], True)
            self.assertEqual(A.A.json_bytes(forward), raws["after"])
            self.assertEqual(A.A.json_bytes(backward), raws["before"])

    def test09_two_small_records_do_not_authenticate_external_objects_or_conditional_claims(self):
        result, rows = self.call("628fb")
        self.accepted(result, rows)
        self.assertEqual(result["original_retained_object_records"], 1)
        self.assertIs(result["original_object_bytes_read"], False)
        self.assertIs(result["original_adoption_revalidated"], False)
        result, rows = self.call("e64ec")
        self.accepted(result, rows)
        self.assertEqual(result["current_theorem_or_object_credit"], 0)
        self.assertIs(result["original_receipt_body_revalidated"], False)
        self.assertIs(result["original_source_bodies_revalidated"], False)
        self.assertEqual(result["original_conditional_scope"], self.value("e64ec")["scope"])
        self.assertEqual(len(result["original_recorded_verification_claims"]["endpoints"]), 6)

    def test10_eighteen_selection_bodies_stay_nonautomatic_nine_local_dependencies_are_not_new_owners(self):
        nonauto = self.document["nonautomatic"]
        self.assertFalse(set(A.EXPECTED).intersection(r["identity"]["git_blob"] for r in nonauto))
        local_selections = 0
        for row in nonauto:
            self.assertIs(row["automatic_manifest_admission"], False)
            if row["identity"]["git_blob"] not in A.LOCAL:
                continue
            value = self.value(row["identity"]["git_blob"])
            for role in row["original_roles"]:
                rows = []
                result = A.inspect(row["canonical_path"], value, rows, root=self.root, validator_role=role)
                self.assertIsNone(result)
                self.assertEqual(rows, [])
            local_selections += 1
        self.assertEqual(local_selections, 9)

    def test11_every_current_path_requires_an_exact_original_role(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                self.refused(*self.call(blob, role=None))
                self.refused(*self.call(blob, role="research/other/MANIFEST.json"))

    def test12_wrong_selected_role_and_nonstrings_fail_closed(self):
        prefix = "93ade"
        self.install(prefix)
        name = self.binding(prefix)["canonical_path"]
        for role in (self.binding("491c")["original_roles"][0], True, 1, [], {}):
            rows = []
            result = A.inspect(name, self.value(prefix), rows, root=self.root, validator_role=role)
            self.refused(result, rows)

    def test13_exact_role_does_not_authorize_an_alias_or_unselected_current_path(self):
        role = self.binding("93ade")["original_roles"][0]
        for name in ("research/copied/MANIFEST.json", self.binding("491c")["canonical_path"],
                     "research/copied/not-a-manifest.txt"):
            self.refused(*self.call("93ade", role=role, name=name))

    def test14_original_view_cannot_claim_current_payload_authentication(self):
        result, rows = self.call("87c4", source_view=True)
        self.accepted(result, rows)
        self.assertIs(result["current_payload_authenticated"], False)
        self.assertIs(rows[0]["current_payload_authenticated"], False)
        current = self.root / self.binding("87c4")["canonical_path"]
        self.assertFalse(current.exists())
        self.refused(*self.call("87c4", installed=True))

    def test15_whole_original_bytes_reject_same_length_truncation_and_append_changes(self):
        prefix = "e64ec"
        raw = self.raw[self.blob(prefix)]
        for changed in (b"[" + raw[1:], raw[:-1], raw + b"\n"):
            self.assertNotEqual(changed, raw)
            self.refused(*self.call(prefix, raw=changed))

    def test16_typed_parsed_values_refuse_bool_float_nan_but_allow_object_key_order(self):
        self.install("93ade")
        for key, replacement in (("jobs", True), ("timeout_seconds", 1200.0),
                                 ("timeout_seconds", float("nan"))):
            value = self.value("93ade")
            value["limits"][key] = replacement
            self.refused(*self.call("93ade", value=value, installed=True))
        value = self.value("93ade")
        reordered = dict(reversed(list(value.items())))
        reordered["limits"] = dict(reversed(list(value["limits"].items())))
        self.accepted(*self.call("93ade", value=reordered, installed=True))

    def test17_every_selected_dependency_is_mandatory_in_current_and_original_views(self):
        for blob, binding in self.table.items():
            if blob not in A.EXPECTED or not binding["links"]:
                continue
            for source_view in (False, True):
                role = binding["original_roles"][0]
                for dependency in binding["links"]:
                    with self.subTest(blob=blob, view=source_view, dependency=dependency["label"]):
                        self.install(blob, source_view=source_view)
                        name = dependency["original_paths"][role] if source_view else dependency["canonical_path"]
                        (self.root / name).unlink()
                        self.refused(*self.call(blob, source_view=source_view, installed=True))

    def test18_dependency_byte_or_link_identity_mismatch_cannot_be_substituted(self):
        for prefix in ("93ade", "87c4", "ff173", "04de", "628fb"):
            name = self.install(prefix)
            binding = self.binding(prefix)
            dependency = binding["links"][0]
            raw = self.raw[dependency["identity"]["git_blob"]]
            self.write(dependency["canonical_path"], raw[:-1] + b" ")
            self.refused(*self.call(prefix, installed=True))
            self.install(prefix)
            value = self.value(prefix)
            if dependency["json_path"] is not None:
                cursor = value
                for key in dependency["json_path"]:
                    cursor = cursor[key]
                cursor["bytes"] += 1
                with self.assertRaises(ValueError):
                    A.local_dependencies(self.root, name, binding["original_roles"][0],
                                         binding, self.table, value)

    def test19_symlink_file_and_parent_are_never_historical_custody(self):
        name = self.install("e64ec")
        path = self.root / name
        saved = self.write("private-copy.json", path.read_bytes())
        path.unlink()
        path.symlink_to(saved)
        self.refused(*self.call("e64ec", installed=True))
        path.unlink()
        self.install("e64ec")
        parent = path.parent
        replacement = parent.with_name(parent.name + "-retained")
        parent.rename(replacement)
        parent.symlink_to(replacement, target_is_directory=True)
        self.refused(*self.call("e64ec", installed=True))

    def test20_duplicate_keys_nonfinite_numbers_and_invalid_utf8_are_refused(self):
        for raw in (b'{"schema":"a","schema":"b"}', b'{"x":NaN}', b'{"x":Infinity}',
                    b'{"x":-Infinity}', b'{"x":"\xff"}'):
            with self.assertRaises((ValueError, UnicodeError)):
                A.F.strict(raw)
        good = b'{"string":"{\\\"quoted\\\":1}","x":[1,true,null]}'
        self.assertEqual(A.F.strict(good)["x"], [1, True, None])

    def test21_finite_depth_nodes_integer_and_identity_types_are_enforced(self):
        deep = None
        for _ in range(65):
            deep = [deep]
        for value in (deep, [None] * 200000, {"n": 9007199254740992}):
            with self.assertRaises(ValueError):
                A.encoding_census(value)
        pin = copy.deepcopy(self.binding("93ade")["identity"])
        for replacement in (True, 182603.0, -1):
            invalid = dict(pin, bytes=replacement)
            with self.assertRaises(ValueError):
                A.exact_pin(invalid)
        for field in ("git_blob", "sha256"):
            invalid = dict(pin)
            invalid[field] = 1
            with self.assertRaises(ValueError):
                A.exact_pin(invalid)
        with self.assertRaises(ValueError):
            A.F.scan(dict(pin, git_blob_sha1=1))

    def test22_table_domain_duplicate_missing_extra_and_typed_count_refusals(self):
        mutations = (
            lambda x: x["manifests"].append(copy.deepcopy(x["manifests"][0])),
            lambda x: x["dependencies"].pop(),
            lambda x: x.update(extra=True),
            lambda x: x["selection"].update(automatic_bodies=True),
            lambda x: x["selection"].update(automatic_original_roles=40.0),
            lambda x: x["nonautomatic"][0].update(automatic_manifest_admission=True),
        )
        for mutate in mutations:
            value = copy.deepcopy(self.document)
            mutate(value)
            with self.assertRaises((ValueError, KeyError)):
                A.validate_table(value)

    def test23_table_canonical_payload_and_original_role_bindings_are_exact(self):
        for field, replacement in (
            ("canonical_path", "research/other/MANIFEST.json"),
            ("original_roles", ["research/other/MANIFEST.json"]),
            ("identity", self.binding("93ade")["identity"]),
            ("kind", "unknown-historical-format"),
        ):
            value = copy.deepcopy(self.document)
            value["manifests"][0][field] = replacement
            with self.assertRaises(ValueError):
                A.validate_table(value)

    def test24_table_links_require_complete_exact_original_and_current_domains(self):
        mutations = (
            lambda x: x["links"].append(copy.deepcopy(x["links"][0])),
            lambda x: x["links"][0].update(canonical_path="research/other/SELECTION.json"),
            lambda x: x["links"][0].update(original_paths={}),
            lambda x: x["links"][0].update(json_path=[1]),
            lambda x: x["links"][0].update(identity=self.binding("93ade")["identity"]),
        )
        for mutate in mutations:
            value = copy.deepcopy(self.document)
            row = next(row for row in value["manifests"] if row["links"])
            mutate(row)
            with self.assertRaises((ValueError, KeyError)):
                A.validate_table(value)

    def test25_whole_helper_dependencies_and_sidecar_pins_are_mandatory(self):
        saved = A._TABLE
        reader = A.B.read_regular
        try:
            for selected in list(A.DEPENDENCIES) + [A.DATA_FILE]:
                def read(root, name, limit, selected=selected):
                    raw = reader(root, name, limit)
                    return raw[:-1] + bytes([raw[-1] ^ 1]) if name == selected else raw
                A._TABLE = None
                with mock.patch.object(A.B, "read_regular", side_effect=read):
                    with self.assertRaises(ValueError):
                        A.bindings()
        finally:
            A._TABLE = saved

    def test26_all_prior_tables_266_methods_and_parent_source_inverse_remain_literal(self):
        for filename, pin in OLD_TABLES.items():
            self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, filename, pin["bytes"])), pin)
        total = 0
        for filename, pin, count in OLD_TESTS:
            raw = A.B.read_regular(TOOLS / "tests", filename, pin["bytes"])
            self.assertEqual(A.B.identity(raw), pin)
            names = [node.name for node in ast.walk(ast.parse(raw.decode("utf-8")))
                     if isinstance(node, ast.FunctionDef) and node.name.startswith("test")]
            self.assertEqual(len(names), count)
            total += count
        self.assertEqual(total, 266)
        raw = A.B.read_regular(TOOLS, "audit_fixed176_manifests.py", PARENT_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), PARENT_AFTER)
        self.assertTrue(raw.endswith(DISPATCH_SUFFIX))
        self.assertEqual(A.B.identity(raw[:-len(DISPATCH_SUFFIX)]), PARENT_BEFORE)
        for name, pin in UNCHANGED_CONTROLS.items():
            self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, name, pin["bytes"])), pin)

    def test27_literal_parent_result_and_unrelated_fallback_are_preserved(self):
        value = {"schema": "UNRELATED_HISTORICAL_SCHEMA", "status": "OPEN"}
        marker = {"owned": "literal-parent-result"}
        rows = []
        with mock.patch.object(P, "_fixed176_inspect", return_value=marker) as old:
            result = P.inspect("research/other/MANIFEST.json", value, rows, root=self.root)
            self.assertIs(result, marker)
            old.assert_called_once_with("research/other/MANIFEST.json", value, rows,
                                        root=self.root, validator_role=None)
        with mock.patch.object(P, "_fixed176_inspect", return_value=None):
            self.assertIsNone(P.inspect("research/other/MANIFEST.json", value, rows, root=self.root))
        self.assertEqual(rows, [])

    def test28_all_sources_parse_import_and_inspection_cannot_invoke_process_or_network(self):
        for name in ("audit_checkpoints.py", "audit_fixed_interval_manifests.py",
                     "audit_fixed177_manifests.py", "audit_fixed176_manifests.py",
                     "audit_fixed210_manifests.py"):
            raw = A.B.read_regular(TOOLS, name, 300000)
            compile(ast.parse(raw.decode("utf-8")), name, "exec")
            self.assertIsNotNone(importlib.import_module(name[:-3]))
        with mock.patch("subprocess.run", side_effect=AssertionError("No process")), \
             mock.patch("subprocess.Popen", side_effect=AssertionError("No process")), \
             mock.patch("urllib.request.urlopen", side_effect=AssertionError("No network")):
            self.accepted(*self.call("1c588", public=True))
            self.accepted(*self.call("3a89", public=True))

    def test29_late_validation_and_dependency_errors_never_append_success_rows(self):
        self.install("93ade")
        with mock.patch.object(A, "verify_metadata", side_effect=ValueError("Owned late refusal")):
            self.refused(*self.call("93ade", installed=True))
        with mock.patch.object(A, "local_dependencies", side_effect=OSError("Owned link refusal")):
            self.refused(*self.call("93ade", installed=True))

    def test30_guard_limits_retry_checker_and_owner_policy_cannot_be_relaxed(self):
        mutations = (
            lambda v, b, d, r: v["limits"].update(jobs=True),
            lambda v, b, d, r: v["limits"].update(timeout_seconds=1200.0),
            lambda v, b, d, r: v.update(automatic_retry_allowed=True),
            lambda v, b, d, r: v.update(separate_official_object_checker=True),
            lambda v, b, d, r: v["owner_freeze"].update(root_rechecks_first_native_ownership_before_activation=False),
        )
        for mutate in mutations:
            self.semantic_refusal("93ade", "verify_guard_control", mutate)

    def test31_guard_source_driver_and_complete_selection_relations_are_required(self):
        mutations = (
            lambda v, b, d, r: v["build_order"][0]["public_type_audit"].update(public_type_count=True),
            lambda v, b, d, r: v["build_order"][0]["audits"].reverse(),
            lambda v, b, d, r: d["selection"]["build_order"].pop(),
            lambda v, b, d, r: v["counts"].update(source_bytes=v["counts"]["source_bytes"] + 1),
        )
        for mutate in mutations:
            self.semantic_refusal("93ade", "verify_guard_control", mutate)

    def test32_guard_fresh_objects_require_exact_original_source_and_unique_index(self):
        def source(v, b, d, r):
            v["verified_new_guard_objects"][0]["fresh"]["source"]["git_blob"] = "0" * 40
            b["constraints"]["recorded_fresh_objects"] = copy.deepcopy(v["verified_new_guard_objects"])
        def index(v, b, d, r):
            v["verified_new_guard_objects"][1]["fresh"]["index"] = v["verified_new_guard_objects"][0]["fresh"]["index"]
            b["constraints"]["recorded_fresh_objects"] = copy.deepcopy(v["verified_new_guard_objects"])
        def origin(v, b, d, r):
            v["verified_new_guard_objects"][0]["fresh"]["origin"] = "CURRENT_NATIVE_SUCCESS"
            b["constraints"]["recorded_fresh_objects"] = copy.deepcopy(v["verified_new_guard_objects"])
        for mutate in (source, index, origin):
            self.semantic_refusal("40b8", "verify_guard_cache", mutate)

    def test33_guard_copied_providers_never_gain_replay_or_a_different_object(self):
        mutations = (
            lambda v, b, d, r: v.update(dependency_compiler_invocations=True),
            lambda v, b, d, r: v["restored_rows"][0].update(provider_compiler_invocations=1),
            lambda v, b, d, r: v["restored_rows"][0]["object"].update(bytes=1),
            lambda v, b, d, r: v.update(global_prior_qualification_scope_unchanged=False),
        )
        for mutate in mutations:
            self.semantic_refusal("87c4", "verify_guard_cache", mutate)

    def test34_inverse_requires_both_whole_endpoint_versions_and_exact_flags(self):
        for prefix in ("ff173", "1ccc", "fea83", "b549"):
            flag = "forward_exact" if prefix == "b549" else "forward_reverse_byte_exact"
            self.semantic_refusal(prefix, "verify_inverse",
                lambda v, b, d, r, flag=flag: v.update({flag: False}))
            self.semantic_refusal(prefix, "verify_inverse",
                lambda v, b, d, r: r.update(before=r["before"] + b"\n"))
            self.semantic_refusal(prefix, "verify_inverse",
                lambda v, b, d, r: r.update(after=r["after"][:-1]))
            self.semantic_refusal(prefix, "verify_inverse",
                lambda v, b, d, r: v["codec"].update(bytes=True))

    def test35_real_delta_rejects_bool_indices_omissions_and_wrong_object_key_order(self):
        value, binding, dependencies, _ = self.semantic_inputs("fea83")
        delta = value[binding["constraints"]["delta_field"]]
        before = dependencies["before"]
        bad = copy.deepcopy(delta)
        array = self.find(bad, lambda x: x.get("op") == "array"
                          and any("from" in item for item in x["items"]))
        next(item for item in array["items"] if "from" in item)["from"] = True
        with self.assertRaises(ValueError):
            A.A.apply_guard32(before, bad)
        bad = copy.deepcopy(delta)
        array = self.find(bad, lambda x: x.get("op") == "array" and x["items"])
        array["items"].pop()
        with self.assertRaises(ValueError):
            A.A.apply_guard32(before, bad)
        bad = copy.deepcopy(delta)
        self.assertEqual(bad["op"], "object")
        bad["before_keys"].reverse()
        with self.assertRaises(ValueError):
            A.A.apply_guard32(before, bad)
        bad = copy.deepcopy(delta)
        bad["unknown_field"] = []
        with self.assertRaises(ValueError):
            A.A.apply_guard32(before, bad)

    def test36_native_provider_pending_and_complete_closure_domains_are_disjoint(self):
        def duplicate(v, b, d, r):
            key = b["constraints"]["providers_key"]
            v[key][1] = copy.deepcopy(v[key][0])
        def pending(v, b, d, r):
            c = b["constraints"]
            v[c["pending_key"]][0]["module"] = v[c["providers_key"]][0]["module"]
        def closure(v, b, d, r):
            c = b["constraints"]
            v[c["closures_key"]][0]["accepted_modules" if "accepted_modules" in v[c["closures_key"]][0]
                                      else "accepted_parent_modules"] = ["P196.UnselectedParent"]
        for mutate in (duplicate, pending, closure):
            self.semantic_refusal("30f128", "verify_native_provider", mutate)

    def test37_only_the_two_original_partial_ledgers_remain_partial(self):
        for prefix in ("540ac", "659c"):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            self.assertNotIn("sha256", value["accepted_ledger"])
            self.assertIs(A.verify_native_provider(value, binding)["historical_ledger_lacks_sha256"], True)
            value["accepted_ledger"]["sha256"] = "0" * 64
            with self.assertRaises(ValueError):
                A.verify_native_provider(value, binding)
        value, binding, _, _ = self.semantic_inputs("1c588")
        del value["accepted_ledger"]["sha256"]
        with self.assertRaises(ValueError):
            A.verify_native_provider(value, binding)

    def test38_original_descriptor_requires_whole_text_raw_pin_and_nonexecution_scope(self):
        provider, side, locator = self.provider_locator("existing_archive_descriptor")
        self.assertEqual(A.verify_provider_locator(locator, provider, side), locator["kind"])
        bad = copy.deepcopy(locator)
        bad["complete_descriptor_text"] += "\n"
        with self.assertRaises(ValueError):
            A.verify_provider_locator(bad, provider, side)
        for key in ("raw_source_or_object_executed", "new_proof_or_admission"):
            bad = copy.deepcopy(locator)
            descriptor = A.F.strict(bad["complete_descriptor_text"].encode("utf-8"))
            descriptor[key] = True
            text = json.dumps(descriptor, ensure_ascii=False, indent=2) + "\n"
            bad["complete_descriptor_text"] = text
            bad["descriptor_pin"] = A.B.identity(text.encode("utf-8"))
            with self.assertRaises(ValueError):
                A.verify_provider_locator(bad, provider, side)

    def test39_real_segment_and_literal_part_coordinates_cannot_have_holes_or_bool_offsets(self):
        provider, side, locator = self.provider_locator("existing_exporter04_record_segments")
        A.verify_provider_locator(locator, provider, side)
        for key, value in (("part_start", True), ("packet_end_exclusive", -1)):
            bad = copy.deepcopy(locator)
            bad["complete_record_locator"]["segments"][0][key] = value
            with self.assertRaises(ValueError):
                A.verify_provider_locator(bad, provider, side)
        for kind in ("existing_gzip_base64_literal_parts", "existing_raw_base64_literal_parts"):
            provider, side, locator = self.provider_locator(kind)
            A.verify_provider_locator(locator, provider, side)
            bad = copy.deepcopy(locator)
            bad["literal_parts"][0]["start"] = True
            with self.assertRaises(ValueError):
                A.verify_provider_locator(bad, provider, side)
            bad = copy.deepcopy(locator)
            bad["literal_parts"][-1]["end_exclusive"] += 1
            with self.assertRaises(ValueError):
                A.verify_provider_locator(bad, provider, side)

    def test40_native_packet_and_unknown_locator_kinds_require_exact_source_object_binding(self):
        provider, side, locator = self.provider_locator("existing_native_zlib_json_packet")
        self.assertEqual(side, "object")
        A.verify_provider_locator(locator, provider, side)
        for field in ("source", "raw"):
            bad = copy.deepcopy(locator)
            bad["required_packet_fields"][field]["git_blob"] = "0" * 40
            with self.assertRaises(ValueError):
                A.verify_provider_locator(bad, provider, side)
        bad = copy.deepcopy(locator)
        bad["kind"] = "UNKNOWN_ARCHIVE_EXCEPTION"
        with self.assertRaises(ValueError):
            A.verify_provider_locator(bad, provider, side)

        observed, absent_originals = {}, set()
        first_present, first_absent = None, None
        for blob, binding in self.table.items():
            if binding.get("kind") != "native-provider-metadata":
                continue
            value = self.value(blob)
            present, absent = 0, 0
            for row in value[binding["constraints"]["providers_key"]]:
                records = row["locators"]["object"]
                records = [records] if type(records) is dict else records
                for record in records:
                    if record["kind"] != "existing_native_zlib_json_packet":
                        continue
                    self.assertEqual(A.verify_provider_locator(record, row, "object"), record["kind"])
                    if "decoder_field_authority" in record:
                        present += 1
                        first_present = first_present or (blob, row, record)
                    else:
                        absent += 1
                        first_absent = first_absent or (blob, row, record)
            if present or absent:
                observed[blob] = (present, absent)
            if absent:
                absent_originals.add(blob[:6])
        self.assertEqual(sorted(observed.values()), [(10, 0)] * 4 + [(13, 4)] * 7)
        self.assertEqual(absent_originals, {"09910d", "0cb97f", "215376", "30f128",
                                          "4ebd6d", "8d873a", "bb03b0"})
        self.assertEqual(sum(x[0] for x in observed.values()), 131)
        self.assertEqual(sum(x[1] for x in observed.values()), 28)
        self.assertIsNotNone(first_present)
        self.assertIsNotNone(first_absent)
        for selected in (first_present, first_absent):
            blob, row, record = selected
            for invalid in (None, True, {}, "not-a-pin", {**record["packet"], "bytes": True}):
                with self.subTest(blob=blob, invalid=invalid):
                    bad = copy.deepcopy(record)
                    bad["decoder_field_authority"] = invalid
                    with self.assertRaises((ValueError, TypeError, KeyError)):
                        A.verify_provider_locator(bad, row, "object")
            for required in ("packet", "compressed_identity", "encoded_identity"):
                bad = copy.deepcopy(record)
                del bad[required]
                with self.assertRaises((ValueError, TypeError, KeyError)):
                    A.verify_provider_locator(bad, row, "object")
            changed = self.value(blob)
            binding = self.binding(blob)
            found = False
            for provider_row in changed[binding["constraints"]["providers_key"]]:
                if provider_row["module"] != row["module"]:
                    continue
                records = provider_row["locators"]["object"]
                records = [records] if type(records) is dict else records
                for changed_record in records:
                    if changed_record != record:
                        continue
                    if "decoder_field_authority" in changed_record:
                        del changed_record["decoder_field_authority"]
                    else:
                        changed_record["decoder_field_authority"] = copy.deepcopy(record["packet"])
                    found = True
                    break
            self.assertTrue(found)
            with self.assertRaises(ValueError):
                A.compare_record(changed, binding)
            self.refused(*self.call(blob, value=changed, public=True))

    def test41_complete_embedded_utf8_is_checked_without_executing_source(self):
        provider, side, locator = self.provider_locator("existing_archive_descriptor")
        self.assertGreater(A.embedded_text_bindings(locator), 0)
        bad = copy.deepcopy(locator)
        bad["complete_descriptor_text"] += " "
        with self.assertRaises(ValueError):
            A.embedded_text_bindings(bad)
        text = "lambda: λ\n"
        pin = A.B.identity(text.encode("utf-8"))
        self.assertEqual(A.embedded_text_bindings({"complete_source": text, "source": pin}), 1)
        pin["bytes"] = len(text)
        with self.assertRaises(ValueError):
            A.embedded_text_bindings({"complete_source": text, "source": pin})

    def test42_ffba_copied_credit_source_order_audits_and_dependency_gates_are_strict(self):
        mutations = (
            lambda v, b, d, r: v["provider_policy"].update(accepted_source_replays=1),
            lambda v, b, d, r: v["read_only_route"].update(entry_request_reserve=True),
            lambda v, b, d, r: v["source_selection"]["inline_audit_vector"].__setitem__(0, 0),
            lambda v, b, d, r: v["source_selection"]["source_order"].reverse(),
            lambda v, b, d, r: v["source_selection"]["selected_target_dependencies"][0].update(required_status="PASS"),
        )
        for mutate in mutations:
            self.semantic_refusal("5ccf", "verify_ffba", mutate)

    def test43_ffba_first_entry_proposals_do_not_allow_retry_recursion_or_old_authority_replacement(self):
        mutations = (
            lambda v, b, d, r: v["zero_entry_continuation_policy"].update(old_run_retry=True),
            lambda v, b, d, r: v["zero_entry_continuation_policy"].update(recursive_continuation=True),
            lambda v, b, d, r: v["zero_entry_continuation_policy"].update(maximum_continuation_claims_per_source=True),
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0].update(
                proposed_once_only_continuation_path=v["zero_entry_continuation_policy"]["source_contracts"][0]["original_global_path"]),
        )
        for prefix in ("04de", "c3d58"):
            for mutate in mutations:
                self.semantic_refusal(prefix, "verify_ffba", mutate)

    def test44_preentry_infrastructure_and_blocked_sources_cannot_be_relabelled_pass_or_rejection(self):
        for prefix, status in (("04de", "UNENTERED_INFRASTRUCTURE_STOP"), ("c3d58", "UNENTERED_BLOCKED")):
            value = self.value(prefix)
            self.assertEqual(value["zero_entry_continuation_policy"]["source_contracts"][0]["original_summary_row"]["status"], status)
            for invented in ("PASS", "FAILED_COMPILE", "MATHEMATICAL_REJECTION"):
                self.semantic_refusal(prefix, "verify_ffba",
                    lambda v, b, d, r, invented=invented: v["zero_entry_continuation_policy"]["source_contracts"][0]["original_summary_row"].update(status=invented))
            self.semantic_refusal(prefix, "verify_ffba",
                lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0]["original_summary_row"].update(invocations=1))

    def test45_complete_old_authority_and_copied_parent_overlays_remain_distinct(self):
        mutations = (
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0].update(
                original_binding_full_utf8=v["zero_entry_continuation_policy"]["source_contracts"][0]["original_binding_full_utf8"] + "\n"),
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0]["Root_adoption_outcome"].update(original_entry_present=True),
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["copied_parent_overlays"][0].update(exact_public_contracts_unchanged=False),
        )
        for mutate in mutations:
            self.semantic_refusal("c3d58", "verify_ffba", mutate)

    def test46_unknown_schema_or_changed_status_has_no_general_historical_exemption(self):
        for prefix in ("93ade", "1c588", "3a89", "e64ec"):
            value = self.value(prefix)
            value["schema"] = "UNKNOWN_ARCHIVE_EXCEPTION"
            self.refused(*self.call(prefix, value=value))
            value = self.value(prefix)
            value["status"] = "CURRENT_NATIVE_ACCEPTED"
            self.refused(*self.call(prefix, value=value))
        rows = []
        self.assertIsNone(A.inspect("research/unselected/MANIFEST.json",
                          {"schema": "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"}, rows, root=self.root))
        self.assertEqual(rows, [])

    def test47_genuine_io_failures_and_unsafe_paths_fail_closed_without_success_rows(self):
        self.install("93ade")
        for error in (PermissionError("owned EACCES"), OSError("owned EIO"), NotADirectoryError("owned ENOTDIR")):
            with mock.patch.object(A.B, "read_regular", side_effect=error):
                self.refused(*self.call("93ade", installed=True))
        role = self.binding("93ade")["original_roles"][0]
        for name in ("../MANIFEST.json", "/MANIFEST.json", "a\\MANIFEST.json", "./MANIFEST.json"):
            rows = []
            result = A.inspect(name, self.value("93ade"), rows, root=self.root, validator_role=role)
            self.refused(result, rows)

    def test48_deduplicated_guard33_cache_requires_the_exact_original_fresh_cache_role(self):
        prefix = "87c4"
        binding = self.binding(prefix)
        self.assertEqual(len(binding["original_roles"]), 1)
        role = binding["original_roles"][0]
        self.assertTrue(role.endswith("/FRESH_CACHE_MANIFEST.json"))
        self.assertTrue(binding["canonical_path"].endswith("cache--87c4b9458513.json"))
        self.accepted(*self.call(prefix, role=role, public=True))
        self.refused(*self.call(prefix, role=None, public=True))
        for invented in (role.replace("FRESH_CACHE_MANIFEST.json", "CACHE.json"),
                         self.binding("40b8")["original_roles"][0]):
            self.refused(*self.call(prefix, role=invented, public=True))
        self.assertNotIn(binding["canonical_path"], A.ROLE_BODIES)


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
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed210ManifestTests)
    if len(names) != 48 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty-eight fixed210 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed210ManifestTests)
    expected = [test.id() for test in suite]
    result = unittest.TextTestRunner(verbosity=2, resultclass=TrackingResult).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 48
                and result.started_ids == expected and result.passed_ids == expected
                and not result.failures and not result.errors and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses)
    report = {"schema": "p196.fixed210-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 48, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "whole_original_bodies": 47, "whole_original_bytes": 21461913,
              "automatic_bodies": 37, "automatic_original_roles": 40,
              "nonautomatic_selection_bodies": 18, "local_dependencies": 10,
              "literal_prior_methods": 266, "native_execution": False,
              "external_payload_acquisition": False, "current_authority": None}
    encoded = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    if len(encoded) > 16 * 1024 * 1024:
        raise ValueError("Finite complete test report exceeded; full stderr remains diagnostic evidence")
    if args.evidence:
        path = Path(args.evidence)
        path.write_bytes(encoded)
        if path.read_bytes() != encoded:
            raise ValueError("Complete test report readback")
    print("FIXED210_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
