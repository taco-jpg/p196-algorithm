"""Forty exact fixed132 original-role admission cases; no network or native execution."""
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
import audit_fixed132_manifests as A
import audit_fixed210_manifests as P
import audit_fixed_interval_manifests as G

FIXTURES = None
FIXTURE_PIN = json.loads("{\"bytes\":11711,\"sha256\":\"2a54a3b4712ddf9c9d06b1bf8aeba6d9201f432ac886d25cc4190b9f2d36d780\",\"git_blob\":\"63a69fc415285415aae514ee753d8595451dbf8a\"}")
PARENT_BEFORE = json.loads("{\"bytes\":99636,\"sha256\":\"32152f95554575bcb1ac4bbc10896cd39b68f7cacd36f5c22925868f1e1c5aed\",\"git_blob\":\"7ff7036d10267b98a664f7224b7f3ca6a15b43f8\"}")
PARENT_AFTER = json.loads("{\"bytes\":100067,\"sha256\":\"bd3d2c2cd810862824ed967c3b7307a3112313efa4b53aca420a59776c08a607\",\"git_blob\":\"89dc20c1d2fc2cef6fd75b6c5111730c4278b69a\"}")
DISPATCH_SUFFIX = "\n\n# The complete fixed210 inspector above remains literal.\n_fixed210_inspect = inspect\n\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    result = _fixed210_inspect(name, value, rows, root=root, validator_role=validator_role)\n    if result is not None:\n        return result\n    import audit_fixed132_manifests as extension\n    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
OLD_TABLES = json.loads("{\"fixed_original_manifest_bindings.json\":{\"bytes\":332528,\"sha256\":\"b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6\",\"git_blob\":\"668fd69c1bce5c475fdb5017c77014af8919a9ad\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"},\"fixed51_manifest_bindings.json\":{\"bytes\":192487,\"sha256\":\"945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907\",\"git_blob\":\"60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8\"},\"fixed99_manifest_bindings.json\":{\"bytes\":464602,\"sha256\":\"ab3511c86552af3ea3f78f3f2a7d23c07badd3d9c25c4c71d72037714a9f5d0e\",\"git_blob\":\"08d7aed30883d6a57fa321840026206d40f53134\"},\"fixed99_ffba_manifest_bindings.json\":{\"bytes\":497451,\"sha256\":\"84def7d205c6d0282b36e32fc8b4b6e6315fb9309f8073703479468c6684eece\",\"git_blob\":\"0d88c0097174371a2625402531c00c564721c917\"},\"fixed177_manifest_bindings.json\":{\"bytes\":309938,\"sha256\":\"9cd4e72b3c0a4fa702e337ed138d4018636bd69029d42006e96e26cafc15d616\",\"git_blob\":\"bc91cee61aa9309b6647ba64708ac7925a784b93\"},\"fixed176_manifest_bindings.json\":{\"bytes\":385770,\"sha256\":\"dd0506f68398f2e68bc82cf354b2e722f027c3c83d4c234dd5e6fc758c52d706\",\"git_blob\":\"e560f87e22c27d9e25209beb4cac10012282de22\"},\"fixed210_manifest_bindings.json\":{\"bytes\":400900,\"sha256\":\"e581346abf8848136abc37299a2e12afebc1da69a6d461817f23b78b8afb97aa\",\"git_blob\":\"eb504d07df01eeb83da90cc7ae3feddcc9f3b8dc\"}}")
OLD_TESTS = json.loads("[[\"test_audit_fixed_interval_manifests.py\",{\"bytes\":20404,\"sha256\":\"4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c\",\"git_blob\":\"9b29f60ba17990470adf30ffd5e0cd48407bc9ee\"},66],[\"test_audit_fixed51_manifests.py\",{\"bytes\":26212,\"sha256\":\"2d90bfb0dd816b5667a2847f3507b3ddf7b52849a87c9c0b00286638264c3b14\",\"git_blob\":\"1d07c83520bd3c67f4d068bc06ec19fec222d05e\"},40],[\"test_audit_fixed99_manifests.py\",{\"bytes\":31300,\"sha256\":\"c7bc5f3b26c55890c2f6bbdbc470cadbbb7a957286d08f84f09687536c34ef75\",\"git_blob\":\"d00019fcb18e1389fb7b1e7e3bbabff20035f69a\"},40],[\"test_audit_fixed99_ffba_manifests.py\",{\"bytes\":38397,\"sha256\":\"7d983410172527fe8124a64aa365265c6d9ce0d226dd1865095721b35c1fa202\",\"git_blob\":\"ceb3e5072b03886721aa636c5c333024559741e7\"},40],[\"test_audit_fixed177_manifests.py\",{\"bytes\":34036,\"sha256\":\"39b6391051b360a3803c52fdefbe2d83dd5c046b1ca9bdc25481dd80b7337853\",\"git_blob\":\"69bf1d2462e229cbd76317e8cedfaf1aeb4fd506\"},40],[\"test_audit_fixed176_manifests.py\",{\"bytes\":43908,\"sha256\":\"6b913a05f3c2c74f70be3b13316e0fb134429cb9569e9176cec286caadc2972d\",\"git_blob\":\"643f0646042b7b45350072ee589d0491b932d11d\"},40],[\"test_audit_fixed210_manifests.py\",{\"bytes\":55258,\"sha256\":\"24642b12a9dccb209fd2d723886f590b38bf5292175b4db24d7932c9de24eda7\",\"git_blob\":\"06b8254ac194a120314f62209f1128e764af346c\"},48]]")
_UNSET = object()


class Fixed132ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        cls.document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        cls.records = {row["identity"]["git_blob"]: row
                       for row in cls.document["manifests"] + cls.document["dependencies"] + cls.document["nonautomatic"]}
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            raw = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.F.equal(A.B.identity(raw), FIXTURE_PIN):
                raise ValueError("Complete fixed132 fixture index changed")
            value = A.F.strict(raw)
            if value["schema"] != "p196.fixed132.exact-fixtures.v1" or len(value["files"]) != 27:
                raise ValueError("Exact twenty-seven original fixture bodies")
            for row in value["files"]:
                pin = A.exact_pin(row["identity"])
                raw = A.B.read_regular(index.parent, row["file"], pin["bytes"])
                if not A.F.equal(A.B.identity(raw), pin) or pin["git_blob"] in cls.raw:
                    raise ValueError("Changed or duplicate whole fixed132 fixture")
                cls.raw[pin["git_blob"]] = raw
        else:
            for blob, row in cls.records.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.records) or sum(map(len, cls.raw.values())) != 11838219:
            raise ValueError("Complete fixed132 fixture domain and byte count")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Historical fixture byte identity")
            A.F.strict(raw)

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed132-test-")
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
        if method in ("verify_native_provider", "verify_archive_plan"):
            return getattr(A, method)(value, binding)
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


    def test01_exact_19_bodies_25_roles_27_fixtures_and_separate_selection_domain(self):
        self.assertEqual(len(A.EXPECTED), 19)
        self.assertEqual(len(A.ROLE_BODIES), 25)
        self.assertEqual(len(A.LOCAL), 5)
        self.assertEqual(len(self.table), 24)
        self.assertEqual(len(self.raw), 27)
        self.assertEqual(sum(map(len, self.raw.values())), 11838219)
        self.assertEqual(len(self.document["nonautomatic"]), 7)
        self.assertEqual(sum(len(x["original_roles"]) for x in self.document["nonautomatic"]), 12)
        self.assertEqual({x["kind"] for x in self.document["manifests"]},
                         {"guard-control", "guard-cache", "guard-inverse", "native-provider-metadata",
                          "ffba-control", "archive-recovery-metadata"})

    def test02_every_selected_current_payload_has_a_complete_historical_only_receipt(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                result, rows = self.call(blob)
                self.accepted(result, rows)
                self.assertIs(result["current_payload_authenticated"], True)
                self.assertIs(result["historical_source_view"], False)
                self.assertEqual(result["original_manifest_identity"], self.binding(blob)["identity"])
                self.assertEqual(len(result["local_dependency_receipts"]), len(self.binding(blob)["links"]))

    def test03_every_original_role_resolves_only_its_complete_original_source_view(self):
        for blob, binding in A.EXPECTED.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True)
                    self.accepted(result, rows)
                    self.assertIs(result["historical_source_view"], True)
                    self.assertIs(result["current_payload_authenticated"], False)
                    self.assertEqual(result["original_validator_path"], role)

    def test04_public_existing_interval_chain_reaches_each_exact_new_role(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                result, rows = self.call(blob, public=True)
                self.accepted(result, rows)
                self.assertEqual(rows[0]["role"], "fixed132-original-manifest-byte-custody")

    def test05_source_view_success_does_not_authenticate_an_absent_current_payload(self):
        result, rows = self.call("27e5525", source_view=True)
        self.accepted(result, rows)
        self.assertIs(result["current_payload_authenticated"], False)
        self.assertFalse((self.root / self.binding("27e5525")["canonical_path"]).exists())

    def test06_current_basename_never_substitutes_for_a_missing_original_role(self):
        for role in (None, self.binding("27e5525")["canonical_path"]):
            with self.subTest(role=role):
                self.refused(*self.call("27e5525", role=role))

    def test07_wrong_original_role_or_arbitrary_current_rename_is_refused(self):
        wrong = self.binding("42c5c22")["original_roles"][0]
        self.refused(*self.call("27e5525", role=wrong))
        self.refused(*self.call("27e5525", name="research/renamed/MANIFEST.json"))

    def test08_one_changed_byte_trailing_byte_and_wrong_source_body_are_refused(self):
        raw = self.raw[self.blob("27e5525")]
        for changed in (raw + b"\n", raw.replace(b"native151", b"native159", 1),
                        self.raw[self.blob("42c5c22")]):
            with self.subTest(bytes=len(changed)):
                self.refused(*self.call("27e5525", raw=changed))


    def test09_parsed_join_rejects_bool_float_and_value_changes_but_allows_key_order(self):
        for replacement in (True, 1.0, 2):
            value = self.value("ad42d6")
            value["original"]["attempt"] = replacement
            with self.subTest(replacement=repr(replacement)):
                self.refused(*self.call("ad42d6", value=value))
        original = self.value("ad42d6")
        reordered = dict(reversed(list(original.items())))
        reordered["limits"] = dict(reversed(list(original["limits"].items())))
        self.accepted(*self.call("ad42d6", value=reordered))

    def test10_every_local_link_rejects_a_changed_dependency_body(self):
        for blob in ("b5c410", "d1bfc4", "a017765", "f893c2"):
            binding = self.binding(blob)
            for dep in binding["links"]:
                with self.subTest(blob=blob, dependency=dep["label"]):
                    self.install(blob)
                    self.write(dep["canonical_path"], self.raw[dep["identity"]["git_blob"]] + b"\n")
                    self.refused(*self.call(blob, installed=True))

    def test11_missing_exact_control_selection_and_inverse_endpoint_are_refused(self):
        for blob in ("b5c410", "3ab38a", "a017765", "0a18cc"):
            self.install(blob)
            dep = self.binding(blob)["links"][0]
            (self.root / dep["canonical_path"]).unlink()
            self.refused(*self.call(blob, installed=True))

    def test12_symlink_payload_and_symlink_parent_are_refused(self):
        name = self.install("27e5525")
        path = self.root / name
        saved = self.write("saved.json", self.raw[self.blob("27e5525")])
        path.unlink()
        path.symlink_to(saved)
        self.refused(*self.call("27e5525", installed=True))
        path.unlink()
        path.parent.rmdir()
        path.parent.symlink_to(self.root, target_is_directory=True)
        self.refused(*self.call("27e5525", installed=True))

    def test13_table_exact_identity_path_role_and_count_domains_fail_closed(self):
        changes = (
            lambda d: d["selection"].__setitem__("automatic_bodies", True),
            lambda d: d["selection"].__setitem__("automatic_original_roles", 24),
            lambda d: d["manifests"][0].__setitem__("canonical_path", "research/other/manifest.json"),
            lambda d: d["manifests"][0]["original_roles"].append("research/other/MANIFEST.json"),
            lambda d: d["manifests"].append(copy.deepcopy(d["manifests"][0])),
            lambda d: d["dependencies"].pop(),
            lambda d: d["nonautomatic"][0].__setitem__("automatic_manifest_admission", True),
        )
        for change in changes:
            document = copy.deepcopy(self.document)
            change(document)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                A.validate_table(document)

    def test14_selected_role_cannot_change_schema_status_or_gain_unknown_fields(self):
        for key, changed in (("schema", "p196.unknown.v1"), ("status", "CURRENT_PASS"), ("new_authority", True)):
            value = self.value("f893c2")
            value[key] = changed
            self.refused(*self.call("f893c2", value=value))

    def test15_all_seven_nonautomatic_records_remain_structured_data_without_admission(self):
        for binding in self.document["nonautomatic"]:
            blob, path = binding["identity"]["git_blob"], binding["canonical_path"]
            value = A.F.strict(self.raw[blob])
            self.assertIsInstance(value, dict)
            self.assertFalse("manifest" in Path(path).name.lower())
            self.write(path, self.raw[blob])
            for role in binding["original_roles"]:
                rows = []
                result = A.inspect(path, value, rows, root=self.root, validator_role=role)
                if result is not None:
                    self.refused(result, rows)
                self.assertEqual(rows, [])
                self.assertNotIn(role, A.ROLE_BODIES)
            self.assertIs(binding["automatic_manifest_admission"], False)


    def test16_all_six_provider_packets_keep_original_closure_and_pending_qualifications(self):
        for prefix, providers, closures in (("046579", 106, 1), ("0e1b2e", 116, 1),
                                            ("27e552", 199, 3), ("42c5c2", 203, 3),
                                            ("73325a", 201, 2), ("e49a2f", 199, 2)):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            result = A.verify_native_provider(value, binding)
            self.assertEqual(result["historical_provider_records"], providers)
            self.assertEqual(result["historical_target_closures"], closures)
            self.assertIs(result["pending_or_failed_versions_not_promoted"], True)
            self.assertEqual(result["provider_execution_credit"], 0)
            self.assertIs(result["historical_ledger_lacks_sha256"], False)

    def test17_pending_original_sources_cannot_gain_objects_or_a_pass_status(self):
        def object_change(v, b, d, r):
            v["closures"][1]["pending_external_sources"][0]["object"] = copy.deepcopy(v["providers"][0]["object"])
        def status_change(v, b, d, r):
            v["closures"][1]["pending_external_sources"][0]["status"] = "PASS"
        for change in (object_change, status_change):
            self.semantic_refusal("27e552", "verify_native_provider", change)

    def test18_original_provider_source_and_locator_bytes_must_match(self):
        def changed(v, b, d, r):
            row = v[b["constraints"]["providers_key"]][0]
            row["source"] = copy.deepcopy(row["source"])
            row["source"]["bytes"] += 1
        self.semantic_refusal("27e552", "verify_native_provider", changed)
        provider, side, locator = self.provider_locator("existing_archive_descriptor")
        changed_locator = copy.deepcopy(locator)
        changed_locator["complete_descriptor_text"] += "\n"
        with self.assertRaises(ValueError):
            A.G.verify_provider_locator(changed_locator, provider, side)

    def test19_pending_import_and_accepted_import_tuples_cannot_be_relabelled(self):
        def pending(v, b, d, r):
            row = self.find(v["closures"], lambda x: x.get("kind") == "PENDING151")
            row["kind"] = "ACCEPTED149"
        def accepted(v, b, d, r):
            row = self.find(v["closures"], lambda x: x.get("kind") == "ACCEPTED149")
            row["object"]["bytes"] += 1
        self.semantic_refusal("73325a", "verify_native_provider", pending)
        self.semantic_refusal("27e552", "verify_native_provider", accepted)

    def test20_duplicate_or_forward_original_targets_and_omitted_closures_refuse(self):
        for change in (
            lambda v, b, d, r: v["closures"].append(copy.deepcopy(v["closures"][0])),
            lambda v, b, d, r: v["closures"][0].__setitem__("module", v["providers"][0]["module"]),
            lambda v, b, d, r: v["closures"].pop(),
        ):
            self.semantic_refusal("27e552", "verify_native_provider", change)

    def test21_incoming_repair_predecessor_source_and_order_remain_conditional(self):
        def wrong_source(v, b, d, r):
            v["closures"][1]["earlier"][0]["source"]["bytes"] += 1
        def false_object(v, b, d, r):
            v["closures"][1]["earlier"][0]["object"] = copy.deepcopy(v["providers"][0]["object"])
        def future(v, b, d, r):
            v["closures"][1]["earlier"][0]["module"] = v["closures"][1]["module"]
        for change in (wrong_source, false_object, future):
            self.semantic_refusal("e49a2f", "verify_native_provider", change)

    def test22_complete_ledger_pins_and_native_zero_fields_are_mandatory(self):
        self.semantic_refusal("27e552", "verify_native_provider",
                              lambda v, b, d, r: v["accepted_ledger"].pop("sha256"))
        for number in (1, True, 0.0):
            self.semantic_refusal("0e1b2e", "verify_native_provider",
                                  lambda v, b, d, r, number=number: v.__setitem__("native_invocations", number))

    def test23_archive_plans_remain_metadata_without_member_or_crc_custody(self):
        for prefix, count in (("ad42d6", 428), ("76a146", 795)):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            result = self.semantic_call("verify_archive_plan", value, binding, dependencies, raws)
            self.assertEqual(result["historical_known_blob_records"], count)
            self.assertEqual(result["historical_required_archive_members"], 10)
            self.assertIs(result["archive_plan_only"], True)
            self.assertIs(result["archive_crcs_verified"], False)
            self.assertIs(result["original_archive_acquired_by_this_inspection"], False)
            if binding["constraints"]["guard"] == 37:
                self.assertIn("log_transport_failures", value["original"])
                self.assertNotIn("original_decoded_log_requested", value["original"])
            else:
                self.assertNotIn("log_transport_failures", value["original"])
                self.assertIs(value["original"]["original_decoded_log_requested"], False)

        def refuse_original(prefix, mutate, message):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            mutate(value["original"])
            # Exercise the semantic guard after the independent whole-record join.
            binding["constraints"]["original"] = copy.deepcopy(value["original"])
            with self.assertRaisesRegex(ValueError, message):
                self.semantic_call("verify_archive_plan", value, binding, dependencies, raws)

        refuse_original("ad42d6", lambda o: o.pop("log_transport_failures"), "Original37")
        refuse_original("ad42d6", lambda o: o.__setitem__("original_decoded_log_requested", False),
                        "Original37")
        for malformed in (None, True, 0, "missing", {}, {"bytes": True},
                          {"bytes": 1, "sha256": "0" * 64, "git_blob": "not-a-digest"}):
            refuse_original("ad42d6", lambda o, bad=malformed: o.__setitem__("log_transport_failures", bad),
                            "Malformed")
        refuse_original("76a146", lambda o: o.pop("original_decoded_log_requested"), "Original38")
        for malformed in (True, 0, 1, None, "false", {}, []):
            refuse_original("76a146",
                            lambda o, bad=malformed: o.__setitem__("original_decoded_log_requested", bad),
                            "Original38")
        failure_pin = self.value("ad42d6")["original"]["log_transport_failures"]
        refuse_original("76a146", lambda o: o.__setitem__("log_transport_failures", failure_pin),
                        "Original38")

    def test24_archive_original_run_digest_url_and_required_member_domain_refuse_drift(self):
        for change in (
            lambda v, b, d, r: v["original"].__setitem__("run_id", v["original"]["run_id"] + 1),
            lambda v, b, d, r: v["artifact"].__setitem__("digest", "sha256:" + "0" * 64),
            lambda v, b, d, r: v["artifact"].__setitem__("archive_download_url", "https://example.invalid/zip"),
            lambda v, b, d, r: v["required_members"].pop(),
        ):
            self.semantic_refusal("ad42d6", "verify_archive_plan", change)

    def test25_archive_planning_flags_cannot_be_promoted_to_execution_or_custody(self):
        for change in (
            lambda v, b, d, r: v["scope"].__setitem__("original_decoded_log_acquired", True),
            lambda v, b, d, r: v["scope"].__setitem__("source_provider_type_compiler_invocations", 1),
            lambda v, b, d, r: v["scope"].__setitem__("archive_acquisitions_max", 2),
            lambda v, b, d, r: v.__setitem__("status", "PASS"),
            lambda v, b, d, r: v["limits"].__setitem__("total_uncompressed_bytes", 536870913),
        ):
            self.semantic_refusal("76a146", "verify_archive_plan", change)

    def test26_known_blob_records_reject_duplicates_partial_pins_and_boolean_sizes(self):
        for change in (
            lambda v, b, d, r: v["known_existing_blobs"].__setitem__(1, copy.deepcopy(v["known_existing_blobs"][0])),
            lambda v, b, d, r: v["known_existing_blobs"][0].pop("sha256"),
            lambda v, b, d, r: v["known_existing_blobs"][0].__setitem__("bytes", True),
        ):
            self.semantic_refusal("ad42d6", "verify_archive_plan", change)

    def test27_guard37_and_guard38_preserve_all_source_type_and_audit_counts(self):
        for prefix, sources, types, audits in (("b5c410", 18, 70, 57), ("e93cdc", 10, 20, 17)):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            result = A.verify_guard_control(value, binding, dependencies)
            self.assertEqual(result["historical_planned_sources"], sources)
            self.assertEqual(result["historical_planned_public_types"], types)
            self.assertEqual(result["historical_planned_ordered_axioms"], audits)
            self.assertIs(result["recorded_separate_official_checker"], False)

    def test28_guard_resources_retry_official_checker_and_count_types_stay_strict(self):
        for change in (
            lambda v, b, d, r: v["limits"].__setitem__("jobs", True),
            lambda v, b, d, r: v["limits"].__setitem__("timeout_seconds", 1201),
            lambda v, b, d, r: v.__setitem__("separate_official_object_checker", True),
            lambda v, b, d, r: v.__setitem__("automatic_retry_allowed", True),
            lambda v, b, d, r: v["counts"].__setitem__("new_guard_sources", 18.0),
        ):
            self.semantic_refusal("b5c410", "verify_guard_control", change)

    def test29_copied_cache_partition_and_recorded_fresh_objects_keep_exact_source_links(self):
        for prefix, copied, fresh in (("d1bfc4", 59, 18), ("3ab38a", 77, 10)):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            result = A.verify_guard_cache(value, binding, dependencies)
            self.assertEqual(result["historical_copied_objects"], copied)
            self.assertEqual(result["historical_recorded_new_guard_objects"], fresh)
            self.assertIs(result["fresh_object_records_are_original_claims_only"], True)
            self.assertIs(result["original_outcomes_require_separate_adoption_records"], True)
        for change in (
            lambda v, b, d, r: v["restored_rows"].pop(),
            lambda v, b, d, r: v["verified_new_guard_objects"][0]["fresh"]["source"].__setitem__("bytes", 1),
            lambda v, b, d, r: v.__setitem__("restored_provider_compiler_invocations", 1),
        ):
            self.semantic_refusal("d1bfc4", "verify_guard_cache", change)

    def test30_complete_guard_selection_driver_and_audit_links_refuse_drift(self):
        for change in (
            lambda v, b, d, r: d["selection"]["build_order"][0]["audits"].append("Unexpected.audit"),
            lambda v, b, d, r: v["build_order"][0]["public_type_audit"]["source"].__setitem__("bytes", 1),
            lambda v, b, d, r: v["build_order"].reverse(),
            lambda v, b, d, r: v["public_type_audits_by_module"].pop(next(iter(v["public_type_audits_by_module"]))),
        ):
            self.semantic_refusal("b5c410", "verify_guard_control", change)


    def test31_guard37_data_inverse_reconstructs_both_complete_original_byte_streams(self):
        value, binding, dependencies, raws = self.semantic_inputs("a017765")
        result = A.verify_inverse(value, binding, dependencies, raws)
        self.assertIs(result["complete_data_forward_inverse"], True)
        self.assertIs(result["complete_data_reverse_inverse"], True)
        forward = A.A.apply_guard32(dependencies["before"], value["changes"])
        backward = A.A.apply_guard32(dependencies["after"], value["changes"], True)
        self.assertEqual(A.A.json_bytes(forward), raws["after"])
        self.assertEqual(A.A.json_bytes(backward), raws["before"])
        self.assertIs(result["data_inverse_native_execution"], False)

    def test32_data_inverse_requires_all_fields_key_order_and_exact_preimages(self):
        for change in (
            lambda v, b, d, r: v["changes"]["fields"].pop("schema"),
            lambda v, b, d, r: v["changes"]["before_keys"].append(v["changes"]["before_keys"][0]),
            lambda v, b, d, r: v["changes"]["fields"].__setitem__("schema", {"op": "added", "value": 1}),
            lambda v, b, d, r: d.__setitem__("before", dict(reversed(list(d["before"].items())))),
            lambda v, b, d, r: r.__setitem__("after", r["after"] + b"\n"),
        ):
            self.semantic_refusal("a017765", "verify_inverse", change)

    def test33_inverse_schema_codec_execution_and_both_direction_flags_are_fixed(self):
        for change in (
            lambda v, b, d, r: v.__setitem__("name", "selection"),
            lambda v, b, d, r: v.__setitem__("execution", True),
            lambda v, b, d, r: v.__setitem__("reverse_exact", False),
            lambda v, b, d, r: v.__setitem__("forward_exact", 1),
            lambda v, b, d, r: v["codec"].__setitem__("bytes", v["codec"]["bytes"] + 1),
        ):
            self.semantic_refusal("a017765", "verify_inverse", change)

    def test34_all_six_ffba_prepared_and_frozen_records_remain_nonexecuting_metadata(self):
        for prefix, count in (("f893c2", 5), ("dbccef", 5), ("144627", 5),
                              ("4db320", 5), ("0a18cc", 2), ("a5b8db", 2)):
            value, binding, dependencies, raws = self.semantic_inputs(prefix)
            result = A.verify_ffba(value, binding, dependencies)
            self.assertEqual(result["historical_planned_sources"], count)
            self.assertEqual(result["historical_manifest_status"], value["status"])
            self.assertEqual(result["historical_continuation_proposal"], count == 5)
            self.assertIs(result["current_continuation_authority"], False)

    def test35_ffba_source_order_counts_audits_and_selected_edges_are_complete(self):
        for change in (
            lambda v, b, d, r: d["selection"]["source_order"].reverse(),
            lambda v, b, d, r: d["selection"]["provider_counts"].__setitem__("selected", True),
            lambda v, b, d, r: v["source_selection"]["inline_audit_vector"].__setitem__(0, 2),
            lambda v, b, d, r: v["source_selection"]["selected_target_dependencies"][0].__setitem__("dependency_index", 5),
        ):
            self.semantic_refusal("f893c2", "verify_ffba", change)
        self.semantic_refusal("0a18cc", "verify_ffba",
                              lambda v, b, d, r: d["selection"]["ordered_sources"].reverse())

    def test36_source_peer_closure_and_copied_provider_counts_never_imply_native_pass(self):
        for change in (
            lambda v, b, d, r: d["selection"]["source_order"][0]["source_review"].__setitem__("status", "PASS"),
            lambda v, b, d, r: d["selection"]["actions"].__setitem__("native", 1),
            lambda v, b, d, r: v["provider_policy"].__setitem__("accepted_source_replays", 1),
            lambda v, b, d, r: v["limits"].__setitem__("threads", True),
        ):
            self.semantic_refusal("f893c2", "verify_ffba", change)
        self.semantic_refusal("0a18cc", "verify_ffba",
                              lambda v, b, d, r: d["selection"].__setitem__("activation", True))


    def test37_original_target6_proposed_target3_is_the_sole_blocked_source_continuation(self):
        value, binding, dependencies, raws = self.semantic_inputs("f893c2")
        selected = A.verify_ffba_dependency(value, dependencies["selection"], binding)
        self.assertIsNone(A.verify_continuation(value, selected, binding))
        policy = value["zero_entry_continuation_policy"]
        contract = policy["source_contracts"][0]
        self.assertEqual(policy["continued_target_indices"], [3])
        self.assertEqual(policy["fresh_target_indices"], [1, 2, 4, 5])
        self.assertEqual(contract["original_target_index"], 6)
        self.assertEqual(contract["current_target_index"], 3)
        self.assertEqual(contract["original_summary_row"]["status"], "UNENTERED_BLOCKED")
        self.assertEqual(contract["original_summary_row"]["invocations"], 0)
        self.assertEqual(A.B.identity(contract["original_binding_full_utf8"].encode("utf-8")),
                         A.B.content_pin(contract["original_binding_identity"]))

    def test38_blocked_source_cannot_be_relabelled_rejected_pass_recursive_or_retried(self):
        for change in (
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0]["original_summary_row"].__setitem__("status", "COMPILATION_REJECTED"),
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0]["original_summary_row"].__setitem__("status", "PASS"),
            lambda v, b, d, r: v["zero_entry_continuation_policy"].__setitem__("recursive_continuation", True),
            lambda v, b, d, r: v["zero_entry_continuation_policy"].__setitem__("old_run_retry", True),
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0].__setitem__(
                "proposed_once_only_continuation_path",
                v["zero_entry_continuation_policy"]["source_contracts"][0]["original_global_path"]),
            lambda v, b, d, r: v["zero_entry_continuation_policy"]["source_contracts"][0].__setitem__(
                "original_binding_full_utf8",
                v["zero_entry_continuation_policy"]["source_contracts"][0]["original_binding_full_utf8"] + "\n"),
        ):
            self.semantic_refusal("f893c2", "verify_ffba", change)

    def test39_exact_parent_prefix_old_tables_and_all_314_prior_methods_remain_literal(self):
        raw = A.B.read_regular(TOOLS, "audit_fixed210_manifests.py", PARENT_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), PARENT_AFTER)
        self.assertTrue(raw.endswith(DISPATCH_SUFFIX))
        self.assertEqual(A.B.identity(raw[:-len(DISPATCH_SUFFIX)]), PARENT_BEFORE)
        for name, pin in OLD_TABLES.items():
            data = A.B.read_regular(TOOLS, name, pin["bytes"])
            self.assertEqual(A.B.identity(data), pin)
        count = 0
        for name, pin, expected in OLD_TESTS:
            data = A.B.read_regular(TOOLS / "tests", name, pin["bytes"])
            self.assertEqual(A.B.identity(data), pin)
            tree = ast.parse(data.decode("utf-8"))
            methods = [node.name for node in ast.walk(tree)
                       if isinstance(node, ast.FunctionDef) and node.name.startswith("test")]
            self.assertEqual(len(methods), expected, name)
            count += expected
        self.assertEqual(count, 314)
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE, A.MAX_NODES, A.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))
        self.assertEqual((P.MAX_BODY, P.MAX_TABLE, P.MAX_NODES, P.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))

    def test40_whole_dispatcher_and_helpers_parse_import_without_process_or_network(self):
        for name in ("audit_checkpoints.py", "audit_fixed_interval_manifests.py",
                     "audit_fixed177_manifests.py", "audit_fixed176_manifests.py",
                     "audit_fixed210_manifests.py", "audit_fixed132_manifests.py"):
            raw = A.B.read_regular(TOOLS, name, 300000)
            compile(ast.parse(raw.decode("utf-8")), name, "exec")
            self.assertIsNotNone(importlib.import_module(name[:-3]))
        for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":Infinity}'):
            with self.assertRaises(ValueError):
                A.F.strict(raw)
        with mock.patch("subprocess.run", side_effect=AssertionError("No process")), \
             mock.patch("subprocess.Popen", side_effect=AssertionError("No process")), \
             mock.patch("urllib.request.urlopen", side_effect=AssertionError("No request")), \
             mock.patch("socket.create_connection", side_effect=AssertionError("No network")):
            self.accepted(*self.call("27e5525", public=True))
            self.accepted(*self.call("ad42d6", public=True))
        rows = []
        self.assertIsNone(P.inspect("research/unrelated/MANIFEST.json", {"schema": "unrelated"},
                                    rows, root=self.root))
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
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed132ManifestTests)
    if len(names) != 40 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty fixed132 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed132ManifestTests)
    expected = [test.id() for test in suite]
    result = unittest.TextTestRunner(verbosity=2, resultclass=TrackingResult).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 40
                and result.started_ids == expected and result.passed_ids == expected
                and not result.failures and not result.errors and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses)
    report = {"schema": "p196.fixed132-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "whole_original_bodies": 27, "whole_original_bytes": 11838219,
              "automatic_bodies": 19, "automatic_original_roles": 25,
              "nonautomatic_selection_bodies": 7, "local_dependencies": 5,
              "literal_prior_methods": 314, "native_execution": False,
              "external_payload_acquisition": False, "current_authority": None}
    encoded = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    if len(encoded) > 16 * 1024 * 1024:
        raise ValueError("Finite complete test report exceeded; full stderr remains diagnostic evidence")
    if args.evidence:
        path = Path(args.evidence)
        path.write_bytes(encoded)
        if path.read_bytes() != encoded:
            raise ValueError("Complete test report readback")
    print("FIXED132_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
