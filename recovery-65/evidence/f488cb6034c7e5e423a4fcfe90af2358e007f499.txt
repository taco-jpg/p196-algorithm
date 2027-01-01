"""Forty exact fixed127 historical-role cases; no network or native execution."""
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
import audit_fixed127_manifests as A
import audit_fixed132_manifests as P
import audit_fixed_interval_manifests as I

FIXTURES = None
FIXTURE_PIN = json.loads("{\"bytes\":6491,\"sha256\":\"3d1270c0690e1f194f5431677b276d900b4da78c0761b4f06b501ed824b39a42\",\"git_blob\":\"97c62626ab378868c4eddae2f71fd9ee7f972a7e\"}")
PARENT_BEFORE = json.loads("{\"bytes\":76715,\"sha256\":\"9f6a731f5e8d9708e89e4ca01aac7bcc3ef71211ec8db1525abf7e4e6317099b\",\"git_blob\":\"7a061d7dd5afc7561fa18c5663a459b7c882e1c1\"}")
PARENT_AFTER = json.loads("{\"bytes\":77632,\"sha256\":\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\",\"git_blob\":\"35cb2e2af5045e3dc1ddf3c47695df652d119594\"}")
DISPATCH_SUFFIX = "\n\n# The complete fixed132 inspector above remains literal.\n_fixed132_inspect = inspect\n\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    result = _fixed132_inspect(name, value, rows, root=root, validator_role=validator_role)\n    if result is not None:\n        return result\n    import audit_fixed127_manifests as extension\n    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\n\n\n# Exact fixed179 roles precede older shared-schema dispatch; all earlier code stays literal.\n_fixed127_chain_inspect = inspect\n\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    import audit_fixed179_manifests as extension\n    if extension.claims(name, value, validator_role):\n        return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\n    return _fixed127_chain_inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
OLD_TABLES = json.loads("{\"fixed_original_manifest_bindings.json\":{\"bytes\":332528,\"sha256\":\"b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6\",\"git_blob\":\"668fd69c1bce5c475fdb5017c77014af8919a9ad\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"},\"fixed51_manifest_bindings.json\":{\"bytes\":192487,\"sha256\":\"945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907\",\"git_blob\":\"60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8\"},\"fixed99_manifest_bindings.json\":{\"bytes\":464602,\"sha256\":\"ab3511c86552af3ea3f78f3f2a7d23c07badd3d9c25c4c71d72037714a9f5d0e\",\"git_blob\":\"08d7aed30883d6a57fa321840026206d40f53134\"},\"fixed99_ffba_manifest_bindings.json\":{\"bytes\":497451,\"sha256\":\"84def7d205c6d0282b36e32fc8b4b6e6315fb9309f8073703479468c6684eece\",\"git_blob\":\"0d88c0097174371a2625402531c00c564721c917\"},\"fixed177_manifest_bindings.json\":{\"bytes\":309938,\"sha256\":\"9cd4e72b3c0a4fa702e337ed138d4018636bd69029d42006e96e26cafc15d616\",\"git_blob\":\"bc91cee61aa9309b6647ba64708ac7925a784b93\"},\"fixed176_manifest_bindings.json\":{\"bytes\":385770,\"sha256\":\"dd0506f68398f2e68bc82cf354b2e722f027c3c83d4c234dd5e6fc758c52d706\",\"git_blob\":\"e560f87e22c27d9e25209beb4cac10012282de22\"},\"fixed210_manifest_bindings.json\":{\"bytes\":400900,\"sha256\":\"e581346abf8848136abc37299a2e12afebc1da69a6d461817f23b78b8afb97aa\",\"git_blob\":\"eb504d07df01eeb83da90cc7ae3feddcc9f3b8dc\"},\"fixed132_manifest_bindings.json\":{\"bytes\":316287,\"git_blob\":\"647260771d79b9b444e7c01d023eed71ec566511\",\"sha256\":\"e3432664e1a472fffc0ecefc9ca099507a288616a055c653c47a811e3ef0d54f\"}}")
OLD_TESTS = json.loads("[[\"test_audit_fixed_interval_manifests.py\",{\"bytes\":20404,\"sha256\":\"4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c\",\"git_blob\":\"9b29f60ba17990470adf30ffd5e0cd48407bc9ee\"},66],[\"test_audit_fixed51_manifests.py\",{\"bytes\":26212,\"sha256\":\"2d90bfb0dd816b5667a2847f3507b3ddf7b52849a87c9c0b00286638264c3b14\",\"git_blob\":\"1d07c83520bd3c67f4d068bc06ec19fec222d05e\"},40],[\"test_audit_fixed99_manifests.py\",{\"bytes\":31300,\"sha256\":\"c7bc5f3b26c55890c2f6bbdbc470cadbbb7a957286d08f84f09687536c34ef75\",\"git_blob\":\"d00019fcb18e1389fb7b1e7e3bbabff20035f69a\"},40],[\"test_audit_fixed99_ffba_manifests.py\",{\"bytes\":38397,\"sha256\":\"7d983410172527fe8124a64aa365265c6d9ce0d226dd1865095721b35c1fa202\",\"git_blob\":\"ceb3e5072b03886721aa636c5c333024559741e7\"},40],[\"test_audit_fixed177_manifests.py\",{\"bytes\":34036,\"sha256\":\"39b6391051b360a3803c52fdefbe2d83dd5c046b1ca9bdc25481dd80b7337853\",\"git_blob\":\"69bf1d2462e229cbd76317e8cedfaf1aeb4fd506\"},40],[\"test_audit_fixed176_manifests.py\",{\"bytes\":43908,\"sha256\":\"6b913a05f3c2c74f70be3b13316e0fb134429cb9569e9176cec286caadc2972d\",\"git_blob\":\"643f0646042b7b45350072ee589d0491b932d11d\"},40],[\"test_audit_fixed210_manifests.py\",{\"bytes\":55258,\"sha256\":\"24642b12a9dccb209fd2d723886f590b38bf5292175b4db24d7932c9de24eda7\",\"git_blob\":\"06b8254ac194a120314f62209f1128e764af346c\"},48],[\"test_audit_fixed132_manifests.py\",{\"bytes\":43021,\"sha256\":\"e59a6c45eb856559c0ba223b60099ac9b6d612054e04ffd7c5250cdc0dd914ae\",\"git_blob\":\"b753b38885d15e774d05e8fda4a767118b6b9510\"},40]]")
CURRENT_PINS = json.loads("{\"audit_fixed127_manifests.py\":{\"bytes\":55672,\"sha256\":\"05a3240b07e03506da84c182a98dd48854f8077858e48b24a78719a11e96063a\",\"git_blob\":\"94a2ee13cc1dcac8ca3dd997d50b4d185aa9e74d\"},\"fixed127_manifest_bindings.json\":{\"bytes\":139913,\"sha256\":\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\",\"git_blob\":\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\"},\"audit_fixed132_manifests.py\":{\"bytes\":77632,\"sha256\":\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\",\"git_blob\":\"35cb2e2af5045e3dc1ddf3c47695df652d119594\"}}")
_UNSET = object()


class Fixed127ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        cls.document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        cls.records = {r["identity"]["git_blob"]: r
                       for r in cls.document["manifests"] + cls.document["dependencies"]}
        for row in cls.document["nonautomatic"]:
            cls.records.setdefault(row["identity"]["git_blob"], row)
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            body = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.F.equal(A.B.identity(body), FIXTURE_PIN):
                raise ValueError("Whole exact fixed127 fixture index")
            value = A.F.strict(body)
            if value["schema"] != "p196.fixed127.exact-fixtures.v1" or len(value["files"]) != 20:
                raise ValueError("Twenty whole fixed127 fixture bodies")
            for row in value["files"]:
                pin = A.exact_pin(row["identity"])
                raw = A.B.read_regular(index.parent, row["file"], pin["bytes"])
                if not A.F.equal(A.B.identity(raw), pin) or pin["git_blob"] in cls.raw:
                    raise ValueError("Duplicate or changed original fixture")
                cls.raw[pin["git_blob"]] = raw
        else:
            for blob, row in cls.records.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.records):
            raise ValueError("Exact complete twenty-body fixture domain")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Whole original fixture changed")

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed127-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def binding(self, prefix):
        rows = [r for blob, r in self.table.items() if blob.startswith(prefix)]
        self.assertEqual(len(rows), 1, prefix)
        return rows[0]

    def value(self, prefix):
        binding = self.binding(prefix)
        return A.F.strict(self.raw[binding["identity"]["git_blob"]])

    def put(self, name, raw):
        self.assertTrue(A.B.safe_path(name))
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        self.assertEqual(path.read_bytes(), raw)
        return path

    def install(self, prefix, *, role=None, source_view=False, name=None, raw=None):
        binding = self.binding(prefix)
        role = role or binding["original_roles"][0]
        selected = name or (role if source_view else binding["canonical_path"])
        self.put(selected, self.raw[binding["identity"]["git_blob"]] if raw is None else raw)
        for link in binding.get("links", []):
            path = link["original_paths"][role] if source_view else link["canonical_path"]
            self.put(path, self.raw[link["identity"]["git_blob"]])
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
        result = (I.inspect if public else A.inspect)(
            selected, self.value(prefix) if value is None else value, rows,
            root=self.root, validator_role=actual_role)
        return result, rows

    def accepted(self, result, rows):
        self.assertEqual(result["status"], "inspected", str(result))
        self.assertEqual(len(rows), 1)
        for key in ("current_compilation_claimed", "native_acceptance", "proof_promotion",
                    "runtime_authority_granted", "source_or_object_execution",
                    "external_payloads_rehashed", "current_origin_profile_admitted"):
            self.assertIs(result[key], False)
        self.assertEqual(result["current_official_replay_credit"], 0)
        self.assertEqual(result["native_invocations"], 0)

    def refused(self, result, rows):
        self.assertEqual(result["status"], "needs-schema-review", str(result))
        self.assertTrue(result["errors"])
        self.assertEqual(rows, [])
        self.assertIs(result["native_acceptance"], False)

    def semantic_inputs(self, prefix):
        binding = copy.deepcopy(self.binding(prefix))
        name = self.install(prefix)
        value = self.value(prefix)
        dependencies, receipts = A.local_dependencies(
            self.root, name, binding["original_roles"][0], binding, self.table, value)
        self.assertEqual(len(receipts), len(binding.get("links", [])))
        return value, binding, dependencies

    def semantic_refusal(self, prefix, function, change, linked=False):
        value, binding, dependencies = self.semantic_inputs(prefix)
        change(value, binding, dependencies)
        with self.assertRaises((ValueError, TypeError, KeyError, IndexError, AttributeError)):
            if linked:
                function(value, binding, dependencies)
            else:
                function(value, binding)

    def test01_exact_sixteen_bodies_twenty_roles_and_twenty_complete_fixtures(self):
        self.assertEqual(len(A.EXPECTED), 16)
        self.assertEqual(len(A.ROLE_BODIES), 20)
        self.assertEqual(len(A.LOCAL), 2)
        self.assertEqual(len(self.raw), 20)
        self.assertEqual(sum(map(len, self.raw.values())), 1975044)
        self.assertEqual(sum(len(r["original_roles"]) for r in A.NONAUTOMATIC), 5)
        self.assertIs(self.document["selection"]["aggregate_origin_profile_selected"], False)
        self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE)), A.DATA_PIN)

    def test02_every_current_payload_and_exact_original_role_is_authenticated(self):
        for blob, binding in A.EXPECTED.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role)
                    self.accepted(result, rows)
                    self.assertIs(result["current_payload_authenticated"], True)
                    self.assertIs(result["historical_source_view"], False)
                    self.assertEqual(result["original_manifest_identity"], binding["identity"])

    def test03_every_original_source_view_is_distinct_from_current_membership(self):
        for blob, binding in A.EXPECTED.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True)
                    self.accepted(result, rows)
                    self.assertIs(result["current_payload_authenticated"], False)
                    self.assertIs(result["historical_source_view"], True)
                    self.assertFalse((self.root / binding["canonical_path"]).exists())

    def test04_complete_public_dispatcher_chain_reaches_all_sixteen_exact_bodies(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                self.accepted(*self.call(blob, public=True))

    def test05_original_success_does_not_make_an_absent_current_payload_valid(self):
        result, rows = self.call("bf3cb", source_view=True)
        self.accepted(result, rows)
        self.refused(*self.call("bf3cb", installed=True))
        self.assertIs(result["current_payload_authenticated"], False)

    def test06_current_path_never_supplies_a_missing_or_null_original_role(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                self.refused(*self.call(blob, role=None))
                binding = self.binding(blob)
                self.install(blob)
                rows = []
                result = A.inspect(binding["canonical_path"], self.value(blob), rows, root=self.root)
                self.refused(result, rows)

    def test07_wrong_role_or_arbitrary_current_rename_is_refused(self):
        for prefix in ("03e6c", "d9b41", "c59d1"):
            self.refused(*self.call(prefix, role="research/unselected/MANIFEST.json"))
            self.refused(*self.call(prefix, name="research/renamed/MANIFEST.json"))

    def test08_changed_whole_bytes_trailing_byte_and_wrong_body_are_refused(self):
        for prefix in ("a017fd", "03e6c", "5ba274", "c59d1"):
            binding = self.binding(prefix)
            raw = self.raw[binding["identity"]["git_blob"]]
            self.refused(*self.call(prefix, raw=raw + b"\n"))
            self.refused(*self.call(prefix, raw=raw.replace(b"{", b"[", 1)))
        self.refused(*self.call("d9b41", raw=self.raw[self.binding("65b4d")["identity"]["git_blob"]]))

    def test09_typed_parsed_join_rejects_bool_float_values_and_accepts_key_order(self):
        value = self.value("bf3cb")
        self.accepted(*self.call("bf3cb", value=dict(reversed(list(value.items())))))
        for altered in (True, 6.0, 7):
            wrong = copy.deepcopy(value)
            wrong["counts"]["new_sources"] = altered
            self.refused(*self.call("bf3cb", value=wrong))

    def test10_local_dependencies_require_the_exact_original_and_current_views(self):
        for prefix in ("97e4b", "d9b41", "5ba274", "65b4d", "06cde"):
            for source_view in (False, True):
                binding = self.binding(prefix)
                self.install(prefix, source_view=source_view)
                link = binding["links"][0]
                path = link["original_paths"][binding["original_roles"][0]] if source_view else link["canonical_path"]
                (self.root / path).unlink()
                self.refused(*self.call(prefix, installed=True, source_view=source_view))

    def test11_changed_local_selection_or_peer_input_bytes_are_refused(self):
        for prefix in ("97e4b", "d9b41", "65b4d"):
            self.install(prefix)
            link = self.binding(prefix)["links"][0]
            path = self.root / link["canonical_path"]
            path.write_bytes(path.read_bytes() + b" ")
            self.refused(*self.call(prefix, installed=True))

    def test12_symlink_payload_and_parent_are_refused(self):
        prefix = "c59d1"
        selected = self.install(prefix)
        path = self.root / selected
        raw = path.read_bytes()
        path.unlink()
        actual = self.put("outside.json", raw)
        path.symlink_to(actual)
        self.refused(*self.call(prefix, installed=True))
        path.unlink()
        parent = path.parent
        parent.rmdir()
        elsewhere = self.root / "external-directory"
        elsewhere.mkdir()
        (elsewhere / path.name).write_bytes(raw)
        parent.symlink_to(elsewhere, target_is_directory=True)
        self.refused(*self.call(prefix, installed=True))

    def test13_table_path_identity_role_field_and_count_changes_fail_closed(self):
        for change in (
            lambda v: v["manifests"].pop(),
            lambda v: v["manifests"][0]["identity"].__setitem__("bytes", True),
            lambda v: v["manifests"][0].__setitem__("canonical_path", "research/other/MANIFEST.json"),
            lambda v: v["manifests"][0]["original_roles"].append("research/other/MANIFEST.json"),
            lambda v: v["manifests"][0]["constraints"].__setitem__("extra", True),
            lambda v: v["selection"].__setitem__("aggregate_origin_profile_selected", True),
            lambda v: v["nonautomatic"][0].__setitem__("automatic_manifest_admission", True),
        ):
            table = copy.deepcopy(self.document)
            change(table)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                A.validate_table(table)

    def test14_selected_roles_cannot_gain_unknown_schema_status_or_fields(self):
        for prefix in ("03e6c", "bf3cb", "5ba274", "efb0ee"):
            for field, altered in (("schema", "unselected"), ("status", "PASS"), ("unknown", 0)):
                value = self.value(prefix)
                value[field] = altered
                self.refused(*self.call(prefix, value=value))
        rows = []
        self.assertIsNone(A.inspect("research/unselected/MANIFEST.json", {"schema": "unselected"}, rows, root=self.root))
        self.assertEqual(rows, [])

    def test15_all_four_nonautomatic_selections_keep_their_existing_data_scope(self):
        for record in A.NONAUTOMATIC:
            raw = self.raw[record["identity"]["git_blob"]]
            self.assertIsInstance(A.F.strict(raw), dict)
            for role in record["original_roles"]:
                for name in (role, record["canonical_path"]):
                    self.put(name, raw)
                    rows = []
                    self.assertIsNone(A.inspect(name, A.F.strict(raw), rows, root=self.root, validator_role=role))
                    self.assertEqual(rows, [])

    def test16_clock2_new_copy_delegates_literal_validator_and_old_role_remains_prior_owned(self):
        result, rows = self.call("a017fd", public=True)
        self.accepted(result, rows)
        self.assertEqual(result["legacy_original_role_preserved"], A.LEGACY_CLOCK_ROLE)
        self.assertIs(result["new_copied_role_only"], True)
        self.assertEqual(result["complete_nested_identity_fields"], 355)
        binding = self.binding("a017fd")
        rows = []
        self.assertIsNone(A.inspect(binding["canonical_path"], self.value("a017fd"), rows,
                                    root=self.root, validator_role=A.LEGACY_CLOCK_ROLE))
        self.assertEqual(rows, [])
        prior = I.inspect(binding["canonical_path"], self.value("a017fd"), rows,
                          root=self.root, validator_role=A.LEGACY_CLOCK_ROLE)
        self.assertEqual(prior["status"], "inspected", str(prior))
        self.assertEqual(len(rows), 1)
        self.assertNotEqual(rows[0]["role"], "fixed127-original-manifest-byte-custody")

    def test17_clock2_original_null_anchor_is_not_completed_or_substituted(self):
        value, binding, _ = self.semantic_inputs("a017fd")
        self.assertIs(value["original_links"]["object_sha256_authority"]["known_anchor"]["sha256"], None)
        for bad in ("0" * 64, False, 0):
            changed = copy.deepcopy(value)
            changed["original_links"]["object_sha256_authority"]["known_anchor"]["sha256"] = bad
            with self.assertRaises((ValueError, TypeError)):
                A.typed_census(changed, binding)
        changed = copy.deepcopy(value)
        changed["original_links"]["object_sha256_authority"]["known_anchor"]["bytes"] += 1
        with self.assertRaises(ValueError):
            A.typed_census(changed, binding)

    def test18_native154_207_copied_providers_and_one_pending_supplier_are_metadata(self):
        value, binding, dependencies = self.semantic_inputs("03e6c")
        result = A.verify_metadata(value, binding, dependencies)
        self.assertEqual(result["historical_provider_records"], 207)
        self.assertEqual(result["historical_pending_records"], 1)
        self.assertEqual(result["historical_target_closures"], 0)
        self.assertIs(result["pending_or_failed_versions_not_promoted"], True)
        self.assertEqual(result["provider_execution_credit"], 0)
        self.assertFalse(result["historical_ledger_lacks_sha256"])

    def test19_pending_native_supplier_and_native_zero_cannot_be_promoted(self):
        for change in (
            lambda v, b, d: v.__setitem__("native_calls", 1),
            lambda v, b, d: v.__setitem__("native_calls", False),
            lambda v, b, d: v["pending"][0].__setitem__("object", v["accepted"][0]["object"]),
            lambda v, b, d: v["pending"][0].__setitem__("module", v["accepted"][0]["module"]),
        ):
            self.semantic_refusal("03e6c", A.G.verify_native_provider, change)

    def test20_every_native_locator_is_typed_and_empty_or_duplicate_domains_refuse(self):
        value, binding, _ = self.semantic_inputs("03e6c")
        count = 0
        for row in value["accepted"]:
            for side in ("source", "object"):
                locators = row["locators"][side]
                if isinstance(locators, dict):
                    locators = [locators]
                for locator in locators:
                    self.assertIsInstance(A.G.verify_provider_locator(locator, row, side), str)
                    count += 1
        self.assertGreaterEqual(count, 414)
        for change in (
            lambda v, b, d: v["accepted"][0]["locators"].__setitem__("source", []),
            lambda v, b, d: v["accepted"][0]["locators"].pop("object"),
            lambda v, b, d: v["accepted"][1].__setitem__("module", v["accepted"][0]["module"]),
        ):
            self.semantic_refusal("03e6c", A.G.verify_native_provider, change)


    def test21_both_original_literal_part_records_preserve_complete_metadata(self):
        for prefix, total in (("d27399", 7917269), ("f4bcf7", 7926456)):
            value, binding, _ = self.semantic_inputs(prefix)
            result = A.verify_literal_parts(value, binding)
            self.assertEqual(result["historical_literal_parts"], 12)
            self.assertEqual(result["historical_whole_identity"]["bytes"], total)
            self.assertIs(result["whole_create_acknowledged_in_original"], True)
            self.assertIs(result["whole_direct_http_readback_claimed"], False)
            self.assertIs(result["part_payloads_read_or_reassembled_here"], False)
            self.accepted(*self.call(prefix, public=True))

    def test22_literal_parts_reject_gaps_reordering_boolean_offsets_and_wrong_lengths(self):
        for change in (
            lambda v, b, d: v["parts"].reverse(),
            lambda v, b, d: v["parts"][1].__setitem__("start_bytes", 0),
            lambda v, b, d: v["parts"][0].__setitem__("index", False),
            lambda v, b, d: v["parts"][0]["pin"].__setitem__("bytes", 1),
            lambda v, b, d: v["parts"][-1].__setitem__("end_utf16", v["parts"][-1]["end_utf16"] + 1),
            lambda v, b, d: v["parts"].pop(),
        ):
            self.semantic_refusal("d27399", A.verify_literal_parts, change)

    def test23_original_part_create_ack_is_not_direct_whole_http_custody(self):
        for change in (
            lambda v, b, d: v.__setitem__("full_blob_http_readback", True),
            lambda v, b, d: v.__setitem__("full_blob_create_sha_confirmed", False),
            lambda v, b, d: v.pop("readback_error"),
            lambda v, b, d: v.__setitem__("status", "PASS"),
        ):
            self.semantic_refusal("d27399", A.verify_literal_parts, change)
        self.semantic_refusal("f4bcf7", A.verify_literal_parts,
                              lambda v, b, d: v.__setitem__("readback_error", "invented"))

    def test24_three_finite196_plans_keep_independent_source_type_and_axiom_totals(self):
        for prefix, count, types, audits, copied in (
            ("bf3cb", 6, 17, 16, 77), ("68898", 5, 16, 16, 91), ("480d14", 4, 16, 15, 94)
        ):
            value, binding, _ = self.semantic_inputs(prefix)
            result = A.verify_finite196(value, binding)
            self.assertEqual(result["historical_planned_sources"], count)
            self.assertEqual(result["historical_planned_public_types"], types)
            self.assertEqual(result["historical_planned_ordered_axioms"], audits)
            self.assertEqual(result["historical_copied_providers"], copied)
            self.assertEqual(result["planned_sources_entered_here"], 0)
            self.assertEqual(result["copied_provider_execution_credit"], 0)

    def test25_finite196_complete_order_counts_and_driver_joins_refuse_changes(self):
        for change in (
            lambda v, b, d: v["counts"].__setitem__("new_sources", True),
            lambda v, b, d: v["counts"].__setitem__("source_bytes", v["counts"]["source_bytes"] + 1),
            lambda v, b, d: v["build_order"].reverse(),
            lambda v, b, d: v["build_order"][0].__setitem__("index", False),
            lambda v, b, d: v["build_order"][0]["source"].__setitem__("bytes", 1),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].__setitem__("public_type_count", 999),
            lambda v, b, d: v["public_type_audits_by_module"].pop(v["build_order"][0]["module"]),
        ):
            self.semantic_refusal("bf3cb", A.verify_finite196, change)

    def test26_finite196_original_runtime_limits_and_no_reexecution_are_required(self):
        for change in (
            lambda v, b, d: v["runtime"].__setitem__("version", "unselected"),
            lambda v, b, d: v["runtime"].__setitem__("official_asset_id", 1),
            lambda v, b, d: v["limits"].__setitem__("jobs", True),
            lambda v, b, d: v["limits"].__setitem__("timeout_seconds", 1201),
            lambda v, b, d: v["preservation"].__setitem__("automatic_native_reexecution", True),
            lambda v, b, d: v["preservation"].__setitem__("old_endpoint_requests", 1),
            lambda v, b, d: v["preservation"].__setitem__("fresh_evidence_only", False),
        ):
            self.semantic_refusal("68898", A.verify_finite196, change)

    def test27_peer_controls_keep_earlier73122_target_distinct_from_later73824(self):
        later = self.binding("bf3cb")["identity"]
        self.assertEqual(later["bytes"], 73824)
        self.assertNotEqual(A.EARLIER_FINITE196["git_blob"], later["git_blob"])
        self.assertEqual(A.EARLIER_FINITE196["bytes"], 73122)
        for prefix in ("97e4b", "0ad7d"):
            value, binding, deps = self.semantic_inputs(prefix)
            result = A.verify_finite_peer(value, binding, deps)
            self.assertEqual(result["historical_peer_target"], A.EARLIER_FINITE196)
            self.assertIs(result["later_installed_manifest_substituted"], False)
            self.assertIs(result["earlier_manifest_payload_rehashed_here"], False)
            self.assertIs(result["whole_executable_peer_or_native_success_inferred"], False)
        self.assertEqual(len(self.binding("97e4b")["links"]), 1)

    def test28_peer_pending_or_original_target_cannot_be_promoted_or_substituted(self):
        for change in (
            lambda v, b, d: v.__setitem__("manifest", self.binding("bf3cb")["identity"]),
            lambda v, b, d: v.__setitem__("status", "PASS"),
            lambda v, b, d: v.__setitem__("comparisons", True),
            lambda v, b, d: v.__setitem__("findings", ["unreviewed"]),
            lambda v, b, d: v.__setitem__("proof_gate_execution", 1),
            lambda v, b, d: d["peer-inputs"].__setitem__("manifest", self.binding("bf3cb")["identity"]),
        ):
            self.semantic_refusal("97e4b", A.verify_finite_peer, change, linked=True)
        self.semantic_refusal("0ad7d", A.verify_finite_peer,
                              lambda v, b, d: v["closures"].pop(), linked=True)

    def test29_archive_recovery_preserves_three_partial_compressed_identities(self):
        value, binding, _ = self.semantic_inputs("bd632")
        result = A.verify_archive_recovery(value, binding)
        self.assertEqual(result["historical_recovery_objects"], 3)
        self.assertIs(result["compressed_identities_lack_sha256"], True)
        self.assertIs(result["external_archive_decode_performed"], False)
        self.assertIs(result["prior_gate_reexecuted"], False)
        self.assertTrue(all(set(r["compressed"]) == {"git_blob", "bytes"} for r in value["items"]))
        self.accepted(*self.call("bd632", public=True))

    def test30_archive_partial_pins_and_zero_authority_cannot_be_completed_or_promoted(self):
        for change in (
            lambda v, b, d: v["items"][0]["compressed"].__setitem__("sha256", "0" * 64),
            lambda v, b, d: v["items"][0]["compressed"].__setitem__("bytes", True),
            lambda v, b, d: v["items"][0].__setitem__("module", "Unqualified"),
            lambda v, b, d: v["items"][0]["archived_receipts"].pop("audit_log"),
            lambda v, b, d: v.__setitem__("prior_gate_reexecution_authorized", True),
            lambda v, b, d: v.__setitem__("lean_invocations_authorized", 1),
            lambda v, b, d: v.__setitem__("ref_updates_from_runner_authorized", False),
        ):
            self.semantic_refusal("bd632", A.verify_archive_recovery, change)

    def test31_exact_ffba_four_and_five_frozen_and_prepared_records_are_distinct(self):
        for prefix, count, prepared, audits in (
            ("d9b41", 4, False, 7), ("5ba274", 4, True, 7),
            ("65b4d", 5, False, 13), ("06cde", 5, True, 13)
        ):
            value, binding, deps = self.semantic_inputs(prefix)
            result = A.verify_ffba(value, binding, deps)
            self.assertEqual(result["historical_planned_sources"], count)
            self.assertEqual(result["historical_planned_ordered_axioms"], audits)
            self.assertIs(result["historical_prepared_version"], prepared)
            self.assertIs(result["required_parent_pass_observed_here"], False)
            self.assertIs(result["current_source_binding_authority"], False)
            self.assertEqual(result["copied_provider_execution_credit"], 0)
            self.accepted(*self.call(prefix, public=True))

    def test32_ffba_whole_local_selection_and_exact_context_are_required(self):
        for prefix in ("d9b41", "65b4d"):
            for change in (
                lambda v, b, d: d["source-selection"]["context"].__setitem__("unexpected", 0),
                lambda v, b, d: d["source-selection"].__setitem__("native_entries", 1),
                lambda v, b, d: v["source_selection"]["authoritative_source_only_selection"].__setitem__("bytes", 1),
                lambda v, b, d: v["review_evidence"]["source_selection"].__setitem__("git_blob", "0" * 40),
            ):
                self.semantic_refusal(prefix, A.verify_ffba, change, linked=True)

    def test33_ffba_exact_four_five_domain_rejects_bool_extra_and_missing_sources(self):
        for prefix in ("5ba274", "06cde"):
            for change in (
                lambda v, b, d: v["source_selection"].__setitem__("source_count", True),
                lambda v, b, d: v["source_selection"].__setitem__("source_count", 6),
                lambda v, b, d: v["source_selection"].__setitem__("native_entries_at_preparation", False),
                lambda v, b, d: d["source-selection"]["selection"].pop(),
            ):
                self.semantic_refusal(prefix, A.verify_ffba, change, linked=True)

    def test34_ffba_complete_source_order_imports_and_audit_order_cannot_drift(self):
        for change in (
            lambda v, b, d: d["source-selection"]["selection"].reverse(),
            lambda v, b, d: d["source-selection"]["selection"][0].__setitem__("index", True),
            lambda v, b, d: v["source_selection"]["source_order"].reverse(),
            lambda v, b, d: v["source_selection"]["source_order"][0]["imports"].append("Unselected.Import"),
            lambda v, b, d: v["source_selection"]["inline_audit_vector"].reverse(),
            lambda v, b, d: d["source-selection"]["ordered_audits"].reverse(),
        ):
            self.semantic_refusal("d9b41", A.verify_ffba, change, linked=True)

    def test35_ffba_parent_pass_is_a_required_plan_edge_not_observed_evidence(self):
        for change in (
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"].clear(),
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"][0].__setitem__("required_status", "PASS"),
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"][0].__setitem__("dependency_index", True),
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"][0].__setitem__("target_index", 3),
            lambda v, b, d: d["source-selection"]["selected_target_dependencies"][0].__setitem__("module", "Other.Module"),
        ):
            self.semantic_refusal("65b4d", A.verify_ffba, change, linked=True)

    def test36_ffba_pending_frozen_and_source_peer_authorities_remain_exact(self):
        for prefix in ("d9b41", "5ba274", "65b4d", "06cde"):
            self.semantic_refusal(prefix, A.verify_ffba,
                                  lambda v, b, d: v["review_evidence"]["source_reviews"][0].__setitem__("status", "PASS"),
                                  linked=True)
        self.semantic_refusal("5ba274", A.verify_ffba,
                              lambda v, b, d: v.__setitem__("status", "ROOT_FROZEN_FOR_ONE_EXECUTION"), linked=True)
        self.semantic_refusal("06cde", A.verify_ffba,
                              lambda v, b, d: v["review_evidence"].__setitem__(
                                  "Root_freeze_review", {"status": "APPROVED"}), linked=True)
        self.semantic_refusal("65b4d", A.verify_ffba,
                              lambda v, b, d: v["review_evidence"]["current_distinct_control_review"].__setitem__(
                                  "status", "PENDING"), linked=True)

    def test37_ffba_copied_provider_list_count_and_limit_distinctions_are_literal(self):
        four, five = self.value("d9b41")["provider_policy"], self.value("65b4d")["provider_policy"]
        self.assertEqual((four["retained_context_only_count"], len(four["retained_context_only_providers"])), (16, 12))
        self.assertEqual((five["retained_context_only_count"], len(five["retained_context_only_providers"])), (12, 12))
        for change in (
            lambda v, b, d: v["provider_policy"].__setitem__("accepted_source_replays", 1),
            lambda v, b, d: v["provider_policy"].__setitem__("full_union_after_all_selected_PASS", 354),
            lambda v, b, d: v["provider_policy"]["compiled_provider_order"].pop(),
            lambda v, b, d: v["provider_policy"]["retained_context_only_providers"].append("New.Module"),
            lambda v, b, d: v["limits"].__setitem__("threads", True),
            lambda v, b, d: v["execution_budget"].__setitem__("target_native_process_maximum", 16),
            lambda v, b, d: v["read_only_route"].__setitem__("API_methods", "POST"),
        ):
            self.semantic_refusal("65b4d", A.verify_ffba, change, linked=True)

    def test38_schemafree_exact_unqualified_dependencies_keep_unresolved4e2_scope(self):
        for prefix in ("c59d1", "efb0ee"):
            value, binding, _ = self.semantic_inputs(prefix)
            result = A.verify_partial_metadata(value, binding)
            pending = result["unresolved_external_dependency"]
            self.assertEqual(pending["reported_git_blob"], "4e2b105e811e57c33045aab134438c7e4e7bd1d0")
            self.assertIsNone(pending["canonical_path"])
            self.assertIsNone(pending["complete_identity"])
            self.assertIs(result["external_dependency_payload_validated"], False)
            self.assertIs(result["current_dependency_route_inferred"], False)
            self.accepted(*self.call(prefix, public=True))
            self.semantic_refusal(prefix, A.verify_partial_metadata,
                                  lambda v, b, d: b["constraints"]["unresolved_external_dependency"].__setitem__(
                                      "canonical_path", "research/invented/manifest.json"))
        neutral = self.value("efb0ee")
        self.assertEqual([r["module"] for r in neutral["exactDependencies"]],
                         ["MultiwallRecharge", "MultiwallCutMacro", "SingletonRelay", "NeutralSingletonRelay"])
        self.assertTrue(all(not A.B.module(r["module"]) for r in neutral["exactDependencies"]))
        for change in (
            lambda v, b, d: v["exactDependencies"][0].__setitem__("module", "OtherName"),
            lambda v, b, d: v["exactDependencies"][0].__setitem__("module", "Other.Module"),
            lambda v, b, d: v["exactDependencies"][0].__setitem__("gitBlob", "0" * 39),
            lambda v, b, d: v["exactDependencies"].reverse(),
            lambda v, b, d: v["verification"].__setitem__("endpoints", True),
        ):
            self.semantic_refusal("efb0ee", A.verify_partial_metadata, change)
        self.semantic_refusal("c59d1", A.verify_partial_metadata,
                              lambda v, b, d: v["modules"][0].__setitem__("officialKernelExit", False))

    def test39_parent_prefix_old_tables_and_all354_prior_methods_remain_literal(self):
        raw = A.B.read_regular(TOOLS, "audit_fixed132_manifests.py", PARENT_AFTER["bytes"])
        self.assertEqual(A.B.identity(raw), PARENT_AFTER)
        self.assertTrue(raw.endswith(DISPATCH_SUFFIX))
        self.assertEqual(A.B.identity(raw[:-len(DISPATCH_SUFFIX)]), PARENT_BEFORE)
        for name, pin in OLD_TABLES.items():
            self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, name, pin["bytes"])), pin)
        count = 0
        for name, pin, expected in OLD_TESTS:
            data = A.B.read_regular(TOOLS / "tests", name, pin["bytes"])
            self.assertEqual(A.B.identity(data), pin)
            methods = [n.name for n in ast.walk(ast.parse(data.decode("utf-8")))
                       if isinstance(n, ast.FunctionDef) and n.name.startswith("test")]
            self.assertEqual(len(methods), expected, name)
            count += expected
        self.assertEqual(count, 354)
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE, A.MAX_NODES, A.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))
        self.assertEqual((P.MAX_BODY, P.MAX_TABLE, P.MAX_NODES, P.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))
        for name, pin in CURRENT_PINS.items():
            self.assertEqual(A.B.identity(A.B.read_regular(TOOLS, name, pin["bytes"])), pin)

    def test40_whole_dispatcher_parse_import_and_strict_json_without_network_or_process(self):
        for name in ("audit_checkpoints.py", "audit_fixed_original_manifests.py",
                     "audit_fixed_interval_manifests.py", "audit_fixed177_manifests.py",
                     "audit_fixed176_manifests.py", "audit_fixed210_manifests.py",
                     "audit_fixed132_manifests.py", "audit_fixed127_manifests.py"):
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
            self.accepted(*self.call("d9b41", public=True))
            self.accepted(*self.call("efb0ee", public=True))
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


def input_snapshot():
    selected = {}
    def add(role, base, name, expected=None):
        if role in selected:
            raise ValueError("Duplicate input snapshot role")
        raw = A.B.read_regular(base, name, 16 * 1024 * 1024)
        actual = A.B.identity(raw)
        if expected is not None and not A.F.equal(actual, expected):
            raise ValueError("Changed selected input: " + role)
        selected[role] = actual
    for name, pin in {**A.DEPENDENCIES, **OLD_TABLES, **CURRENT_PINS}.items():
        add("tools/" + name, TOOLS, name, pin)
    for name, pin, count in OLD_TESTS:
        add("tools/tests/" + name, TOOLS / "tests", name, pin)
    add("tools/tests/test_audit_fixed127_manifests.py", TOOLS / "tests", Path(__file__).name)
    if FIXTURES:
        path = Path(FIXTURES)
        add("fixture-index", path.parent, path.name, FIXTURE_PIN)
        document = A.F.strict(A.B.read_regular(path.parent, path.name, FIXTURE_PIN["bytes"]))
        for row in document["files"]:
            add("fixture/" + row["identity"]["git_blob"], path.parent, row["file"], row["identity"])
    else:
        document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        records = {r["identity"]["git_blob"]: r for r in
                   document["manifests"] + document["dependencies"] + document["nonautomatic"]}
        for blob, row in records.items():
            add("fixture/" + blob, ROOT, row["canonical_path"], row["identity"])
    return selected


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    before_inputs = input_snapshot()
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed127ManifestTests)
    if len(names) != 40 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty fixed127 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed127ManifestTests)
    expected = [test.id() for test in suite]
    result = unittest.TextTestRunner(verbosity=2, resultclass=TrackingResult).run(suite)
    after_inputs, post_input_error = None, None
    try:
        after_inputs = input_snapshot()
    except (OSError, ValueError, TypeError, KeyError, UnicodeError) as error:
        post_input_error = str(error)
    complete = (result.wasSuccessful() and result.testsRun == 40
                and result.started_ids == expected and result.passed_ids == expected
                and not result.failures and not result.errors and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses
                and post_input_error is None and A.F.equal(before_inputs, after_inputs))
    report = {"schema": "p196.fixed127-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "inputs_before": before_inputs, "inputs_after": after_inputs,
              "post_input_error": post_input_error,
              "whole_original_bodies": 20, "whole_original_bytes": 1975044,
              "automatic_bodies": 16, "automatic_original_roles": 20,
              "new_automatic_bodies": 15, "existing_alias_new_roles": 1,
              "nonautomatic_selection_bodies": 4, "nonautomatic_selection_roles": 5,
              "local_dependencies": 2, "literal_prior_methods": 354,
              "native_execution": False, "external_payload_acquisition": False,
              "aggregate_origin_profile_selected": False, "current_authority": None}
    encoded = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    if len(encoded) > 16 * 1024 * 1024:
        raise ValueError("Finite complete test report exceeded; full stderr remains diagnostic evidence")
    if args.evidence:
        path = Path(args.evidence)
        path.write_bytes(encoded)
        if path.read_bytes() != encoded:
            raise ValueError("Complete test report readback")
    print("FIXED127_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
