"""Forty-eight exact fixed179 historical-role cases; no network or native execution."""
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
import audit_fixed179_manifests as A
import audit_fixed132_manifests as P
import audit_fixed_interval_manifests as I

FIXTURES = None
FIXTURE_PIN = json.loads("{\"bytes\":12152,\"sha256\":\"6dda54b9479a1ae860f2a88c333766138929b2c2af90f60450fa000edac98189\",\"git_blob\":\"8297fa6999abacb4c93ce54db4f12224f5dd1d24\"}")
PARENT_BEFORE = json.loads("{\"bytes\":77146,\"sha256\":\"be52bb9b0522666ebe76485b7a8194b819304aa5be2ec5fdf78d97a1b54bca6d\",\"git_blob\":\"0748b2546d9595c3ed33cf72f53385456f2e5378\"}")
PARENT_AFTER = json.loads("{\"bytes\":77632,\"sha256\":\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\",\"git_blob\":\"35cb2e2af5045e3dc1ddf3c47695df652d119594\"}")
DISPATCH_SUFFIX = "\n\n# Exact fixed179 roles precede older shared-schema dispatch; all earlier code stays literal.\n_fixed127_chain_inspect = inspect\n\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    import audit_fixed179_manifests as extension\n    if extension.claims(name, value, validator_role):\n        return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\n    return _fixed127_chain_inspect(name, value, rows, root=root, validator_role=validator_role)\n".encode("utf-8")
OLD_TABLES = json.loads("{\"fixed_original_manifest_bindings.json\":{\"bytes\":332528,\"sha256\":\"b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6\",\"git_blob\":\"668fd69c1bce5c475fdb5017c77014af8919a9ad\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"},\"fixed51_manifest_bindings.json\":{\"bytes\":192487,\"sha256\":\"945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907\",\"git_blob\":\"60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8\"},\"fixed99_manifest_bindings.json\":{\"bytes\":464602,\"sha256\":\"ab3511c86552af3ea3f78f3f2a7d23c07badd3d9c25c4c71d72037714a9f5d0e\",\"git_blob\":\"08d7aed30883d6a57fa321840026206d40f53134\"},\"fixed99_ffba_manifest_bindings.json\":{\"bytes\":497451,\"sha256\":\"84def7d205c6d0282b36e32fc8b4b6e6315fb9309f8073703479468c6684eece\",\"git_blob\":\"0d88c0097174371a2625402531c00c564721c917\"},\"fixed177_manifest_bindings.json\":{\"bytes\":309938,\"sha256\":\"9cd4e72b3c0a4fa702e337ed138d4018636bd69029d42006e96e26cafc15d616\",\"git_blob\":\"bc91cee61aa9309b6647ba64708ac7925a784b93\"},\"fixed176_manifest_bindings.json\":{\"bytes\":385770,\"sha256\":\"dd0506f68398f2e68bc82cf354b2e722f027c3c83d4c234dd5e6fc758c52d706\",\"git_blob\":\"e560f87e22c27d9e25209beb4cac10012282de22\"},\"fixed210_manifest_bindings.json\":{\"bytes\":400900,\"sha256\":\"e581346abf8848136abc37299a2e12afebc1da69a6d461817f23b78b8afb97aa\",\"git_blob\":\"eb504d07df01eeb83da90cc7ae3feddcc9f3b8dc\"},\"fixed132_manifest_bindings.json\":{\"bytes\":316287,\"git_blob\":\"647260771d79b9b444e7c01d023eed71ec566511\",\"sha256\":\"e3432664e1a472fffc0ecefc9ca099507a288616a055c653c47a811e3ef0d54f\"},\"fixed127_manifest_bindings.json\":{\"bytes\":139913,\"sha256\":\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\",\"git_blob\":\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\"}}")
OLD_TESTS = json.loads("[[\"test_audit_fixed_interval_manifests.py\",{\"bytes\":20404,\"sha256\":\"4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c\",\"git_blob\":\"9b29f60ba17990470adf30ffd5e0cd48407bc9ee\"},66],[\"test_audit_fixed51_manifests.py\",{\"bytes\":26212,\"sha256\":\"2d90bfb0dd816b5667a2847f3507b3ddf7b52849a87c9c0b00286638264c3b14\",\"git_blob\":\"1d07c83520bd3c67f4d068bc06ec19fec222d05e\"},40],[\"test_audit_fixed99_manifests.py\",{\"bytes\":31300,\"sha256\":\"c7bc5f3b26c55890c2f6bbdbc470cadbbb7a957286d08f84f09687536c34ef75\",\"git_blob\":\"d00019fcb18e1389fb7b1e7e3bbabff20035f69a\"},40],[\"test_audit_fixed99_ffba_manifests.py\",{\"bytes\":38397,\"sha256\":\"7d983410172527fe8124a64aa365265c6d9ce0d226dd1865095721b35c1fa202\",\"git_blob\":\"ceb3e5072b03886721aa636c5c333024559741e7\"},40],[\"test_audit_fixed177_manifests.py\",{\"bytes\":34036,\"sha256\":\"39b6391051b360a3803c52fdefbe2d83dd5c046b1ca9bdc25481dd80b7337853\",\"git_blob\":\"69bf1d2462e229cbd76317e8cedfaf1aeb4fd506\"},40],[\"test_audit_fixed176_manifests.py\",{\"bytes\":43908,\"sha256\":\"6b913a05f3c2c74f70be3b13316e0fb134429cb9569e9176cec286caadc2972d\",\"git_blob\":\"643f0646042b7b45350072ee589d0491b932d11d\"},40],[\"test_audit_fixed210_manifests.py\",{\"bytes\":55258,\"sha256\":\"24642b12a9dccb209fd2d723886f590b38bf5292175b4db24d7932c9de24eda7\",\"git_blob\":\"06b8254ac194a120314f62209f1128e764af346c\"},48],[\"test_audit_fixed132_manifests.py\",{\"bytes\":43021,\"sha256\":\"e59a6c45eb856559c0ba223b60099ac9b6d612054e04ffd7c5250cdc0dd914ae\",\"git_blob\":\"b753b38885d15e774d05e8fda4a767118b6b9510\"},40],[\"test_audit_fixed127_manifests.py\",{\"bytes\":46942,\"sha256\":\"6e55188c22f550f73a82dd5e03ffc0b7ee945a211c535affe3ac0437d57580e3\",\"git_blob\":\"f488cb6034c7e5e423a4fcfe90af2358e007f499\"},40]]")
CURRENT_PINS = json.loads("{\"audit_fixed179_manifests.py\":{\"bytes\":72117,\"sha256\":\"e28eda53b67f673d22a9aec6a3568f3b62ff4ecebc1998371513460c76f856f9\",\"git_blob\":\"a4eb2249d1b23d45fb564e0bf82555bbf8c6322d\"},\"fixed179_manifest_bindings.json\":{\"bytes\":486440,\"sha256\":\"8e495884724d3c1f411b0253f93b7f6b407677ab29583e67a47dbd47b052d2e5\",\"git_blob\":\"851e14017299e6ffacfd5a0ad8842f069bdb6699\"},\"audit_fixed132_manifests.py\":{\"bytes\":77632,\"sha256\":\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\",\"git_blob\":\"35cb2e2af5045e3dc1ddf3c47695df652d119594\"}}")
PRIOR_TEST_BEFORE = json.loads("{\"bytes\":46445,\"sha256\":\"0d72114ebfba74fd9a5f91c10a50c5e1705ba2dba28a53fc98ba578d18c91d07\",\"git_blob\":\"b9d49ebc9a6acb7b006a88c15020608027ae9cc0\"}")
PRIOR_TEST_AFTER = json.loads("{\"bytes\":46942,\"sha256\":\"6e55188c22f550f73a82dd5e03ffc0b7ee945a211c535affe3ac0437d57580e3\",\"git_blob\":\"f488cb6034c7e5e423a4fcfe90af2358e007f499\"}")
PRIOR_TEST_SPANS = json.loads("[{\"label\":\"PARENT_AFTER\",\"before\":\"PARENT_AFTER = json.loads(\\\"{\\\\\\\"bytes\\\\\\\":77146,\\\\\\\"sha256\\\\\\\":\\\\\\\"be52bb9b0522666ebe76485b7a8194b819304aa5be2ec5fdf78d97a1b54bca6d\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"0748b2546d9595c3ed33cf72f53385456f2e5378\\\\\\\"}\\\")\",\"after\":\"PARENT_AFTER = json.loads(\\\"{\\\\\\\"bytes\\\\\\\":77632,\\\\\\\"sha256\\\\\\\":\\\\\\\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"35cb2e2af5045e3dc1ddf3c47695df652d119594\\\\\\\"}\\\")\"},{\"label\":\"CURRENT_PINS\",\"before\":\"CURRENT_PINS = json.loads(\\\"{\\\\\\\"audit_fixed127_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":55672,\\\\\\\"sha256\\\\\\\":\\\\\\\"05a3240b07e03506da84c182a98dd48854f8077858e48b24a78719a11e96063a\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"94a2ee13cc1dcac8ca3dd997d50b4d185aa9e74d\\\\\\\"},\\\\\\\"fixed127_manifest_bindings.json\\\\\\\":{\\\\\\\"bytes\\\\\\\":139913,\\\\\\\"sha256\\\\\\\":\\\\\\\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\\\\\\\"},\\\\\\\"audit_fixed132_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":77146,\\\\\\\"sha256\\\\\\\":\\\\\\\"be52bb9b0522666ebe76485b7a8194b819304aa5be2ec5fdf78d97a1b54bca6d\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"0748b2546d9595c3ed33cf72f53385456f2e5378\\\\\\\"}}\\\")\",\"after\":\"CURRENT_PINS = json.loads(\\\"{\\\\\\\"audit_fixed127_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":55672,\\\\\\\"sha256\\\\\\\":\\\\\\\"05a3240b07e03506da84c182a98dd48854f8077858e48b24a78719a11e96063a\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"94a2ee13cc1dcac8ca3dd997d50b4d185aa9e74d\\\\\\\"},\\\\\\\"fixed127_manifest_bindings.json\\\\\\\":{\\\\\\\"bytes\\\\\\\":139913,\\\\\\\"sha256\\\\\\\":\\\\\\\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\\\\\\\"},\\\\\\\"audit_fixed132_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":77632,\\\\\\\"sha256\\\\\\\":\\\\\\\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"35cb2e2af5045e3dc1ddf3c47695df652d119594\\\\\\\"}}\\\")\"},{\"label\":\"DISPATCH_SUFFIX\",\"before\":\"DISPATCH_SUFFIX = \\\"\\\\n\\\\n# The complete fixed132 inspector above remains literal.\\\\n_fixed132_inspect = inspect\\\\n\\\\n\\\\ndef inspect(name, value, rows, *, root, validator_role=None):\\\\n    result = _fixed132_inspect(name, value, rows, root=root, validator_role=validator_role)\\\\n    if result is not None:\\\\n        return result\\\\n    import audit_fixed127_manifests as extension\\\\n    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\\\\n\\\".encode(\\\"utf-8\\\")\",\"after\":\"DISPATCH_SUFFIX = \\\"\\\\n\\\\n# The complete fixed132 inspector above remains literal.\\\\n_fixed132_inspect = inspect\\\\n\\\\n\\\\ndef inspect(name, value, rows, *, root, validator_role=None):\\\\n    result = _fixed132_inspect(name, value, rows, root=root, validator_role=validator_role)\\\\n    if result is not None:\\\\n        return result\\\\n    import audit_fixed127_manifests as extension\\\\n    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\\\\n\\\\n\\\\n# Exact fixed179 roles precede older shared-schema dispatch; all earlier code stays literal.\\\\n_fixed127_chain_inspect = inspect\\\\n\\\\n\\\\ndef inspect(name, value, rows, *, root, validator_role=None):\\\\n    import audit_fixed179_manifests as extension\\\\n    if extension.claims(name, value, validator_role):\\\\n        return extension.inspect(name, value, rows, root=root, validator_role=validator_role)\\\\n    return _fixed127_chain_inspect(name, value, rows, root=root, validator_role=validator_role)\\\\n\\\".encode(\\\"utf-8\\\")\"}]")
_UNSET = object()


class Fixed179ManifestTests(unittest.TestCase):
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
                raise ValueError("Whole exact fixed179 fixture index")
            value = A.F.strict(body)
            if value["schema"] != "p196.fixed179.exact-fixtures.v1" or len(value["files"]) != 29:
                raise ValueError("Twenty-nine whole fixed179 fixture bodies")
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
            raise ValueError("Exact complete twenty-nine-body fixture domain")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Whole original fixture changed")

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed179-test-")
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


    def test01_all23_installed_canonical_manifests_have_exact_historical_scope(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                result, rows = self.call(blob)
                self.accepted(result, rows)
                self.assertIs(result["current_payload_authenticated"], True)
                self.assertEqual(result["original_manifest_identity"], self.binding(blob)["identity"])
        self.assertEqual(len(A.EXPECTED), 23)

    def test02_all27_original_roles_preserve_exact_local_source_views(self):
        observed = []
        for blob in A.EXPECTED:
            for role in self.binding(blob)["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True)
                    self.accepted(result, rows)
                    self.assertIs(result["historical_source_view"], True)
                    self.assertIs(result["current_payload_authenticated"], False)
                    observed.append(role)
        self.assertEqual(len(observed), 27)
        self.assertEqual(len(set(observed)), 27)

    def test03_current_paths_require_explicit_original_role(self):
        for blob in A.EXPECTED:
            with self.subTest(blob=blob):
                self.refused(*self.call(blob, role=None))

    def test04_six_selection_bodies_are_nonautomatic_nine_original_roles(self):
        roles = []
        for row in A.NONAUTOMATIC:
            value = A.F.strict(self.raw[row["identity"]["git_blob"]])
            self.assertIsNone(A.inspect(row["canonical_path"], value, [], root=self.root))
            for role in row["original_roles"]:
                self.assertFalse(A.claims(role, value, role))
                roles.append(role)
        self.assertEqual((len(A.NONAUTOMATIC), len(roles)), (6, 9))

    def test05_wrong_original_role_and_wrong_current_path_refuse(self):
        for blob in ("afdcca", "2bc075", "56b8d1", "24f12a"):
            with self.subTest(blob=blob):
                self.refused(*self.call(blob, role="research/unselected/MANIFEST.json"))
                self.refused(*self.call(blob, name="research/unselected/manifest.json"))

    def test06_complete_selected_table_rejects_constraint_role_and_domain_changes(self):
        changes = (
            lambda d: d["manifests"].pop(),
            lambda d: d["manifests"].append(copy.deepcopy(d["manifests"][0])),
            lambda d: d["manifests"][0]["constraints"].update(part_count=12),
            lambda d: d["manifests"][0]["original_roles"].append("research/unselected/MANIFEST.json"),
            lambda d: d["selection"].update(automatic_bodies=True),
            lambda d: d["selection"].update(aggregate_origin_profile_selected=True),
        )
        for change in changes:
            with self.subTest(change=change):
                document = copy.deepcopy(self.document)
                change(document)
                with self.assertRaises((ValueError, KeyError, TypeError)):
                    A.validate_table(document)

    def test07_real_table_whitespace_change_fails_whole_identity(self):
        original = A.B.read_regular
        data = original(TOOLS, A.DATA_FILE, A.MAX_TABLE)
        self.put("changed-table.json", data + b" ")
        def read(base, name, limit):
            if name == A.DATA_FILE:
                return original(self.root, "changed-table.json", limit)
            return original(base, name, limit)
        saved = A._BINDINGS
        A._BINDINGS = None
        try:
            with mock.patch.object(A.B, "read_regular", side_effect=read):
                with self.assertRaises(ValueError):
                    A.bindings()
        finally:
            A._BINDINGS = saved

    def test08_duplicate_keys_nonfinite_numbers_and_non_utf8_are_refused(self):
        for raw in (b'{"schema":1,"schema":2}', b'{"n":NaN}', b'{"n":Infinity}', b'{"n":-Infinity}', b"\xff"):
            with self.subTest(raw=raw):
                with self.assertRaises((ValueError, UnicodeError)):
                    A.F.strict(raw)
        self.refused(*self.call("afdcca", raw=self.raw[self.binding("afdcca")["identity"]["git_blob"]] + b"\n"))

    def test09_real_symlink_payload_and_unsafe_path_are_refused(self):
        blob = "afdcca"
        binding = self.binding(blob)
        self.put("outside.json", self.raw[binding["identity"]["git_blob"]])
        path = self.root / binding["canonical_path"]
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(self.root / "outside.json")
        self.refused(*self.call(blob, installed=True))
        with self.assertRaises(ValueError):
            A.load_object(self.root, "../outside.json", binding["identity"])

    def test10_nested_original_metadata_and_status_cannot_be_changed(self):
        for blob, change in (
            ("2bc075", lambda v: v.update(source_provider_executions=1)),
            ("83cb0d", lambda v: v["pending_external_sources"][0].update(status="ACCEPTED")),
            ("24f12a", lambda v: v["preparation"].update(source_entries=True)),
            ("6ee226", lambda v: v["review_evidence"].update(current_distinct_control_review={"status": "CURRENT_PASS"})),
        ):
            with self.subTest(blob=blob):
                value = self.value(blob)
                change(value)
                self.refused(*self.call(blob, value=value))

    def test11_missing_or_altered_exact_local_dependency_refuses(self):
        for blob in ("2bc075", "e505f5", "24f12a", "6ee226"):
            with self.subTest(blob=blob):
                binding = self.binding(blob)
                name = self.install(blob)
                link = binding["links"][0]
                path = self.root / link["canonical_path"]
                path.unlink()
                self.refused(*self.call(blob, name=name, installed=True))
                self.put(link["canonical_path"], self.raw[link["identity"]["git_blob"]] + b" ")
                self.refused(*self.call(blob, name=name, installed=True))

    def test12_all13_14_15_part_ledgers_retain_original_missing_flags(self):
        for blob, count in (("afdcca", 13), ("0946c0", 14), ("b73f33", 15)):
            with self.subTest(blob=blob):
                value, binding, _ = self.semantic_inputs(blob)
                result = A.verify_literal_parts(value, binding)
                self.assertEqual(result["historical_literal_parts"], count)
                self.assertEqual(result["historical_reused_parts"], count - 3)
                self.assertEqual([p["reused_from"] for p in value["parts"] if "reused_from" in p],
                                 [r["reused_from"] for r in binding["constraints"]["reused_parts"]])
                self.assertNotIn("full_blob_create_sha_confirmed", value)
                self.assertNotIn("full_blob_http_readback", value)
                self.assertIs(result["whole_create_or_direct_readback_inferred"], False)
                self.assertIs(result["part_payloads_read_or_reassembled_here"], False)

    def test13_part_index_bool_duplicate_and_reordering_refuse(self):
        for change in (
            lambda v, b, d: v["parts"][0].update(index=False),
            lambda v, b, d: v["parts"][1].update(index=0),
            lambda v, b, d: v["parts"].reverse(),
        ):
            self.semantic_refusal("afdcca", A.verify_literal_parts, change)

    def test14_part_byte_and_utf16_gaps_overlaps_refuse(self):
        for field, delta in (("start_bytes", 1), ("start_bytes", -1),
                             ("start_utf16", 1), ("end_utf16", -1000000)):
            with self.subTest(field=field, delta=delta):
                self.semantic_refusal("0946c0", A.verify_literal_parts,
                    lambda v, b, d: v["parts"][1].update({field: v["parts"][1][field] + delta}))

    def test15_missing_part_whole_length_and_endpoint_mismatch_refuse(self):
        for change in (
            lambda v, b, d: v["parts"].pop(),
            lambda v, b, d: v["parts"][-1].update(end_bytes=v["parts"][-1]["end_bytes"] - 1),
            lambda v, b, d: v["parts"][-1].update(end_utf16=v["parts"][-1]["end_utf16"] - 1),
        ):
            self.semantic_refusal("b73f33", A.verify_literal_parts, change)

    def test16_invented_multipart_transport_authority_is_refused(self):
        for key, value in (("full_blob_create_sha_confirmed", True),
                           ("full_blob_http_readback", True), ("readback_error", None)):
            with self.subTest(key=key):
                self.semantic_refusal("afdcca", A.verify_literal_parts,
                    lambda v, b, d: v.update({key: value}))
        for change in (
            lambda v, b, d: v["parts"][2].pop("reused_from"),
            lambda v, b, d: v["parts"][2].update(reused_from=None),
            lambda v, b, d: v["parts"][2]["reused_from"].update(index=True),
            lambda v, b, d: v["parts"][2]["reused_from"].update(index=999),
            lambda v, b, d: v["parts"][2]["reused_from"]["manifest"].update(bytes=True),
            lambda v, b, d: v["parts"][0].update(reused_from=copy.deepcopy(v["parts"][2]["reused_from"])),
            lambda v, b, d: v["parts"][0].update(unselected_field=0),
        ):
            self.semantic_refusal("afdcca", A.verify_literal_parts, change)

    def test17_all_five_native_provider_forms_join_exact_accepted_and_pending_domains(self):
        for blob, accepted, pending in (("2bc075", 163, 0), ("83cb0d", 163, 1),
                                        ("54439f", 164, 0), ("4bf4b3", 163, 1), ("79cafc", 164, 4)):
            with self.subTest(blob=blob):
                value, binding, dependencies = self.semantic_inputs(blob)
                result = A.verify_native_provider(value, binding, dependencies)
                self.assertEqual((result["historical_provider_records"], result["historical_pending_records"]),
                                 (accepted, pending))
                self.assertEqual(result["provider_execution_credit"], 0)
                self.assertIs(result["pending_or_failed_versions_not_promoted"], True)

    def test18_provider_duplicate_and_typed_count_or_identity_changes_refuse(self):
        for change in (
            lambda v, b, d: v["providers"].append(copy.deepcopy(v["providers"][0])),
            lambda v, b, d: v["providers"][1].update(module=v["providers"][0]["module"]),
            lambda v, b, d: v.update(provider_count=True),
            lambda v, b, d: v["providers"][0]["source"].update(bytes=True),
        ):
            self.semantic_refusal("2bc075", A.verify_native_provider, change, linked=True)

    def test19_all_original_locator_kinds_and_optional_authorities_remain_strict(self):
        value = self.value("2bc075")
        kinds, missing, present = set(), 0, 0
        for row in value["providers"]:
            for side in ("source", "object"):
                locators = row["locators"][side]
                for locator in locators if isinstance(locators, list) else [locators]:
                    kinds.add(A.G.verify_provider_locator(locator, row, side))
                    if locator["kind"] == "existing_native_zlib_json_packet":
                        if "decoder_field_authority" in locator:
                            present += 1
                        else:
                            missing += 1
                        changed = copy.deepcopy(locator)
                        changed["decoder_field_authority"] = []
                        with self.assertRaises((ValueError, TypeError, KeyError)):
                            A.G.verify_provider_locator(changed, row, side)
        self.assertEqual(len(kinds), 7)
        self.assertEqual((present, missing), (11, 4))

    def test20_pending_object_and_zero_entry_flags_cannot_be_promoted(self):
        for change in (
            lambda v, b, d: v["pending_external_sources"][0].update(object=v["providers"][0]["object"]),
            lambda v, b, d: v["pending_external_sources"][0].update(current_source_native_entries=True),
            lambda v, b, d: v["pending_external_sources"][0].update(all_original_gates_required=False),
        ):
            self.semantic_refusal("83cb0d", A.verify_native_provider, change, linked=True)

    def test21_pending_current_packet_and_future_sources_stay_distinct(self):
        self.semantic_refusal("54439f", A.verify_native_provider,
            lambda v, b, d: v["current_packet_sources"][0].update(module=v["providers"][0]["module"]), linked=True)
        self.semantic_refusal("79cafc", A.verify_native_provider,
            lambda v, b, d: v.update(source_native_entries=True), linked=True)
        self.semantic_refusal("79cafc", A.verify_native_provider,
            lambda v, b, d: v["internal_new_sources"].append({"module": "P196.Unselected"}), linked=True)

    def test22_complete_closure_domains_and_original_order_refuse_mutations(self):
        self.semantic_refusal("83cb0d", A.verify_native_provider,
            lambda v, b, d: v["ordered_complete_dependency_order"].pop(), linked=True)
        self.semantic_refusal("79cafc", A.verify_native_provider,
            lambda v, b, d: v["ordered_closures"][0]["pending_external_sources"].pop(), linked=True)
        value = self.value("79cafc")
        value["ordered_closures"][0]["accepted_modules"].reverse()
        self.refused(*self.call("79cafc", value=value))

    def test23_supplemental_packet_authority_is_exact_and_never_reconstructed(self):
        value, binding, dependencies = self.semantic_inputs("2bc075")
        result = A.verify_native_provider(value, binding, dependencies)
        self.assertEqual(result["original_supplemental_packet_qualifications"], 1)
        for row in value["providers"]:
            for side in ("source", "object"):
                locators = row["locators"][side]
                for locator in locators if isinstance(locators, list) else [locators]:
                    if "supplemental_identity_authority" in locator:
                        locator["supplemental_identity_authority"]["encoded_identity_field"] = "other"
        with self.assertRaises(ValueError):
            A.verify_native_provider(value, binding, dependencies)
        value, binding, dependencies = self.semantic_inputs("2bc075")
        binding["constraints"]["supplemental_authorities"] = []
        with self.assertRaises(ValueError):
            A.verify_native_provider(value, binding, dependencies)

    def test24_original_finite4_5_6_7_structure_counts_are_preserved(self):
        for blob, vector in (("56b8d1", [0, 0, 0, 0]), ("70fce9", [0, 0, 0, 0]),
                             ("40c628", [0, 0, 0, 0, 0, 0, 0]), ("c23b66", [4, 3, 0, 0])):
            with self.subTest(blob=blob):
                value, binding, _ = self.semantic_inputs(blob)
                result = A.verify_finite196(value, binding)
                self.assertEqual([r["public_type_audit"]["structure_field_count"] for r in value["build_order"]], vector)
                self.assertEqual(result["planned_sources_entered_here"], 0)
                self.assertEqual([r["public_type_audit"]["relative_source"] for r in value["build_order"]],
                                 binding["constraints"]["type_driver_paths"])
                self.assertEqual([r["public_type_audit"]["module"] for r in value["build_order"]],
                                 binding["constraints"]["type_driver_modules"])

    def test25_structure_field_counts_reject_bool_zeroing_and_invention(self):
        for change in (
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(structure_field_count=True),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(structure_field_count=0),
            lambda v, b, d: v["build_order"][1]["public_type_audit"].update(structure_field_count=4),
        ):
            self.semantic_refusal("c23b66", A.verify_finite196, change)
        self.semantic_refusal("56b8d1", A.verify_finite196,
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(structure_field_count=1))

    def test26_finite_counts_source_bytes_and_driver_domains_are_exact(self):
        for change in (
            lambda v, b, d: v["counts"].update(drivers=True),
            lambda v, b, d: v["build_order"].pop(),
            lambda v, b, d: v["build_order"][0]["source"].update(bytes=v["build_order"][0]["source"]["bytes"] + 1),
            lambda v, b, d: v["public_type_audits_by_module"].clear(),
        ):
            self.semantic_refusal("40c628", A.verify_finite196, change)

    def test27_finite_runtime_process_and_original_preservation_limits_refuse_changes(self):
        for change in (
            lambda v, b, d: v["runtime"].update(version="unselected"),
            lambda v, b, d: v["runtime"].update(official_asset_id=True),
            lambda v, b, d: v["limits"].update(jobs=2),
            lambda v, b, d: v["preservation"].update(automatic_native_reexecution=True),
            lambda v, b, d: v["preservation"].update(old_endpoint_requests=True),
        ):
            self.semantic_refusal("70fce9", A.verify_finite196, change)

    def test28_finite_imported_type_and_ordered_audit_correspondence_refuses_changes(self):
        for change in (
            lambda v, b, d: v["build_order"][0]["audits"].append(v["build_order"][0]["audits"][0]),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(public_type_count=True),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(relative_source="P196/Wrong.lean"),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(module="P196.Wrong"),
            lambda v, b, d: v["build_order"][0]["public_type_audit"].update(relative_source="../Original.lean"),
        ):
            self.semantic_refusal("c23b66", A.verify_finite196, change)

    def test29_complete_finite7_inverse_joins_both_actual_local_versions(self):
        value, binding, dependencies = self.semantic_inputs("e505f5")
        result = A.verify_finite_inverse(value, binding, dependencies)
        self.assertEqual(result["historical_inverse_edits"], 11)
        self.assertIs(result["whole_embedded_forward_inverse"], True)
        self.assertEqual(result["before_manifest"]["git_blob"], self.binding("40c628")["identity"]["git_blob"])
        self.assertEqual(result["after_manifest"]["git_blob"], self.binding("c23b66")["identity"]["git_blob"])
        self.assertNotEqual(result["before_manifest"], result["after_manifest"])
        self.assertEqual(result["native_invocations"], 0)

    def test30_embedded_inverse_before_after_bytes_and_pins_are_complete(self):
        for change in (
            lambda v, b, d: v.update(before_utf8=v["before_utf8"] + " "),
            lambda v, b, d: v.update(after_utf8=v["after_utf8"] + "\n"),
            lambda v, b, d: v.update(before=v["after"]),
            lambda v, b, d: d["before-manifest"].update(status="CURRENT_PASS"),
        ):
            self.semantic_refusal("e505f5", A.verify_finite_inverse, change, linked=True)

    def test31_inverse_requires_eleven_distinct_original_top_level_paths(self):
        for change in (
            lambda v, b, d: v["edits"].pop(),
            lambda v, b, d: v["edits"][0].update(path=["schema", "nested"]),
            lambda v, b, d: v["edits"][1].update(path=v["edits"][0]["path"]),
            lambda v, b, d: v["edits"][0].update(extra="unselected"),
        ):
            self.semantic_refusal("e505f5", A.verify_finite_inverse, change, linked=True)

    def test32_absent_inverse_field_is_distinct_from_present_null_or_integer_presence(self):
        value, binding, dependencies = self.semantic_inputs("e505f5")
        last = value["edits"][-1]
        self.assertEqual(last["path"], ["current_parent_qualification"])
        self.assertIs(last["before_present"], False)
        self.assertIsNone(last["before"])
        for change in (
            lambda v, b, d: v["edits"][-1].update(before_present=0),
            lambda v, b, d: v["edits"][-1].update(before_present=True),
            lambda v, b, d: v["edits"][-1].update(before="invented"),
        ):
            self.semantic_refusal("e505f5", A.verify_finite_inverse, change, linked=True)

    def test33_inverse_order_afterimages_and_execution_flags_refuse_mutations(self):
        for change in (
            lambda v, b, d: v["edits"].reverse(),
            lambda v, b, d: v["edits"][0].update(after="unselected"),
            lambda v, b, d: v.update(inverse_exact=1),
            lambda v, b, d: v["execution"].update(provider_replays=True),
        ):
            self.semantic_refusal("e505f5", A.verify_finite_inverse, change, linked=True)

    def test34_all_ten_three_and_six_source_versions_preserve_prepared_or_frozen_scope(self):
        for blob in ("24f12a", "a936ba", "d751dc", "87f539", "f193bf", "9e5eeb",
                     "6ee226", "29f2ae", "f93d25", "f95203"):
            with self.subTest(blob=blob):
                value, binding, dependencies = self.semantic_inputs(blob)
                result = A.verify_ffba(value, binding, dependencies)
                self.assertEqual(result["historical_planned_sources"], binding["constraints"]["source_count"])
                self.assertIs(result["historical_prepared_version"], binding["constraints"]["prepared"])
                self.assertIs(result["current_source_binding_authority"], False)
                self.assertIs(result["required_parent_pass_observed_here"], False)

    def test35_three_source_continuation_and_fresh_order_cannot_be_relabelled(self):
        for change in (
            lambda v, b, d: v["source_selection"]["source_order"][1].update(entry_kind="FRESH_ORIGINAL_FIRST_COMPILATION"),
            lambda v, b, d: d["source-selection"].update(continued_target_indices=[1]),
            lambda v, b, d: d["source-selection"].update(fresh_target_indices=[1, 2, 3]),
            lambda v, b, d: d["source-selection"]["preservation"].update(current_source_entry_claims_created=True),
        ):
            self.semantic_refusal("24f12a", A.verify_ffba, change, linked=True)

    def test36_original_unentered_binding_and_one_entry_policy_are_exact(self):
        for change in (
            lambda v, b, d: v["unentered_original_admissions"][0].update(original_native_entries=True),
            lambda v, b, d: v["unentered_original_admissions"][0].update(maximum_total_source_native_entries=2),
            lambda v, b, d: v["unentered_original_admissions"][0].update(original_binding_full_utf8="{}"),
            lambda v, b, d: v["zero_entry_continuation_policy"].update(old_run_retry=True),
            lambda v, b, d: v["zero_entry_continuation_policy"].update(recursive_continuation=True),
        ):
            self.semantic_refusal("24f12a", A.verify_ffba, change, linked=True)

    def test37_original_planned85a8_parent_stays_distinct_from_recorded_current23064(self):
        value, binding, dependencies = self.semantic_inputs("24f12a")
        row = value["unentered_original_admissions"][0]
        self.assertEqual(row["original_dependency_plan"][0]["source"]["git_blob"],
                         "85a8c96b1240bbf4ddc648621fb330ef07575c2f")
        self.assertEqual(row["current_dependency_plan"][0]["source"]["git_blob"],
                         "23064ec47dc0b7856591de9118648ede71e6604d")
        self.assertNotEqual(row["original_dependency_plan"], row["current_dependency_plan"])
        A.verify_ffba(value, binding, dependencies)
        row["current_dependency_plan"] = copy.deepcopy(row["original_dependency_plan"])
        with self.assertRaises(ValueError):
            A.verify_ffba(value, binding, dependencies)

    def test38_six_source_three_edges_require_exact_earlier_imported_source_pass(self):
        for change in (
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"].pop(),
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"][0].update(dependency_index=True),
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"][0].update(required_status="PASS"),
            lambda v, b, d: v["source_selection"]["selected_target_dependencies"][0].update(source=v["source_selection"]["source_order"][0]["source"]),
        ):
            self.semantic_refusal("6ee226", A.verify_ffba, change, linked=True)

    def test39_copied_provider_count_domains_and_no_replay_flags_remain_separate(self):
        for change in (
            lambda v, b, d: v["provider_policy"].update(total_initial_providers=350),
            lambda v, b, d: v["provider_policy"].update(accepted_source_replays=True),
            lambda v, b, d: v["provider_policy"].update(full_union_after_all_selected_PASS=999),
            lambda v, b, d: v["provider_policy"]["compiled_provider_order"].append(v["provider_policy"]["compiled_provider_order"][0]),
            lambda v, b, d: d["source-selection"]["context"].update(copied=True),
        ):
            self.semantic_refusal("6ee226", A.verify_ffba, change, linked=True)
        self.assertIs(A.SELECTION["aggregate_origin_profile_selected"], False)

    def test40_original_prepared_frozen_and_distinct_control_statuses_are_not_promoted(self):
        for blob in ("a936ba", "87f539", "9e5eeb", "29f2ae", "f95203"):
            with self.subTest(blob=blob):
                self.semantic_refusal(blob, A.verify_ffba,
                    lambda v, b, d: v.update(status="ROOT_FROZEN_FOR_ONE_EXECUTION"), linked=True)
        self.semantic_refusal("24f12a", A.verify_ffba,
            lambda v, b, d: v["review_evidence"]["current_distinct_control_review"].update(status="CURRENT_NATIVE_PASS"), linked=True)
        self.semantic_refusal("f93d25", A.verify_ffba,
            lambda v, b, d: v["review_evidence"]["Root_freeze_review"].update(status="CURRENT_NATIVE_PASS"), linked=True)

    def test41_original_optional_maximum_presence_is_not_fabricated_or_weakened(self):
        original, binding, dependencies = self.semantic_inputs("6ee226")
        self.assertNotIn("current_admission_maximum_entries", original["root_binding_details"])
        A.verify_ffba(original, binding, dependencies)
        successor, binding, dependencies = self.semantic_inputs("f93d25")
        self.assertEqual(successor["root_binding_details"]["current_admission_maximum_entries"], 6)
        A.verify_ffba(successor, binding, dependencies)
        self.semantic_refusal("6ee226", A.verify_ffba,
            lambda v, b, d: v["root_binding_details"].update(current_admission_maximum_entries=6), linked=True)
        self.semantic_refusal("f93d25", A.verify_ffba,
            lambda v, b, d: v["root_binding_details"].pop("current_admission_maximum_entries"), linked=True)
        self.semantic_refusal("24f12a", A.verify_ffba,
            lambda v, b, d: v["root_binding_details"].update(current_admission_maximum_entries=True), linked=True)

    def test42_ffba_compiler_checker_axioms_requests_and_resource_limits_stay_exact(self):
        for change in (
            lambda v, b, d: v["runtime"].update(version="unselected"),
            lambda v, b, d: v["checker"].update(tag="unselected"),
            lambda v, b, d: v["allowed_axioms"].append("sorryAx"),
            lambda v, b, d: v["limits"].update(threads=2),
            lambda v, b, d: v["read_only_route"].update(API_methods="POST"),
            lambda v, b, d: v["read_only_route"].update(request_hard_cap=751),
            lambda v, b, d: v["execution_budget"].update(per_process_limits_unchanged=False),
        ):
            self.semantic_refusal("24f12a", A.verify_ffba, change, linked=True)

    def test43_ffba_audit_lists_preserve_order_while_dictionary_order_is_irrelevant(self):
        value, binding, dependencies = self.semantic_inputs("24f12a")
        dependency = dependencies["source-selection"]
        dependency["context"] = dict(reversed(list(dependency["context"].items())))
        A.verify_ffba(value, binding, dependencies)
        reordered = dict(reversed(list(value.items())))
        self.accepted(*self.call("24f12a", value=reordered))
        self.semantic_refusal("24f12a", A.verify_ffba,
            lambda v, b, d: d["source-selection"]["ordered_public_audits"].reverse(), linked=True)
        self.semantic_refusal("6ee226", A.verify_ffba,
            lambda v, b, d: v["source_selection"]["inline_audit_vector"].reverse(), linked=True)

    def test44_exact_new_shared_schema_role_precedes_older_exclusive_dispatch(self):
        binding = self.binding("afdcca")
        name = self.install("afdcca")
        with mock.patch.object(P, "_fixed127_chain_inspect",
                               side_effect=AssertionError("Old shared-schema dispatcher must not intercept this exact new role")):
            rows = []
            result = P.inspect(name, self.value("afdcca"), rows, root=self.root,
                               validator_role=binding["original_roles"][0])
            self.accepted(result, rows)
            rows = []
            result = P.inspect(name, self.value("afdcca"), rows, root=self.root,
                               validator_role="research/unselected/MANIFEST.json")
            self.refused(result, rows)

    def test45_all_old127_roles_and_unknown_schemas_keep_original_dispatch(self):
        sentinel = {"sentinel": "prior inspector retains all original decisions"}
        for row in A.Q.EXPECTED.values():
            for role in row["original_roles"]:
                with self.subTest(role=role):
                    value = {"schema": row["schema"]}
                    self.assertFalse(A.claims(row["canonical_path"], value, role))
                    with mock.patch.object(P, "_fixed127_chain_inspect", return_value=sentinel) as prior:
                        rows = []
                        self.assertIs(P.inspect(row["canonical_path"], value, rows, root=self.root,
                                                validator_role=role), sentinel)
                        prior.assert_called_once_with(row["canonical_path"], value, rows,
                                                      root=self.root, validator_role=role)
        value = {"schema": "UNSELECTED_HISTORICAL_MANIFEST"}
        self.assertIsNone(A.inspect("research/unselected/MANIFEST.json", value, [], root=self.root))

    def test46_parent_inverse_prior_tables_and_all394_prior_methods_are_retained(self):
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
        self.assertEqual(count, 394)
        prior_tests = A.B.read_regular(TOOLS / "tests", "test_audit_fixed127_manifests.py",
                                      PRIOR_TEST_AFTER["bytes"])
        self.assertEqual(A.B.identity(prior_tests), PRIOR_TEST_AFTER)
        before = prior_tests.decode("utf-8")
        for span in reversed(PRIOR_TEST_SPANS):
            self.assertEqual(before.count(span["after"]), 1)
            before = before.replace(span["after"], span["before"], 1)
        self.assertEqual(A.B.identity(before.encode("utf-8")), PRIOR_TEST_BEFORE)

    def test47_same_finite_json_byte_node_and_depth_bounds_remain_fail_closed(self):
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE, A.MAX_NODES, A.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))
        self.assertEqual((A.Q.MAX_BODY, A.Q.MAX_TABLE, A.Q.MAX_NODES, A.Q.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))
        deep = None
        for _ in range(66):
            deep = [deep]
        with self.assertRaises(ValueError):
            A.F.scan(deep)
        with self.assertRaises(ValueError):
            A.F.scan([None] * A.MAX_NODES)
        self.assertLessEqual(len(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE)), A.MAX_TABLE)

    def test48_complete_selected_input_snapshot_keeps_all29_original_bodies(self):
        before = input_snapshot()
        after = input_snapshot()
        self.assertEqual(before, after)
        fixtures = {name: pin for name, pin in before.items() if name.startswith("fixture/")}
        self.assertEqual(len(fixtures), 29)
        self.assertEqual(sum(pin["bytes"] for pin in fixtures.values()), 7143719)
        self.assertEqual({pin["git_blob"] for pin in fixtures.values()}, set(self.records))
        for name, pin in CURRENT_PINS.items():
            self.assertEqual(before["tools/" + name], pin)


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
    add("tools/tests/test_audit_fixed179_manifests.py", TOOLS / "tests", Path(__file__).name)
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
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed179ManifestTests)
    if len(names) != 48 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty-eight fixed179 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed179ManifestTests)
    expected = [test.id() for test in suite]
    result = unittest.TextTestRunner(verbosity=2, resultclass=TrackingResult).run(suite)
    after_inputs, post_input_error = None, None
    try:
        after_inputs = input_snapshot()
    except (OSError, ValueError, TypeError, KeyError, UnicodeError) as error:
        post_input_error = str(error)
    complete = (result.wasSuccessful() and result.testsRun == 48
                and result.started_ids == expected and result.passed_ids == expected
                and not result.failures and not result.errors and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses
                and post_input_error is None and A.F.equal(before_inputs, after_inputs))
    report = {"schema": "p196.fixed179-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 48, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "inputs_before": before_inputs, "inputs_after": after_inputs,
              "post_input_error": post_input_error,
              "whole_original_bodies": 29, "whole_original_bytes": 7143719,
              "automatic_bodies": 23, "automatic_original_roles": 27,
              "new_automatic_bodies": 23, "existing_alias_new_roles": 0,
              "nonautomatic_selection_bodies": 6, "nonautomatic_selection_roles": 9,
              "local_dependencies": 2, "literal_prior_methods": 394,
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
    print("FIXED179_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
