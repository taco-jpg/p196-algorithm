"""Forty exact fixed185 historical-role tests; no network or native execution."""
import argparse
import ast
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1]
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import audit_fixed185_manifests as A
import audit_fixed_interval_manifests as I

FIXTURES = None
_UNSET = object()
FIXTURE_PIN = json.loads("{\"bytes\":9668,\"sha256\":\"2a22aa46dcdd3009d69ad4c33d852de2dde135cdac03ef1341058aac31cf1178\",\"git_blob\":\"f66a57abc09dbbf54770514f7af6872b967a5074\"}")
CURRENT_PINS = json.loads("{\"audit_fixed185_manifests.py\":{\"bytes\":61958,\"sha256\":\"6fb6f977041921f71ff0e5a39f7abf27ef67c671697855e06518a36f8ade39c5\",\"git_blob\":\"08673f6abcdc5bfc89a52ef3d33853759cbc58f1\"},\"fixed185_manifest_bindings.json\":{\"bytes\":478088,\"sha256\":\"c2c1348129854724a45a693a7a95650392479c9f1cd5314d6e439a9e499899a9\",\"git_blob\":\"fffaca5d59f30bc907cd4b4de56b6d17e2c568c6\"},\"audit_fixed179_manifests.py\":{\"bytes\":80645,\"sha256\":\"1524ba18b0841a52ae32fcc996af97696f64f8831cf9920d3c14565b1370f72e\",\"git_blob\":\"7e4bd13900f28f69b0385adc321f0ce5336d10d2\"}}")
LEGACY_TABLES = json.loads("{\"fixed_original_manifest_bindings.json\":{\"bytes\":332528,\"sha256\":\"b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6\",\"git_blob\":\"668fd69c1bce5c475fdb5017c77014af8919a9ad\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"},\"fixed51_manifest_bindings.json\":{\"bytes\":192487,\"sha256\":\"945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907\",\"git_blob\":\"60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8\"},\"fixed99_manifest_bindings.json\":{\"bytes\":464602,\"sha256\":\"ab3511c86552af3ea3f78f3f2a7d23c07badd3d9c25c4c71d72037714a9f5d0e\",\"git_blob\":\"08d7aed30883d6a57fa321840026206d40f53134\"},\"fixed99_ffba_manifest_bindings.json\":{\"bytes\":497451,\"sha256\":\"84def7d205c6d0282b36e32fc8b4b6e6315fb9309f8073703479468c6684eece\",\"git_blob\":\"0d88c0097174371a2625402531c00c564721c917\"},\"fixed177_manifest_bindings.json\":{\"bytes\":309938,\"sha256\":\"9cd4e72b3c0a4fa702e337ed138d4018636bd69029d42006e96e26cafc15d616\",\"git_blob\":\"bc91cee61aa9309b6647ba64708ac7925a784b93\"},\"fixed176_manifest_bindings.json\":{\"bytes\":385770,\"sha256\":\"dd0506f68398f2e68bc82cf354b2e722f027c3c83d4c234dd5e6fc758c52d706\",\"git_blob\":\"e560f87e22c27d9e25209beb4cac10012282de22\"},\"fixed210_manifest_bindings.json\":{\"bytes\":400900,\"sha256\":\"e581346abf8848136abc37299a2e12afebc1da69a6d461817f23b78b8afb97aa\",\"git_blob\":\"eb504d07df01eeb83da90cc7ae3feddcc9f3b8dc\"},\"fixed132_manifest_bindings.json\":{\"bytes\":316287,\"git_blob\":\"647260771d79b9b444e7c01d023eed71ec566511\",\"sha256\":\"e3432664e1a472fffc0ecefc9ca099507a288616a055c653c47a811e3ef0d54f\"},\"fixed127_manifest_bindings.json\":{\"bytes\":139913,\"sha256\":\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\",\"git_blob\":\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\"}}")
LEGACY_TESTS = json.loads("[[\"test_audit_fixed_interval_manifests.py\",{\"bytes\":20404,\"sha256\":\"4275ef1341d034a5b2e9a7b6b99bf11e9bb8139a5a25b3b3a3cea651caabf04c\",\"git_blob\":\"9b29f60ba17990470adf30ffd5e0cd48407bc9ee\"},66],[\"test_audit_fixed51_manifests.py\",{\"bytes\":26212,\"sha256\":\"2d90bfb0dd816b5667a2847f3507b3ddf7b52849a87c9c0b00286638264c3b14\",\"git_blob\":\"1d07c83520bd3c67f4d068bc06ec19fec222d05e\"},40],[\"test_audit_fixed99_manifests.py\",{\"bytes\":31300,\"sha256\":\"c7bc5f3b26c55890c2f6bbdbc470cadbbb7a957286d08f84f09687536c34ef75\",\"git_blob\":\"d00019fcb18e1389fb7b1e7e3bbabff20035f69a\"},40],[\"test_audit_fixed99_ffba_manifests.py\",{\"bytes\":38397,\"sha256\":\"7d983410172527fe8124a64aa365265c6d9ce0d226dd1865095721b35c1fa202\",\"git_blob\":\"ceb3e5072b03886721aa636c5c333024559741e7\"},40],[\"test_audit_fixed177_manifests.py\",{\"bytes\":34036,\"sha256\":\"39b6391051b360a3803c52fdefbe2d83dd5c046b1ca9bdc25481dd80b7337853\",\"git_blob\":\"69bf1d2462e229cbd76317e8cedfaf1aeb4fd506\"},40],[\"test_audit_fixed176_manifests.py\",{\"bytes\":43908,\"sha256\":\"6b913a05f3c2c74f70be3b13316e0fb134429cb9569e9176cec286caadc2972d\",\"git_blob\":\"643f0646042b7b45350072ee589d0491b932d11d\"},40],[\"test_audit_fixed210_manifests.py\",{\"bytes\":55258,\"sha256\":\"24642b12a9dccb209fd2d723886f590b38bf5292175b4db24d7932c9de24eda7\",\"git_blob\":\"06b8254ac194a120314f62209f1128e764af346c\"},48],[\"test_audit_fixed132_manifests.py\",{\"bytes\":43021,\"sha256\":\"e59a6c45eb856559c0ba223b60099ac9b6d612054e04ffd7c5250cdc0dd914ae\",\"git_blob\":\"b753b38885d15e774d05e8fda4a767118b6b9510\"},40],[\"test_audit_fixed127_manifests.py\",{\"bytes\":46942,\"sha256\":\"6e55188c22f550f73a82dd5e03ffc0b7ee945a211c535affe3ac0437d57580e3\",\"git_blob\":\"f488cb6034c7e5e423a4fcfe90af2358e007f499\"},40]]")
PARENT_BEFORE = json.loads("{\"bytes\":72117,\"sha256\":\"e28eda53b67f673d22a9aec6a3568f3b62ff4ecebc1998371513460c76f856f9\",\"git_blob\":\"a4eb2249d1b23d45fb564e0bf82555bbf8c6322d\"}")
PARENT_SUFFIX = json.loads("{\"bytes\":8528,\"sha256\":\"c10e1bc5b547034ccae86914bed3414ed3661e51c469f8a10c1c2206ed551ad0\",\"git_blob\":\"1bf91e3b19a3caed20a68256d5d507a19b26776a\"}")
PRIOR48_BEFORE = json.loads("{\"bytes\":54453,\"sha256\":\"9ddcce57136bff7dc265ebf36ac758696e4348702e82a446a248ebd26c2e3e75\",\"git_blob\":\"fac73423c254361b4c71c704a87ffb29896318c4\"}")
PRIOR48_AFTER = json.loads("{\"bytes\":54453,\"sha256\":\"367705fec408c1e57c36560b7dc8069bfaf762cf358217efc3ac066082a77015\",\"git_blob\":\"ca096e6a8c75aea1a200c5b87dc12271d9002a2a\"}")
PRIOR48_LINE_BEFORE = json.loads("\"CURRENT_PINS = json.loads(\\\"{\\\\\\\"audit_fixed179_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":72117,\\\\\\\"sha256\\\\\\\":\\\\\\\"e28eda53b67f673d22a9aec6a3568f3b62ff4ecebc1998371513460c76f856f9\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"a4eb2249d1b23d45fb564e0bf82555bbf8c6322d\\\\\\\"},\\\\\\\"fixed179_manifest_bindings.json\\\\\\\":{\\\\\\\"bytes\\\\\\\":486440,\\\\\\\"sha256\\\\\\\":\\\\\\\"8e495884724d3c1f411b0253f93b7f6b407677ab29583e67a47dbd47b052d2e5\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"851e14017299e6ffacfd5a0ad8842f069bdb6699\\\\\\\"},\\\\\\\"audit_fixed132_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":77632,\\\\\\\"sha256\\\\\\\":\\\\\\\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"35cb2e2af5045e3dc1ddf3c47695df652d119594\\\\\\\"}}\\\")\"")
PRIOR48_LINE_AFTER = json.loads("\"CURRENT_PINS = json.loads(\\\"{\\\\\\\"audit_fixed179_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":80645,\\\\\\\"sha256\\\\\\\":\\\\\\\"1524ba18b0841a52ae32fcc996af97696f64f8831cf9920d3c14565b1370f72e\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"7e4bd13900f28f69b0385adc321f0ce5336d10d2\\\\\\\"},\\\\\\\"fixed179_manifest_bindings.json\\\\\\\":{\\\\\\\"bytes\\\\\\\":486440,\\\\\\\"sha256\\\\\\\":\\\\\\\"8e495884724d3c1f411b0253f93b7f6b407677ab29583e67a47dbd47b052d2e5\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"851e14017299e6ffacfd5a0ad8842f069bdb6699\\\\\\\"},\\\\\\\"audit_fixed132_manifests.py\\\\\\\":{\\\\\\\"bytes\\\\\\\":77632,\\\\\\\"sha256\\\\\\\":\\\\\\\"36e0afeeded6b7dd3c6031e690c079dd19eeb628d7a4b88247f9851a9778fd9a\\\\\\\",\\\\\\\"git_blob\\\\\\\":\\\\\\\"35cb2e2af5045e3dc1ddf3c47695df652d119594\\\\\\\"}}\\\")\"")


class Fixed185ManifestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = A.bindings()
        cls.document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        cls.records = {r["identity"]["git_blob"]: r for r in
                       cls.document["manifests"] + cls.document["nonautomatic"]}
        cls.raw = {}
        if FIXTURES:
            index = Path(FIXTURES)
            raw = A.B.read_regular(index.parent, index.name, FIXTURE_PIN["bytes"])
            if not A.F.equal(A.B.identity(raw), FIXTURE_PIN):
                raise ValueError("Whole exact fixed185 fixture index")
            document = A.F.strict(raw)
            if document["schema"] != "p196.fixed185.exact-fixtures.v1" or len(document["files"]) != 33:
                raise ValueError("Thirty-three whole original fixture bodies")
            for row in document["files"]:
                pin = A.H.exact_pin(row["identity"])
                if pin["git_blob"] in cls.raw:
                    raise ValueError("Duplicated original fixture")
                body = A.B.read_regular(index.parent, row["file"], pin["bytes"])
                if not A.F.equal(A.B.identity(body), pin):
                    raise ValueError("Changed whole original fixture")
                cls.raw[pin["git_blob"]] = body
        else:
            for blob, row in cls.records.items():
                cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])
        if set(cls.raw) != set(cls.records):
            raise ValueError("Exact thirty-three-body fixture domain")
        for blob, raw in cls.raw.items():
            if not A.F.equal(A.B.identity(raw), cls.records[blob]["identity"]):
                raise ValueError("Whole original fixture changed")

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196-fixed185-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def binding(self, prefix):
        selected = [r for blob, r in self.table.items() if blob.startswith(prefix)]
        self.assertEqual(len(selected), 1, prefix)
        return selected[0]

    def value(self, prefix):
        row = self.binding(prefix)
        return A.F.strict(self.raw[row["identity"]["git_blob"]])

    def put(self, name, raw):
        self.assertTrue(A.B.safe_path(name))
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        self.assertEqual(path.read_bytes(), raw)
        return path

    def call(self, prefix, *, role=_UNSET, source_view=False, name=None,
             value=None, raw=None, installed=False, public=False):
        binding = self.binding(prefix)
        actual_role = binding["original_roles"][0] if role is _UNSET else role
        selected = name or (actual_role if source_view else binding["canonical_path"])
        if not installed:
            self.put(selected, self.raw[binding["identity"]["git_blob"]] if raw is None else raw)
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

    def semantic_refusal(self, prefix, function, change):
        value, binding = self.value(prefix), copy.deepcopy(self.binding(prefix))
        change(value, binding)
        with self.assertRaises((ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError)):
            function(value, binding)

    def test01_exact_thirty_one_bodies_and_thirty_seven_original_roles(self):
        self.assertEqual(len(self.table), 31)
        roles = [p for row in self.table.values() for p in row["original_roles"]]
        self.assertEqual(len(roles), 37)
        self.assertEqual(len(set(roles)), 37)
        self.assertEqual(len({row["canonical_path"] for row in self.table.values()}), 31)
        self.assertEqual(A.validate_table(copy.deepcopy(self.document)), self.table)
        self.assertEqual(self.document["dependencies"], [])
        self.assertIs(self.document["selection"]["aggregate_origin_profile_selected"], False)

    def test02_every_current_whole_payload_passes_with_exact_original_role(self):
        for blob in self.table:
            with self.subTest(blob=blob):
                result, rows = self.call(blob)
                self.accepted(result, rows)
                self.assertIs(result["current_payload_authenticated"], True)
                self.assertEqual(result["original_manifest_identity"], self.table[blob]["identity"])

    def test03_all_thirty_seven_original_role_views_remain_distinct(self):
        total = 0
        for blob, binding in self.table.items():
            for role in binding["original_roles"]:
                with self.subTest(blob=blob, role=role):
                    result, rows = self.call(blob, role=role, source_view=True)
                    self.accepted(result, rows)
                    self.assertIs(result["historical_source_view"], True)
                    self.assertEqual(result["original_validator_path"], role)
                    total += 1
        self.assertEqual(total, 37)

    def test04_existing_public_dispatch_reaches_only_the_exact_new_roles(self):
        for blob in self.table:
            with self.subTest(blob=blob):
                result, rows = self.call(blob, public=True)
                self.accepted(result, rows)
                self.assertEqual(rows[0]["role"], "fixed185-original-manifest-byte-custody")

    def test05_two_selection_records_remain_structured_nonautomatic_json(self):
        self.assertEqual(len(self.document["nonautomatic"]), 2)
        for row in self.document["nonautomatic"]:
            value = A.F.strict(self.raw[row["identity"]["git_blob"]])
            self.assertIsInstance(value, dict)
            for role in row["original_roles"]:
                self.assertFalse(A.claims(row["canonical_path"], value, role))
                self.assertFalse(A.H._fixed185_claims(row["canonical_path"], value, role))
            self.assertIsNone(A.inspect(row["canonical_path"], value, [], root=self.root))

    def test06_wrong_current_path_or_original_role_refuses(self):
        for name, role in (("research/unselected/MANIFEST.json", self.binding("0d40bf")["original_roles"][0]),
                           (None, "research/unselected/MANIFEST.json"),
                           (None, "../MANIFEST.json")):
            with self.subTest(name=name, role=role):
                self.refused(*self.call("0d40bf", name=name, role=role))

    def test07_canonical_path_never_supplies_missing_original_context(self):
        for prefix in ("0d40bf", "432125", "20cdf5"):
            with self.subTest(prefix=prefix):
                self.refused(*self.call(prefix, role=None))
                binding = self.binding(prefix)
                self.assertTrue(A.claims(binding["canonical_path"], self.value(prefix)))
        self.assertFalse(A.claims("research/unselected/control.json", {"schema": "unknown"}))

    def test08_exclusive_unknown_identity_is_refused_without_a_general_exemption(self):
        self.assertIsNone(A.inspect("research/unselected/control.json", {"schema": "unknown"}, [], root=self.root))
        value = self.value("0d40bf")
        rows = []
        result = A.inspect("research/unselected/MANIFEST.json", value, rows, root=self.root)
        self.refused(result, rows)
        self.assertIsNone(A.inspect("research/unselected/control.json",
                                   {"schema": "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"}, [], root=self.root))

    def test09_whole_original_bytes_are_required_even_when_json_is_equal(self):
        row = self.binding("0d40bf")
        original = self.raw[row["identity"]["git_blob"]]
        self.refused(*self.call("0d40bf", raw=original + b"\n"))
        self.refused(*self.call("0d40bf", raw=original[:-1]))
        changed = json.dumps(self.value("0d40bf"), sort_keys=True).encode("utf-8")
        self.assertNotEqual(changed, original)
        self.refused(*self.call("0d40bf", raw=changed))

    def test10_supplied_parsed_object_must_equal_the_complete_original_file(self):
        value = self.value("0d40bf")
        value["counts"]["new_sources"] += 1
        self.refused(*self.call("0d40bf", value=value))
        self.refused(*self.call("0d40bf", value=[]))

    def test11_real_missing_directory_and_symlink_payloads_refuse(self):
        binding = self.binding("0d40bf")
        self.refused(*self.call("0d40bf", installed=True))
        path = self.root / binding["canonical_path"]
        path.mkdir(parents=True)
        self.refused(*self.call("0d40bf", installed=True))
        path.rmdir()
        target = self.put("outside.json", self.raw[binding["identity"]["git_blob"]])
        path.symlink_to(target)
        self.refused(*self.call("0d40bf", installed=True))

    def test12_duplicate_keys_and_nonfinite_json_refuse(self):
        for raw in (b'{"schema":"a","schema":"b"}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                A.F.strict(raw)

    def test13_original_schema_status_and_typed_scalars_are_not_promoted(self):
        for field, replacement in (("schema", "UNKNOWN"), ("status", "PASS"), ("repository", "other/repository")):
            with self.subTest(field=field):
                self.semantic_refusal("0d40bf", A.verify_metadata,
                                      lambda v, b, f=field, r=replacement: v.__setitem__(f, r))
        self.semantic_refusal("432125", A.verify_metadata,
                              lambda v, b: v.__setitem__("repository_api_mutations", False))

    def test14_every_original_nested_field_and_table_row_is_bound(self):
        self.semantic_refusal("0d40bf", A.verify_metadata,
                              lambda v, b: v["runtime"]["archive"].__setitem__("sha256", "0" * 64))
        self.semantic_refusal("0d40bf", A.verify_metadata,
                              lambda v, b: v.__setitem__("extra", []))
        document = copy.deepcopy(self.document)
        document["manifests"][0]["constraints"]["extra"] = 0
        with self.assertRaises(ValueError):
            A.validate_table(document)


    def test15_all_four_literal_part_ledgers_retain_metadata_only_scope(self):
        selected = [blob for blob, row in self.table.items() if row["kind"] == "literal-parts-metadata"]
        self.assertEqual(len(selected), 4)
        for blob in selected:
            with self.subTest(blob=blob):
                result = A.H.verify_literal_parts(self.value(blob), self.binding(blob))
                self.assertEqual(result["historical_literal_parts"], 15)
                self.assertIs(result["whole_create_or_direct_readback_inferred"], False)
                self.assertIs(result["part_payloads_read_or_reassembled_here"], False)

    def test16_literal_parts_require_exact_contiguous_typed_intervals(self):
        for change in (lambda v, b: v["parts"][1].__setitem__("start_bytes", 0),
                       lambda v, b: v["parts"][0].__setitem__("index", False),
                       lambda v, b: v["parts"][0].__setitem__("end_utf16", -1),
                       lambda v, b: v["parts"].pop()):
            with self.subTest(change=str(change)):
                self.semantic_refusal("20cdf5", A.H.verify_literal_parts, change)

    def test17_literal_part_reuse_and_whole_identity_remain_exact(self):
        def change_reuse(value, binding):
            row = next(p for p in value["parts"] if "reused_from" in p)
            row["reused_from"]["index"] += 1
        self.semantic_refusal("757680", A.H.verify_literal_parts, change_reuse)
        self.semantic_refusal("757680", A.H.verify_literal_parts,
                              lambda v, b: v["whole"].__setitem__("bytes", v["whole"]["bytes"] + 1))
        self.semantic_refusal("757680", A.H.verify_literal_parts,
                              lambda v, b: v["parts"][0]["pin"].__setitem__("sha256", "bad"))

    def test18_all_six_finite196_controls_close_exact_original_totals(self):
        selected = [blob for blob, row in self.table.items() if row["kind"] == "finite196-control"]
        self.assertEqual(len(selected), 6)
        for blob in selected:
            with self.subTest(blob=blob):
                value = self.value(blob)
                result = A.H.verify_finite196(value, self.binding(blob))
                self.assertEqual(result["historical_planned_sources"], len(value["build_order"]))
                self.assertEqual(result["historical_planned_ordered_axioms"], value["counts"]["ordered_audits"])
                self.assertEqual(result["historical_planned_public_types"], value["counts"]["public_types"])
                self.assertEqual(result["planned_sources_entered_here"], 0)
                self.assertEqual(result["copied_provider_execution_credit"], 0)

    def test19_finite196_counts_and_structure_fields_reject_bool_or_missing(self):
        for change in (lambda v, b: v["counts"].__setitem__("new_sources", True),
                       lambda v, b: v["counts"].__setitem__("source_bytes", v["counts"]["source_bytes"] + 1),
                       lambda v, b: v["build_order"][0]["public_type_audit"].pop("structure_field_count"),
                       lambda v, b: v["build_order"][0]["public_type_audit"].__setitem__("public_type_count", True)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("0d40bf", A.H.verify_finite196, change)

    def test20_finite196_copied_provider_and_runtime_limits_are_not_relaxed(self):
        for change in (lambda v, b: v["preservation"].__setitem__("automatic_native_reexecution", True),
                       lambda v, b: v["preservation"].__setitem__("old_endpoint_requests", 1),
                       lambda v, b: v["preservation"].__setitem__("prior_sources_and_objects_copied_not_reexecuted", False),
                       lambda v, b: v["limits"].__setitem__("jobs", 2),
                       lambda v, b: v["runtime"].__setitem__("official_asset_id", 1)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("0d40bf", A.H.verify_finite196, change)

    def test21_all_ten_complete_envelopes_keep_exact_representation_and_scope(self):
        selected = [blob for blob, row in self.table.items() if row["kind"] == "finite196-envelope"]
        self.assertEqual(len(selected), 10)
        representations = {}
        for blob in selected:
            with self.subTest(blob=blob):
                result = A.verify_envelope(self.value(blob), self.binding(blob))
                representation = self.binding(blob)["constraints"]["representation"]
                self.assertEqual(result["historical_envelope_representation"], representation)
                self.assertIs(result["original_builder_or_controller_executed"], False)
                self.assertIs(result["json_renderer_bytes_reconstructed"], False)
                representations[representation] = representations.get(representation, 0) + 1
        self.assertEqual(representations, {"json-field-inverse": 6, "sequential-utf16-spans": 2,
                                           "literal-substitution-forward": 1, "authenticated-pair-only": 1})


    def test22_sequential_span_coordinates_follow_utf16_code_units(self):
        text = "a\U0001f600bc"
        self.assertEqual(A.utf16_position(text, 3), 2)
        self.assertEqual(A.splice_text(text, 3, "b", "XY"), "a\U0001f600XYc")
        self.assertEqual(A.splice_text("a\U0001f600XYc", 3, "XY", "b"), text)
        for offset in (True, -1, 100):
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                A.utf16_position(text, offset)
        with self.assertRaises(UnicodeError):
            A.utf16_position(text, 2)

    def test23_sequential_spans_require_exact_preimages_order_and_full_inverse(self):
        for prefix, key, offset in (("12127", "ordered_edits", "at_utf16"),
                                    ("2e49e", "regions", "start_utf16")):
            with self.subTest(prefix=prefix):
                self.semantic_refusal(prefix, A.verify_envelope,
                                      lambda v, b, k=key, o=offset: v[k][0].__setitem__(o, 1))
                self.semantic_refusal(prefix, A.verify_envelope,
                                      lambda v, b, k=key: v[k][0].__setitem__("before", "not the original span"))
                self.semantic_refusal(prefix, A.verify_envelope,
                                      lambda v, b, k=key: v[k].pop())
        self.semantic_refusal("12127", A.verify_envelope,
                              lambda v, b: v.__setitem__("forward_exact", False))

    def test24_json_field_inverses_require_exact_paths_and_presence(self):
        self.semantic_refusal("8e7aef", A.verify_envelope,
                              lambda v, b: v["changed_fields"][0].__setitem__("path", ["nested", "schema"]))
        self.semantic_refusal("8e7aef", A.verify_envelope,
                              lambda v, b: v["changed_fields"][0].__setitem__("before_present", 1))
        self.semantic_refusal("08d823", A.verify_envelope,
                              lambda v, b: v["fields"][0].__setitem__("key", "unlisted"))
        self.semantic_refusal("08d823", A.verify_envelope,
                              lambda v, b: b["constraints"]["field_presence"][0].__setitem__("before_present", False))

    def test25_json_field_inverses_bind_every_before_and_after_value(self):
        self.semantic_refusal("08d823", A.verify_envelope,
                              lambda v, b: v["fields"][0].__setitem__("before", "wrong"))
        self.semantic_refusal("53332", A.verify_envelope,
                              lambda v, b: v["fields"][0].__setitem__("after", "wrong"))
        self.semantic_refusal("b8c8ee", A.verify_envelope,
                              lambda v, b: v.__setitem__("author_control_invocations", 1))
        result = A.verify_envelope(self.value("53332"), self.binding("53332"))
        self.assertIs(result["whole_decoded_json_inverse_checked"], True)
        self.assertIs(result["whole_literal_byte_inverse_checked"], False)

    def test26_literal_substitution_pair_reconstructs_whole_forward_and_inverse(self):
        value = self.value("a492e")
        result = A.verify_envelope(value, self.binding("a492e"))
        self.assertIs(result["whole_literal_byte_inverse_checked"], True)
        self.assertEqual(result["historical_edit_count"], 9)
        value["literal_substitutions"] = dict(reversed(list(value["literal_substitutions"].items())))
        self.assertEqual(A.verify_envelope(value, self.binding("a492e")), result)
        self.semantic_refusal("a492e", A.verify_envelope,
                              lambda v, b: v["literal_substitutions"].__setitem__("124", "128"))
        self.semantic_refusal("a492e", A.verify_envelope,
                              lambda v, b: v.__setitem__("native_invocations", False))

    def test27_pair_only_derivative_does_not_invent_a_transform_or_execution(self):
        result = A.verify_envelope(self.value("3692f"), self.binding("3692f"))
        self.assertIs(result["pair_only_has_no_inferred_transform"], True)
        self.assertIs(result["whole_literal_byte_inverse_checked"], False)
        self.assertIs(result["whole_decoded_json_inverse_checked"], False)
        self.assertIs(result["original_builder_or_controller_executed"], False)
        self.semantic_refusal("3692f", A.verify_envelope,
                              lambda v, b: v.__setitem__("builder_invocations", 1))
        self.semantic_refusal("3692f", A.verify_envelope,
                              lambda v, b: v["after"].__setitem__("whole_utf8", v["before"]["whole_utf8"]))


    def test28_all_nine_inline_ffba_versions_preserve_their_original_scope(self):
        selected = [blob for blob, row in self.table.items() if row["kind"] == "ffba-inline-control"]
        self.assertEqual(len(selected), 9)
        for blob in selected:
            with self.subTest(blob=blob):
                value, binding = self.value(blob), self.binding(blob)
                result = A.verify_ffba_inline(value, binding)
                self.assertEqual(result["historical_planned_sources"], binding["constraints"]["source_count"])
                self.assertEqual(result["historical_manifest_status"], value["status"])
                self.assertEqual(result["historical_planned_ordered_axioms"], sum(binding["constraints"]["audit_vector"]))
                self.assertIs(result["required_parent_pass_observed_here"], False)
                self.assertIs(result["current_source_binding_authority"], False)
                self.assertIs(result["external_catalog_payloads_read"], False)

    def test29_inline_source_order_and_complete_audit_vectors_are_required(self):
        for change in (lambda v, b: v["source_selection"]["source_order"].reverse(),
                       lambda v, b: v["source_selection"]["source_order"][0].__setitem__("target_index", True),
                       lambda v, b: v["source_selection"]["inline_audit_vector"].__setitem__(0, 999),
                       lambda v, b: v["source_selection"]["source_order"][0].__setitem__("entry_kind", "REUSED"),
                       lambda v, b: v["source_selection"]["source_order"][0].__setitem__("imported_type_checks", ["unlisted"])):
            with self.subTest(change=str(change)):
                self.semantic_refusal("432125", A.verify_ffba_inline, change)

    def test30_selected_parent_edges_keep_exact_source_import_and_required_pass(self):
        for change in (lambda v, b: v["source_selection"]["selected_target_dependencies"][0].__setitem__("provider_index", 2),
                       lambda v, b: v["source_selection"]["selected_target_dependencies"][0].__setitem__("required_status", "PASS"),
                       lambda v, b: v["source_selection"]["selected_target_dependencies"][0].__setitem__("module", "Other.Module"),
                       lambda v, b: v["source_selection"]["source_order"][1].__setitem__("imports", []),
                       lambda v, b: v["source_selection"]["selected_target_dependencies"][0]["source"].__setitem__("sha256", "0" * 64)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("590998", A.verify_ffba_inline, change)

    def test31_original_provider_counts_and_conditional_unions_are_not_combined(self):
        for change in (lambda v, b: v["provider_policy"].__setitem__("count", True),
                       lambda v, b: v["provider_policy"].__setitem__("retained_unused", 1),
                       lambda v, b: v["provider_policy"].__setitem__("project_source_replays", 1),
                       lambda v, b: v["provider_policy"].__setitem__("required_union", 12),
                       lambda v, b: v["provider_policy"].__setitem__("full_union_after_all_selected_PASS", 13),
                       lambda v, b: v["provider_policy"].__setitem__("bounded_zlib_objects", 0)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("590998", A.verify_ffba_inline, change)

    def test32_original_preparation_freeze_and_resource_guards_remain_exact(self):
        for change in (lambda v, b: v["preparation"].__setitem__("native_processes", 1),
                       lambda v, b: v["review_evidence"]["Root_freeze_review"].__setitem__("status", "PASS"),
                       lambda v, b: v["root_binding_details"].__setitem__("source_binding_exact_field_count", 32),
                       lambda v, b: v["limits"].__setitem__("threads", 2),
                       lambda v, b: v["allowed_axioms"].append("sorryAx"),
                       lambda v, b: v["read_only_route"].__setitem__("request_hard_cap", 751),
                       lambda v, b: v.__setitem__("maximum_artifacts", 17)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("432125", A.verify_ffba_inline, change)

    def test33_inline_ffba_does_not_invent_external_selection_or_continuation(self):
        self.semantic_refusal("432125", A.verify_ffba_inline,
                              lambda v, b: v["source_selection"].__setitem__("authoritative_source_only_selection", {}))
        self.semantic_refusal("432125", A.verify_ffba_inline,
                              lambda v, b: v["unentered_original_admissions"].append({}))
        self.semantic_refusal("432125", A.verify_ffba_inline,
                              lambda v, b: v["source_selection"]["source_order"][0].__setitem__("consumed_predecessor", "old"))
        prepared = self.value("880b1f")
        result = A.verify_ffba_inline(prepared, self.binding("880b1f"))
        self.assertEqual(result["historical_manifest_status"], "PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL")
        self.assertEqual(result["copied_provider_execution_credit"], 0)


    def test34_held_type_plan_preserves_original_source_pass_and_type_rejection(self):
        result = A.verify_held_type(self.value("0d40cc"), self.binding("0d40cc"))
        self.assertEqual(result["historical_source_disposition"], "SOURCE_PASS_TYPE_REJECTED")
        self.assertIs(result["historical_source_consumed"], True)
        self.assertIs(result["historical_source_admitted"], False)
        self.assertIs(result["historical_held_object_admitted"], False)
        self.assertIs(result["corrected_type_pass_observed_here"], False)
        self.assertEqual((result["historical_planned_public_types"], result["historical_planned_structure_fields"],
                          result["historical_planned_ordered_axioms"]), (11, 4, 5))

    def test35_held_type_cannot_reenter_source_or_promote_failed_original_types(self):
        for change in (lambda v, b: v["original_authority"]["complete_subject_evidence"]["disposition"].__setitem__("admitted", True),
                       lambda v, b: v["original_authority"]["complete_subject_evidence"]["original_object"].__setitem__("admitted", True),
                       lambda v, b: v["proof_gate"].__setitem__("original_source_compiler_invocations", 1),
                       lambda v, b: v["proof_gate"].__setitem__("automatic_retry_allowed", True),
                       lambda v, b: v["counts"].__setitem__("source_consumption_delta", 1),
                       lambda v, b: v["corrected_type_descriptor"].__setitem__("public_type_count", 10)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("0d40cc", A.verify_held_type, change)

    def test36_original_transport_metadata_grants_no_download_or_proof_execution(self):
        result = A.verify_transport(self.value("def0a8"), self.binding("def0a8"))
        self.assertEqual(result["historical_transport_run"], 53156075732)
        self.assertEqual(result["historical_transport_artifact"], 18408326917)
        self.assertEqual(len(result["historical_allowed_members"]), 5)
        self.assertIs(result["historical_no_proof_execution"], True)
        self.assertIs(result["transport_executed_here"], False)
        self.assertIs(result["transport_payloads_rehashed_here"], False)
        self.assertEqual(result["original_endpoint_requests_here"], 0)

    def test37_original_transport_caps_members_and_optional_pin_shape_are_exact(self):
        for change in (lambda v, b: v.__setitem__("no_proof_execution", False),
                       lambda v, b: v["limits"].__setitem__("http_requests", 5),
                       lambda v, b: v["allowed_members"].append("extra"),
                       lambda v, b: v.__setitem__("object_member", "../escape"),
                       lambda v, b: v["outer_archive"].__setitem__("git_blob", "0" * 40),
                       lambda v, b: v["outer_archive"].__setitem__("sha256", "bad"),
                       lambda v, b: v.__setitem__("original_run", True)):
            with self.subTest(change=str(change)):
                self.semantic_refusal("def0a8", A.verify_transport, change)

    def test38_table_omissions_extra_roles_and_changed_qualification_refuse(self):
        for change in (lambda d: d["manifests"].pop(),
                       lambda d: d["manifests"].append(copy.deepcopy(d["manifests"][0])),
                       lambda d: d["manifests"][0]["original_roles"].append("research/extra/MANIFEST.json"),
                       lambda d: d["selection"].__setitem__("aggregate_origin_profile_selected", True),
                       lambda d: d.__setitem__("qualification", "PASS"),
                       lambda d: d["dependencies"].append({}),
                       lambda d: d["nonautomatic"].pop()):
            document = copy.deepcopy(self.document)
            change(document)
            with self.subTest(change=str(change)), self.assertRaises(ValueError):
                A.validate_table(document)

    def test39_parent_whole_inverse_old48_bodies_and_existing_caps_are_literal(self):
        parent = A.B.read_regular(TOOLS, "audit_fixed179_manifests.py", CURRENT_PINS["audit_fixed179_manifests.py"]["bytes"])
        self.assertEqual(A.B.identity(parent[:PARENT_BEFORE["bytes"]]), PARENT_BEFORE)
        self.assertEqual(A.B.identity(parent[PARENT_BEFORE["bytes"]:]), PARENT_SUFFIX)
        prior = A.B.read_regular(TOOLS / "tests", "test_audit_fixed179_manifests.py", PRIOR48_AFTER["bytes"])
        self.assertEqual(A.B.identity(prior), PRIOR48_AFTER)
        old, new = PRIOR48_LINE_BEFORE.encode("utf-8"), PRIOR48_LINE_AFTER.encode("utf-8")
        self.assertEqual(prior.count(new), 1)
        self.assertEqual(A.B.identity(prior.replace(new, old, 1)), PRIOR48_BEFORE)
        methods = [n.name for n in ast.walk(ast.parse(prior.decode("utf-8")))
                   if isinstance(n, ast.FunctionDef) and n.name.startswith("test")]
        self.assertEqual(len(methods), 48)
        self.assertEqual((A.MAX_BODY, A.MAX_TABLE, A.MAX_NODES, A.MAX_DEPTH),
                         (1425446, 540582, 200000, 64))
        deep = None
        for _ in range(66):
            deep = [deep]
        with self.assertRaises(ValueError):
            A.F.scan(deep)
        with self.assertRaises(ValueError):
            A.F.scan([None] * A.MAX_NODES)
        self.assertLessEqual(A.DATA_PIN["bytes"], A.MAX_TABLE)

    def test40_complete_input_snapshot_retains_all_thirty_three_original_bodies(self):
        before, after = input_snapshot(), input_snapshot()
        self.assertEqual(before, after)
        originals = {name: pin for name, pin in before.items() if name.startswith("fixture/")}
        self.assertEqual(len(originals), 33)
        self.assertEqual(sum(pin["bytes"] for pin in originals.values()), 2840759)
        self.assertEqual({pin["git_blob"] for pin in originals.values()}, set(self.records))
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
    for name, pin in {**A.DEPENDENCIES, **LEGACY_TABLES, **CURRENT_PINS}.items():
        add("tools/" + name, TOOLS, name, pin)
    for name, pin, count in LEGACY_TESTS:
        add("tools/tests/" + name, TOOLS / "tests", name, pin)
    add("tools/tests/test_audit_fixed179_manifests.py", TOOLS / "tests",
        "test_audit_fixed179_manifests.py", PRIOR48_AFTER)
    add("tools/tests/test_audit_fixed185_manifests.py", TOOLS / "tests", Path(__file__).name)
    if FIXTURES:
        path = Path(FIXTURES)
        add("fixture-index", path.parent, path.name, FIXTURE_PIN)
        document = A.F.strict(A.B.read_regular(path.parent, path.name, FIXTURE_PIN["bytes"]))
        for row in document["files"]:
            add("fixture/" + row["identity"]["git_blob"], path.parent, row["file"], row["identity"])
    else:
        document = A.F.strict(A.B.read_regular(TOOLS, A.DATA_FILE, A.MAX_TABLE))
        for row in document["manifests"] + document["nonautomatic"]:
            add("fixture/" + row["identity"]["git_blob"], ROOT, row["canonical_path"], row["identity"])
    return selected


def main():
    global FIXTURES
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    FIXTURES = args.fixtures
    before_inputs = input_snapshot()
    names = unittest.defaultTestLoader.getTestCaseNames(Fixed185ManifestTests)
    if len(names) != 40 or any(not name.startswith("test%02d_" % n) for n, name in enumerate(names, 1)):
        raise ValueError("Exact forty fixed185 method domain")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixed185ManifestTests)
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
    report = {"schema": "p196.fixed185-manifest-tests.v1", "status": "PASS" if complete else "FAIL",
              "tests_expected": 40, "tests_run": result.testsRun, "methods": names,
              "expected_ids": expected, "started_ids": result.started_ids, "passed_ids": result.passed_ids,
              "failures": [{"case": str(case), "detail": detail} for case, detail in result.failures],
              "errors": [{"case": str(case), "detail": detail} for case, detail in result.errors],
              "skipped": [{"case": str(case), "reason": reason} for case, reason in result.skipped],
              "expected_failures": [{"case": str(case), "detail": detail} for case, detail in result.expectedFailures],
              "unexpected_successes": [str(case) for case in result.unexpectedSuccesses],
              "inputs_before": before_inputs, "inputs_after": after_inputs, "post_input_error": post_input_error,
              "whole_original_bodies": 33, "whole_original_bytes": 2840759,
              "automatic_bodies": 31, "automatic_original_roles": 37,
              "new_automatic_bodies": 31, "existing_alias_new_roles": 0,
              "nonautomatic_selection_bodies": 2, "nonautomatic_selection_roles": 2,
              "local_dependencies": 0, "literal_prior_methods": 442,
              "native_execution": False, "external_payload_acquisition": False,
              "aggregate_origin_profile_selected": False, "current_authority": None}
    encoded = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    if len(encoded) > 16 * 1024 * 1024:
        raise ValueError("Finite complete report exceeded; full stderr remains diagnostic evidence")
    if args.evidence:
        path = Path(args.evidence)
        path.write_bytes(encoded)
        if path.read_bytes() != encoded:
            raise ValueError("Complete test report readback")
    print("FIXED185_ACTUAL_CASES " + json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
