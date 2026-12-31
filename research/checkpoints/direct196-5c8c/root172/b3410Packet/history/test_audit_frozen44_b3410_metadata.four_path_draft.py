"""Narrow positive/negative fixtures for the four historical manifest inspector.

Requires the exact retained metadata in --repo. Does not download, decode,
restore or execute providers. Optional --inspect-originals executes read-only
Git metadata checks and fails if any original manifest still fails; it never
treats the observed frozen44 live-path conflict as a passing snapshot.
"""
import argparse
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

import audit_frozen44_b3410_metadata as a

REPO = None


class HistoricalMetadataTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = REPO
        cls.raw = {}
        for name, binding in a.BINDINGS.items():
            cls.raw[name] = a.read_metadata(REPO, name, binding["pin"])
        for name, pin in a.SUPPORT_PINS.items():
            cls.raw[name] = a.read_metadata(REPO, name, pin)
        a.verify_helpers(REPO)
        cls.table = a.parse(cls.raw[a.BASE + "/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"])
        cls.plan = a.parse(cls.raw[a.BASE + "/SELECTED129_DEPENDENCY_PLAN.json"])
        cls.manifest = a.parse(cls.raw[a.TRANSPORT + "/MANIFEST.json"])
        cls.aliases = a.parse(cls.raw[a.TRANSPORT + "/carrier_aliases.proposed.json"])
        cls.descriptor = a.parse(cls.raw[a.TRANSPORT + "/NORMALIZED_DESCRIPTOR.json"])
        cls.correction = a.parse(cls.raw[a.TRANSPORT + "/route_corrections.json"])
        cls.table_pin = a.identity(cls.raw[a.BASE + "/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"])
        cls.manifest_pin = a.identity(cls.raw[a.TRANSPORT + "/MANIFEST.json"])
        cls.plan_pin = a.identity(cls.raw[a.BASE + "/SELECTED129_DEPENDENCY_PLAN.json"])

    def assert_bad(self, function, *args):
        with self.assertRaises((ValueError, TypeError, KeyError, IndexError, OSError)):
            function(*args)

    def check_aliases(self, aliases=None, descriptor=None):
        return a.exact_aliases(
            self.aliases if aliases is None else aliases,
            self.descriptor if descriptor is None else descriptor,
            self.table, self.table_pin, self.manifest_pin, self.plan_pin)

    def test_identity_and_strict_json(self):
        self.assertEqual(a.identity(b"")["git_blob"], "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391")
        self.assertEqual(a.parse(b'{"a":[1,true,null]}'), {"a": [1, True, None]})
        for raw in (b'{"a":1,"a":2}', b'{"a":NaN}', b'{"a":Infinity}', b"\xff"):
            with self.subTest(raw=raw):
                self.assert_bad(a.parse, raw)

    def test_pin_validation(self):
        exact = a.identity(b"test")
        self.assertEqual(a.pin_fields(exact), exact)
        mutations = (("bytes", True), ("bytes", -1), ("sha256", "0"*63),
                     ("git_blob", "G"*40), ("sha256", None))
        for key, value in mutations:
            with self.subTest(key=key, value=value):
                bad = dict(exact); bad[key] = value
                self.assert_bad(a.pin_fields, bad)

    def test_metadata_identity_path_and_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            raw = b'{"fixture":true}\n'; pin = a.identity(raw)
            p = root / "a.json"; p.write_bytes(raw)
            self.assertEqual(a.read_metadata(root, "a.json", pin), raw)
            p.write_bytes(raw + b" ")
            self.assert_bad(a.read_metadata, root, "a.json", pin)
            p.write_bytes(raw); p.chmod(0o755)
            self.assert_bad(a.read_metadata, root, "a.json", pin)
            p.chmod(0o644)
            (root / "link.json").symlink_to(p)
            self.assert_bad(a.read_metadata, root, "link.json", pin)
            self.assert_bad(a.read_metadata, root, "../a.json", pin)
            oversized = dict(pin, bytes=a.MAX_METADATA+1)
            self.assert_bad(a.read_metadata, root, "a.json", oversized)

    def test_literal_selected_table(self):
        self.assertEqual(len(a.table_rows(self.table, self.plan)), 129)

    def test_provider_count_and_duplicate(self):
        for mode in ("missing", "duplicate"):
            bad = copy.deepcopy(self.table)
            if mode == "missing":
                bad["rows"].pop()
            else:
                bad["rows"][1]["module"] = bad["rows"][0]["module"]
            with self.subTest(mode=mode):
                self.assert_bad(a.table_rows, bad, self.plan)

    def test_full_selected_record_not_only_triple(self):
        bad = copy.deepcopy(self.table)
        bad["rows"][0]["selected_record"]["unreviewed_extra_authority"] = True
        self.assert_bad(a.table_rows, bad, self.plan)

    def test_raw_source_and_object_identity(self):
        for key in ("raw_source", "raw_object"):
            bad = copy.deepcopy(self.table)
            bad["rows"][0][key]["sha256"] = "0"*64
            with self.subTest(key=key):
                self.assert_bad(a.table_rows, bad, self.plan)

    def test_hierarchical_destination(self):
        bad = copy.deepcopy(self.table)
        bad["rows"][0]["destination"]["object"] = "stage/lib/../wrong.olean"
        self.assert_bad(a.table_rows, bad, self.plan)

    def test_graph_order_and_missing_target(self):
        bad = copy.deepcopy(self.plan)
        bad["topological_order"].reverse()
        self.assert_bad(a.table_rows, self.table, bad)
        bad = copy.deepcopy(self.plan)
        del bad["graph"][bad["target"]["module"]]
        self.assert_bad(a.table_rows, self.table, bad)

    def test_receiver_and_fresh_activity_not_upgraded(self):
        variants = []
        bad = copy.deepcopy(self.table)
        bad["rows"][0]["current_receiver_bytes_verified"] = True; variants.append(bad)
        bad = copy.deepcopy(self.table)
        bad["receiver_overlap"]["overlap_count"] = 129; variants.append(bad)
        bad = copy.deepcopy(self.table)
        bad["fresh_activity"][next(iter(bad["fresh_activity"]))] = 1; variants.append(bad)
        for index, bad in enumerate(variants):
            with self.subTest(index=index):
                self.assert_bad(a.table_rows, bad, self.plan)

    def test_unknown_carrier_and_wrong_encoding(self):
        bad = copy.deepcopy(self.table)
        bad["rows"][0]["object_transport"]["kind"] = "unreviewed-decoder"
        self.assert_bad(a.table_rows, bad, self.plan)
        bad = copy.deepcopy(self.table)
        row = next(r for r in bad["rows"] if r["object_transport"]["kind"] == "ordinary_git_file")
        row["object_transport"]["encoding"] = "raw-unchecked"
        self.assert_bad(a.table_rows, bad, self.plan)

    def test_m203_original_three_stages_only(self):
        bad = copy.deepcopy(self.table)
        row = next(r for r in bad["rows"] if r["module"] ==
                   "P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming")
        row["original_authority"]["original_stages"].append("invented-fourth-stage")
        self.assert_bad(a.table_rows, bad, self.plan)
        bad = copy.deepcopy(self.table)
        bad["authority_policy"]["historical_fourth_gate_imputed"] = True
        self.assert_bad(a.table_rows, bad, self.plan)

    def test_literal_control_manifest(self):
        a.manifest_control(self.manifest, self.table, self.plan)

    def test_false_activation_and_source_status(self):
        for field in ("workflow_activation", "execution_permission_granted_by_manifest",
                      "fresh_controller_reviewed_by_this_packet"):
            bad = copy.deepcopy(self.manifest)
            bad["policy_separation"][field] = True
            with self.subTest(field=field):
                self.assert_bad(a.manifest_control, bad, self.table, self.plan)
        bad = copy.deepcopy(self.manifest)
        bad["target"]["native_status"] = "PASS"
        self.assert_bad(a.manifest_control, bad, self.table, self.plan)

    def test_historical_limits_and_unknown_preserved(self):
        bad = copy.deepcopy(self.manifest)
        bad["policy_separation"]["historical_entrypoint_stage_seconds"] = 600
        self.assert_bad(a.manifest_control, bad, self.table, self.plan)
        bad = copy.deepcopy(self.manifest)
        bad["historical_limitations"]["unrelated_attempts"]["30107"] = "PASS"
        self.assert_bad(a.manifest_control, bad, self.table, self.plan)

    def test_expected_counts_not_measurements(self):
        bad = copy.deepcopy(self.manifest)
        bad["raw_totals_are_expected_not_receiver_measurements"] = False
        self.assert_bad(a.manifest_control, bad, self.table, self.plan)
        bad = copy.deepcopy(self.manifest)
        bad["receiver_observations"][next(iter(bad["receiver_observations"]))] = 1
        self.assert_bad(a.manifest_control, bad, self.table, self.plan)

    def test_exact_physical_locators(self):
        self.assertEqual(len(a.physical_locators(self.table)), 90)

    def test_physical_omission_duplicate_and_pin_conflict(self):
        for mode in ("missing", "duplicate", "pin"):
            bad = copy.deepcopy(self.table)
            if mode == "missing":
                bad["physical_git_inputs"].pop()
            elif mode == "duplicate":
                bad["physical_git_inputs"][1] = copy.deepcopy(bad["physical_git_inputs"][0])
            else:
                bad["physical_git_inputs"][0]["pin"]["bytes"] += 1
            with self.subTest(mode=mode):
                self.assert_bad(a.physical_locators, bad)

    def test_ordered_parts_and_original_qualifications(self):
        bad = copy.deepcopy(self.table)
        bad["archives"]["349"]["parts"][0]["path"] = "archive.part001.b64"
        self.assert_bad(a.physical_locators, bad)
        bad = copy.deepcopy(self.table)
        bad["archives"]["349"]["qualification"] = "NEW_ORIGINAL_PASS"
        self.assert_bad(a.physical_locators, bad)
        bad = copy.deepcopy(self.table)
        bad["archives"]["original334_actions"]["fresh_raw_member_verification"] = True
        self.assert_bad(a.physical_locators, bad)

    def test_aliases_complete(self):
        self.assertEqual(len(self.check_aliases()), 90)

    def test_alias_omission_mode_and_wrong_pin(self):
        for mode in ("missing", "mode", "pin"):
            bad = copy.deepcopy(self.aliases)
            if mode == "missing": bad["entries"].pop()
            elif mode == "mode": bad["entries"][0]["mode"] = "120000"
            else: bad["entries"][0]["sha"] = "0"*40
            with self.subTest(mode=mode):
                self.assert_bad(self.check_aliases, bad)

    def test_descriptor_module_pointer_and_unobserved_commit(self):
        bad = copy.deepcopy(self.descriptor)
        bad["modules"][0]["row_pointer"] = "/rows/1"
        self.assert_bad(self.check_aliases, None, bad)
        bad = copy.deepcopy(self.descriptor)
        bad["fetch_map"]["new_commit"] = "0"*40
        self.assert_bad(self.check_aliases, None, bad)

    def test_exact_two_path_correction_and_inverse(self):
        a.verify_route_correction(
            self.raw[a.TRANSPORT + "/reference/original_transport.json"],
            self.raw[a.BASE + "/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"], self.correction)

    def test_extra_change_and_missing_correction_rejected(self):
        original = self.raw[a.TRANSPORT + "/reference/original_transport.json"]
        selected = self.raw[a.BASE + "/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]
        self.assert_bad(a.verify_route_correction, original, selected+b" ", self.correction)
        bad = copy.deepcopy(self.correction); bad["changes"].pop()
        self.assert_bad(a.verify_route_correction, original, selected, bad)

    def tree_fixture(self):
        aliases = self.check_aliases()
        route = self.manifest["ordinary_m203_routes"]
        original = {}
        for row in self.table["rows"]:
            if row["object_transport"]["kind"] == "ordinary_git_file":
                for key in ("source_transport", "object_transport"):
                    loc = row[key]
                    original[loc["path"]] = ("100644", loc["raw_pin"]["git_blob"])
        original[route["prefix"]+"/ROUTES.json"] = (
            "100644", self.table["m203_original_routes"]["git_blob"])
        return aliases, original

    def test_tree_correspondence_without_payload_read(self):
        aliases, original = self.tree_fixture()
        answers = [
            ("1c3ca192537be4b3f09be997782da3faa81d878d", "fixture-only", aliases),
            ("3ef2d22ce866eb7023fd6f87f1196e56e9f4bb62", "fixture-only", original)]
        with mock.patch.object(a.subtree, "metadata", side_effect=answers) as lookup:
            with mock.patch.object(a.evidence, "payload",
                                   side_effect=AssertionError("Payload read forbidden")):
                result = a.locator_tree_checks(self.repo, self.table, self.manifest, aliases)
        self.assertEqual(lookup.call_count, 2)
        self.assertFalse(result["carrier_or_object_payload_bytes_rehashed"])
        self.assertFalse(result["recorded_payload_sha256_values_recomputed"])

    def test_wrong_live_alias_tree_and_missing_historical_member(self):
        aliases, original = self.tree_fixture()
        with mock.patch.object(a.subtree, "metadata",
                               return_value=("0"*40, "fixture-only", aliases)):
            self.assert_bad(a.locator_tree_checks, self.repo, self.table, self.manifest, aliases)
        original.pop(next(iter(original)))
        with mock.patch.object(a.subtree, "metadata", side_effect=[
                ("1c3ca192537be4b3f09be997782da3faa81d878d", "", aliases),
                ("3ef2d22ce866eb7023fd6f87f1196e56e9f4bb62", "", original)]):
            self.assert_bad(a.locator_tree_checks, self.repo, self.table, self.manifest, aliases)

    def test_original_snapshot_validation(self):
        for name, binding in a.BINDINGS.items():
            if binding["kind"] == "snapshot":
                a.snapshot.validate(a.parse(self.raw[name]))

    def test_cancelled_observation_cannot_claim_native(self):
        name = "research/checkpoints/frozen-native44/CANCELLED_ACTIVATION_MANIFEST.json"
        doc = a.parse(self.raw[name])
        doc["workflow_observation"]["native_invoked"] = True
        self.assert_bad(a.snapshot.validate, doc)

    def test_strict_snapshot_failure_propagates(self):
        name = "research/checkpoints/frozen-native44/CUSTODY_MANIFEST.json"
        doc = a.parse(self.raw[name])
        failure = {"status": "needs-schema-review",
                   "error": "3 frozen snapshot paths remain tracked live",
                   "compiler_acceptance_claimed": False, "payload_bytes_rehashed": False}
        with mock.patch.object(a.snapshot, "inspect", return_value=failure) as original:
            self.assert_bad(a.snapshot_control, self.repo, name, doc, a.BINDINGS[name])
        original.assert_called_once_with(name, doc, [], root=self.repo)

    def test_original_not_live_is_path_based(self):
        path = "research/checkpoints/494839-native311/controller.py"
        records = [("100644", "f"*40, path)]
        with mock.patch.object(a.snapshot, "git", return_value=path.encode()+b"\0"):
            self.assert_bad(a.snapshot.verify_not_live, self.repo, records)
        with mock.patch.object(a.snapshot, "git", return_value=b"other/file.json\0"):
            a.snapshot.verify_not_live(self.repo, records)

    def test_snapshot_success_does_not_claim_payload_or_native(self):
        name = "research/checkpoints/frozen-native44/CUSTODY_MANIFEST.json"
        doc = a.parse(self.raw[name])
        success = {"status": "inspected-archive-metadata",
                   "compiler_acceptance_claimed": False, "payload_bytes_rehashed": False}
        with mock.patch.object(a.snapshot, "inspect", return_value=success):
            result = a.snapshot_control(self.repo, name, doc, a.BINDINGS[name])
        self.assertFalse(result["fresh_native_admission_claimed"])
        self.assertFalse(result["raw_object_bytes_acquired"])

    def test_dispatch_is_narrow_and_fail_closed(self):
        self.assertIsNone(a.inspect("unrelated.json", {"schema": "unrelated"}, [], root=self.repo))
        self.assertIsNone(a.inspect("another-snapshot.json",
                                  {"schema": "p196-git-frozen-snapshot-v1"}, [], root=self.repo))
        self.assertIsNone(a.inspect("unrelated.json", {"schema": []}, [], root=self.repo))
        result = a.inspect("unreviewed-transport.json",
                           {"schema": "p196.b3410.portable129.transport-inventory.v1"},
                           [], root=self.repo)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertIn("Unreviewed", result["error"])
        name = a.BASE + "/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"
        with mock.patch.object(a, "verify", side_effect=OSError("missing retained file")):
            result = a.inspect(name, self.table, [], root=self.repo)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertIn("missing retained file", result["error"])


def main():
    global REPO
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--inspect-originals", action="store_true",
                        help="Run actual strict Git metadata inspection after fixtures; any failed original exits 1.")
    args = parser.parse_args()
    REPO = args.repo.resolve(strict=True)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(HistoricalMetadataTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    summary = {"fixture_tests": result.testsRun, "fixture_failures": len(result.failures),
               "fixture_errors": len(result.errors), "provider_payload_reads": 0,
               "native_execution": False, "originals_inspected": args.inspect_originals}
    if not result.wasSuccessful():
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 1
    if args.inspect_originals:
        inspected = []
        for name, binding in a.BINDINGS.items():
            doc = a.parse(a.read_metadata(REPO, name, binding["pin"]))
            inspected.append(a.inspect(name, doc, [], root=REPO))
        summary["original_results"] = inspected
        summary["original_failures"] = sum(
            item["status"] != "inspected-archive-metadata" for item in inspected)
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 1 if summary.get("original_failures", 0) else 0


if __name__ == "__main__":
    sys.exit(main())
