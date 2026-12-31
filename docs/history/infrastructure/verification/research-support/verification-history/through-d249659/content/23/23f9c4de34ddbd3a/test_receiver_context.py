#!/usr/bin/env python3
"""Pure receiver checks; never restores objects, launches Lean or contacts a network."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("late333_receiver", ROOT / "HOSTED_RUNNER.py")
receiver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(receiver)
PLAN = json.loads((ROOT / "SELECTED26_DEPENDENCY_PLAN.json").read_text())
CLOSED = json.loads((ROOT / "CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_text())

class ReceiverContextTests(unittest.TestCase):
    def test_exact26_is_accepted_without_execution(self):
        rows = receiver.validate_closed_manifest(copy.deepcopy(CLOSED), copy.deepcopy(PLAN))
        self.assertEqual(len(rows),26)
        self.assertEqual(set(rows),set(PLAN["providers"]))

    def test_missing_pair_is_rejected(self):
        value = copy.deepcopy(CLOSED)
        value["rows"].pop()
        with self.assertRaises(receiver.VerificationError):
            receiver.validate_closed_manifest(value,PLAN)

    def test_changed_source_pair_is_rejected(self):
        value = copy.deepcopy(CLOSED)
        value["rows"][0]["raw_source"]["sha256"] = "0"*64
        with self.assertRaises(receiver.VerificationError):
            receiver.validate_closed_manifest(value,PLAN)

    def test_changed_object_pair_is_rejected(self):
        value = copy.deepcopy(CLOSED)
        value["rows"][0]["raw_object"]["bytes"] += 1
        with self.assertRaises(receiver.VerificationError):
            receiver.validate_closed_manifest(value,PLAN)

    def test_missing_original_authority_is_rejected(self):
        value = copy.deepcopy(CLOSED)
        value["rows"][0]["original_authority"] = {}
        with self.assertRaises(receiver.VerificationError):
            receiver.validate_closed_manifest(value,PLAN)

    def test_pending_ancestor_cannot_enter(self):
        value = copy.deepcopy(PLAN)
        value["pending_providers"]["P196.UnselectedAncestor"] = {"status":"SOURCE_ONLY"}
        with self.assertRaises(receiver.VerificationError):
            receiver.validate_closed_manifest(CLOSED,value)

    def test_exact_single_theorem_query(self):
        queries = receiver.TARGETS[0]["source_queries"]
        self.assertEqual(len(queries),1)
        raw = "".join("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                      for _,name in queries).encode()
        result=receiver.parse_queries(raw,queries)
        self.assertEqual(result["expected_output_count"],1)
        with self.assertRaises(receiver.VerificationError):
            receiver.parse_queries(raw.replace(b"Quot.sound",b"sorryAx",1),queries)
        with self.assertRaises(receiver.VerificationError):
            receiver.parse_queries(b"",queries)
        with self.assertRaises(receiver.VerificationError):
            receiver.parse_queries(raw+raw,queries)

    def test_disabled_configuration_stops_before_environment_or_network(self):
        config=json.loads((ROOT/"CONFIG.unactivated.json").read_text())
        self.assertFalse(config["enabled"])
        self.assertIsNone(config["task"])
        with self.assertRaisesRegex(receiver.VerificationError,"Activation is disabled"):
            receiver.validate_activation(config,ROOT/"HOSTED_RUNNER.py")

    def test_source_and_two_audits_remain_exact(self):
        target=receiver.TARGETS[0]
        for kind in ("source","audit","imported_axiom"):
            raw=(ROOT/target[kind+"_archive_path"]).read_bytes()
            receiver.bind_raw(raw,tuple(target[kind+"_pin"]),kind)
            self.assertEqual(receiver.git_blob_sha1(raw),target[kind+"_git_sha1"])
            commands=[line for line in raw.decode().splitlines() if line.lstrip().startswith("#")]
            self.assertEqual(commands,target[kind+"_commands"])

if __name__=="__main__":
    unittest.main(verbosity=2)
