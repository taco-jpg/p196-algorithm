"""Pure acceptance-boundary tests; no Lean, provider execution, or network."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import early333_authority as A

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def load_exact(path, expected_git):
    raw = path.read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    need(actual == expected_git, "Changed original actual-parent fixture")
    return json.loads(raw)

class ActualParentBoundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        config = json.loads((ROOT / "CONFIG.local.json").read_bytes())
        evidence = Path(config["early_intake"]["root"]) / "input/late333_original"
        cls.original = (
            load_exact(evidence / "LEAN_VERIFICATION.json", "d08b00467270cac3839ec27c2827e242fed7d431"),
            load_exact(evidence / "COMPLETION.json", "9f149b5ea0a4de9e2165e614d63732824f4712a8"),
            load_exact(evidence / "acceptance.json", "3a2fc5c46ae69a1d02705c37155754912fb10923"),
        )

    def setUp(self):
        self.outcome, self.completion, self.record = copy.deepcopy(self.original)

    def verify(self):
        A.require_actual_parent(self.outcome, self.completion, self.record, need)

    def test_original_four_gate_parent_is_accepted(self):
        self.verify()

    def test_missing_fourth_gate_is_rejected(self):
        self.outcome["stages"].pop()
        with self.assertRaises(RuntimeError):
            self.verify()

    def test_failed_gate_is_rejected(self):
        self.outcome["stages"][2]["returncode"] = 1
        with self.assertRaises(RuntimeError):
            self.verify()

    def test_changed_query_inventory_is_rejected(self):
        self.outcome["stages"][3]["query_outputs"] = 0
        with self.assertRaises(RuntimeError):
            self.verify()

    def test_unfinished_completion_is_rejected(self):
        self.completion["actual_stages"] = 3
        with self.assertRaises(RuntimeError):
            self.verify()

    def test_wrong_parent_source_is_rejected(self):
        self.completion["source"] = "0" * 40
        with self.assertRaises(RuntimeError):
            self.verify()

    def test_canonical_promotion_is_rejected(self):
        self.record["canonical_pool_admission"] = True
        with self.assertRaises(RuntimeError):
            self.verify()

    def test_integrity_failure_is_rejected(self):
        self.outcome["local_final_integrity_errors"] = ["changed input"]
        with self.assertRaises(RuntimeError):
            self.verify()

if __name__ == "__main__":
    unittest.main()
