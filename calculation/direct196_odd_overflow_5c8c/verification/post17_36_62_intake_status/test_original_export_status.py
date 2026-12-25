#!/usr/bin/env python3
"""Offline regression on seven preserved original export receipts.
Only the API-reader boundary is replaced by sentinels; no network, archive or Lean
operation occurs. The unchanged package receipt predicate is exercised directly.
Hosted API, original ZIP, full-contract and context validation remain mandatory.
"""
import hashlib, importlib.util, json, unittest
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = ROOT / "calculation/direct196_odd_overflow_5c8c"
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value
nine = load("repaired_nine_export_status", BASE/"isolated/post17/accepted_nine17.py")
packages = load("unchanged_package_receipt_guard", BASE/"isolated/ten_layer/accepted_packages.py")
old = json.loads((BASE/"verification/nine_runs17_completed_original/policy.json").read_bytes())
origins = json.loads((HERE/"original_receipt_bindings.json").read_bytes())
CASES = {}
for row in origins:
    raw = (HERE/"original_receipts"/(row["spec"]+".json")).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    CASES[row["spec"]] = json.loads(raw)

class OriginalReceiptStatusRegression(unittest.TestCase):
    def exercise(self, key, use_original_wrong_literal):
        receipt = CASES[key]
        config = nine.export_config(old[key])
        if use_original_wrong_literal:
            config = dict(config, export_status="EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED")
        api_calls = []
        def jread(path):
            return receipt if path.name == "receipt.json" else path.name
        def api_boundary(artifact, run, job, origin):
            self.assertEqual((artifact,run,job),
                ("artifact.original.json","run.original.json","job.original.json"))
            self.assertEqual(origin, old[key]["original"])
            api_calls.append(origin)
        with patch.object(packages, "jread", side_effect=jread):
            if use_original_wrong_literal:
                with self.assertRaisesRegex(ValueError, "^exact read-only export origin$"):
                    packages.validate_export(Path("/synthetic-regression"),config,api_boundary)
            else:
                packages.validate_export(Path("/synthetic-regression"),config,api_boundary)
        self.assertEqual(api_calls,[old[key]["original"]])

def regression(key, old_literal):
    def test(self):
        self.exercise(key, old_literal)
    return test
for key in CASES:
    setattr(OriginalReceiptStatusRegression,"test_original_"+key,regression(key,False))
    setattr(OriginalReceiptStatusRegression,"test_previous_literal_rejected_"+key,regression(key,True))
if __name__ == "__main__":
    unittest.main()
