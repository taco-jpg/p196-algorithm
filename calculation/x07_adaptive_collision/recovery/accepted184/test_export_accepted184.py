"""Narrow184 relation tests; reuse observed171 metadata without running any proof."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("export184", HERE / "export_accepted184.py")
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)

class Relation184Tests(unittest.TestCase):
    def setUp(self):
        self.policy = json.loads((HERE / "export_policy.json").read_text())
        self.prior = json.loads((HERE.parent / "accepted171" / "recovery_map.json").read_text())
        self.current = {row["path"]: {"sha256": row["sha256"], "bytes": row["bytes"]}
                        for row in self.prior["files"]}
        for module in self.policy["new_modules"]:
            for ext in (".lean", ".olean", ".trace"):
                path = "lean/" + module.replace(".", "/") + ext
                data = ("SYNTHETIC_RELATION_TEST_ONLY " + path).encode()
                self.current[path] = {"sha256": M.Previous.hashlib.sha256(data).hexdigest(),
                                      "bytes": len(data)}

    def test_exact921_inheritance_and42_new_entries(self):
        files, delta = M.relation_plan(self.prior, self.current, self.policy)
        self.assertEqual(len(files), 963)
        self.assertEqual(len(delta), 42)
        for ext in (".lean", ".olean", ".trace"):
            self.assertEqual(sum(path.endswith(ext) for path in delta), 14)
        self.assertIn("lean/P196/Agent119EightFamilies/TemporalResidues.olean", delta)
        inherited = {row["path"]: row for row in files if row["archive"] != "delta184"}
        self.assertEqual(inherited, {row["path"]: row for row in self.prior["files"]})
        self.assertTrue(all(row["member"] == row["path"] for row in files
                            if row["archive"] == "delta184"))

    def test_changed_old_object_rejected(self):
        name = next(path for path in self.current if path.endswith(".olean"))
        self.current[name]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Old accepted171 file changed"):
            M.relation_plan(self.prior, self.current, self.policy)

    def test_missing_old_locator_rejected(self):
        self.prior["files"].pop()
        with self.assertRaisesRegex(ValueError, "Prior171 file count"):
            M.relation_plan(self.prior, self.current, self.policy)

    def test_unlisted_new_module_rejected(self):
        self.current["lean/P196/Unexpected.olean"] = {"sha256": "1" * 64, "bytes": 1}
        with self.assertRaisesRegex(ValueError, "exactly old921"):
            M.relation_plan(self.prior, self.current, self.policy)

    def test_missing_new_trace_rejected(self):
        module = self.policy["new_modules"][0]
        del self.current["lean/" + module.replace(".", "/") + ".trace"]
        with self.assertRaisesRegex(ValueError, "exactly old921"):
            M.relation_plan(self.prior, self.current, self.policy)

    def test_duplicate_new_module_policy_rejected(self):
        self.policy["new_modules"][-1] = self.policy["new_modules"][0]
        with self.assertRaisesRegex(ValueError, "exactly14 distinct"):
            M.relation_plan(self.prior, self.current, self.policy)

    def test_wrong_prior_origin_rejected(self):
        self.prior["original_source_commit"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "Prior171 recovery provenance"):
            M.relation_plan(self.prior, self.current, self.policy)

    def test_prior_ledger_mutation_claim_rejected(self):
        self.prior["native_ledger_entries_created_or_modified"] = True
        with self.assertRaisesRegex(ValueError, "Prior171 recovery provenance"):
            M.relation_plan(self.prior, self.current, self.policy)

if __name__ == "__main__":
    unittest.main()
