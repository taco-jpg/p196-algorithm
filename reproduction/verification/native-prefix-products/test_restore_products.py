#!/usr/bin/env python3
"""Selected two-product domain and real filesystem refusal cases."""
from pathlib import Path
import copy
import importlib.util
import json
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("closed_two_product_restore", HERE / "restore_products.py")
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)


class Cases(unittest.TestCase):
    def setUp(self):
        self.manifest = M.load_manifest(HERE / "MANIFEST.json")

    def bad(self, value):
        with self.assertRaises(M.R.Refusal):
            M.validate_manifest(value)

    def test01_exact_two_product_domain(self):
        self.assertEqual(set(self.manifest["roles"]), {"common04", "common05"})
        self.assertEqual(sum(r["totals"]["parts"] for r in self.manifest["roles"].values()), 160)
        self.assertEqual(sum(r["original_zip"]["bytes"] for r in self.manifest["roles"].values()), 111322830)

    def test02_missing_role(self):
        del self.manifest["roles"]["common04"]
        self.bad(self.manifest)

    def test03_extra_original_artifact(self):
        self.manifest["roles"]["failed06"] = copy.deepcopy(self.manifest["roles"]["common05"])
        self.bad(self.manifest)

    def test04_swapped_selected_artifacts(self):
        a, b = self.manifest["roles"]["common04"], self.manifest["roles"]["common05"]
        self.manifest["roles"]["common04"], self.manifest["roles"]["common05"] = b, a
        self.bad(self.manifest)

    def test05_reopening_original_endpoint(self):
        self.manifest["roles"]["common04"]["new_original_requests"] = 1
        self.bad(self.manifest)

    def test06_false_request_count(self):
        self.manifest["roles"]["common04"]["new_original_requests"] = False
        self.bad(self.manifest)

    def test07_false_complete_binary_hosting(self):
        self.manifest["roles"]["common04"]["whole_raw_or_compressed_Git_blob_hosted"] = True
        self.bad(self.manifest)

    def test08_native_acceptance_claim(self):
        self.manifest["native_acceptance"] = True
        self.bad(self.manifest)

    def test09_changed_original_whole_digest(self):
        self.manifest["roles"]["common05"]["original_zip"]["sha256"] = "0" * 64
        self.bad(self.manifest)

    def test10_gapped_compressed_domain(self):
        self.manifest["roles"]["common05"]["parts"][1]["compressed_start"] += 1
        self.bad(self.manifest)

    def test11_escaped_carrier_path(self):
        self.manifest["roles"]["common04"]["parts"][0]["path"] = "../outside.b64"
        self.bad(self.manifest)

    def test12_boolean_run_counter(self):
        self.manifest["attempt"] = True
        self.bad(self.manifest)

    def test13_existing_output_untouched(self):
        with tempfile.TemporaryDirectory() as value:
            output = Path(value) / "out"
            output.mkdir()
            (output / "sentinel").write_bytes(b"unchanged")
            with self.assertRaisesRegex(M.R.Refusal, "no overwrite"):
                M.restore(HERE / "MANIFEST.json", HERE, output)
            self.assertEqual((output / "sentinel").read_bytes(), b"unchanged")
            self.assertEqual(len(list(output.iterdir())), 1)

    def test14_symlink_carrier_root(self):
        with tempfile.TemporaryDirectory() as value:
            root = Path(value)
            (root / "alias").symlink_to(HERE, target_is_directory=True)
            with self.assertRaisesRegex(M.R.Refusal, "carrier root"):
                M.restore(HERE / "MANIFEST.json", root / "alias", root / "output")
            self.assertFalse((root / "output").exists())

    def test15_missing_parts_before_output(self):
        with tempfile.TemporaryDirectory() as value:
            root = Path(value)
            for role in M.EXPECTED:
                (root / role / "archive-parts").mkdir(parents=True)
            with self.assertRaisesRegex(M.R.Refusal, "part census"):
                M.restore(HERE / "MANIFEST.json", root, root / "output")
            self.assertFalse((root / "output").exists())

    def test16_whole_manifest_tampering(self):
        with tempfile.TemporaryDirectory() as value:
            path = Path(value) / "changed.json"
            path.write_bytes((HERE / "MANIFEST.json").read_bytes() + b" ")
            with self.assertRaisesRegex(M.R.Refusal, "manifest bytes"):
                M.load_manifest(path)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Cases)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"schema": "p196.common06.closed-prefix-reader-cases.v1", "status": "PASS" if result.wasSuccessful() else "FAIL",
        "executed": result.testsRun, "expected": 16, "failures": len(result.failures), "errors": len(result.errors),
        "skipped": len(result.skipped), "methods": sorted(n for n in dir(Cases) if n.startswith("test")),
        "reader": M.R.identity((HERE / "restore_products.py").read_bytes()), "literal_reader": M.READER_PIN,
        "manifest": M.MANIFEST_PIN, "original_endpoint_requests": 0, "native_acceptance": False}
    (HERE / "CASES.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    raise SystemExit(0 if result.wasSuccessful() else 1)
