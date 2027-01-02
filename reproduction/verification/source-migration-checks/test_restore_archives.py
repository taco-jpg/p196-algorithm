#!/usr/bin/env python3
"""Fixed four-archive selection and real-file preservation refusals."""
from pathlib import Path
import copy
import importlib.util
import json
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("source_migration_restore", HERE / "restore_archives.py")
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)


class Cases(unittest.TestCase):
    def setUp(self):
        self.manifest = M.load_manifest(HERE / "MANIFEST.json")

    def bad(self, value):
        with self.assertRaises(M.R.Refusal):
            M.validate_manifest(value)

    def test01_exact_four_archive_domain(self):
        self.assertEqual(set(self.manifest["roles"]), {"later-additions/evidence", "later-additions/objects", "proof-repairs/evidence", "proof-repairs/objects"})
        self.assertEqual(sum(r["totals"]["parts"] for r in self.manifest["roles"].values()), 52)
        self.assertEqual(sum(r["original_zip"]["bytes"] for r in self.manifest["roles"].values()), 34170318)

    def test02_missing_selected_evidence(self):
        del self.manifest["roles"]["later-additions/evidence"]
        self.bad(self.manifest)

    def test03_unselected_artifact(self):
        self.manifest["roles"]["failed06"] = copy.deepcopy(self.manifest["roles"]["proof-repairs/objects"])
        self.bad(self.manifest)

    def test04_cross_group_archive_swap(self):
        a, b = "later-additions/evidence", "proof-repairs/evidence"
        self.manifest["roles"][a], self.manifest["roles"][b] = self.manifest["roles"][b], self.manifest["roles"][a]
        self.bad(self.manifest)

    def test05_reopen_original_endpoint(self):
        self.manifest["roles"]["later-additions/evidence"]["new_original_requests"] = 1
        self.bad(self.manifest)

    def test06_boolean_request_count(self):
        self.manifest["roles"]["later-additions/evidence"]["new_original_requests"] = False
        self.bad(self.manifest)

    def test07_false_binary_hosting(self):
        self.manifest["roles"]["proof-repairs/objects"]["whole_raw_or_compressed_Git_blob_hosted"] = True
        self.bad(self.manifest)

    def test08_native_acceptance_is_separate(self):
        self.manifest["native_acceptance"] = True
        self.bad(self.manifest)

    def test09_wrong_original_whole_digest(self):
        self.manifest["roles"]["proof-repairs/objects"]["original_zip"]["sha256"] = "0" * 64
        self.bad(self.manifest)

    def test10_gapped_compressed_domain(self):
        self.manifest["roles"]["proof-repairs/objects"]["parts"][1]["compressed_start"] += 1
        self.bad(self.manifest)

    def test11_escaped_carrier_path(self):
        self.manifest["roles"]["proof-repairs/evidence"]["parts"][0]["path"] = "../outside.b64"
        self.bad(self.manifest)

    def test12_boolean_run_counter(self):
        self.manifest["runs"]["proof-repairs"]["run"]["attempt"] = True
        self.bad(self.manifest)

    def test13_existing_output_remains_untouched(self):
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

    def test15_missing_parts_precede_output_creation(self):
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

    def test17_wrong_native_source_family(self):
        self.manifest["runs"]["proof-repairs"]["source_commit"] = self.manifest["runs"]["later-additions"]["source_commit"]
        self.bad(self.manifest)

    def test18_changed_gzip_identity(self):
        self.manifest["roles"]["later-additions/objects"]["compressed"]["git_blob"] = "0" * 40
        self.bad(self.manifest)

    def test19_changed_original_filename(self):
        self.manifest["roles"]["proof-repairs/objects"]["original_source_path"] = "fresh54_products/different.zip"
        self.bad(self.manifest)

    def test20_wrong_independent_qualification(self):
        self.manifest["runs"]["later-additions"]["independent_passive_result"] = self.manifest["runs"]["proof-repairs"]["independent_passive_result"]
        self.bad(self.manifest)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Cases)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"schema": "p196.source-migration-checks.reader-cases.v1", "status": "PASS" if result.wasSuccessful() else "FAIL",
              "executed": result.testsRun, "expected": 20, "failures": len(result.failures), "errors": len(result.errors),
              "skipped": len(result.skipped), "methods": sorted(n for n in dir(Cases) if n.startswith("test")),
              "reader": M.R.identity((HERE / "restore_archives.py").read_bytes()), "literal_reader": M.READER_PIN,
              "manifest": M.MANIFEST_PIN, "original_endpoint_requests": 0, "native_acceptance": False}
    (HERE / "CASES.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    raise SystemExit(0 if result.wasSuccessful() and result.testsRun == 20 else 1)
