"""Synthetic regressions and mandatory actual custody checks for 21 manifests."""
import argparse
import base64
import copy
import gzip
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock
import audit_closed_provider_archives as audit

class Fixture:
    def __init__(self, encoding="base64"):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name).resolve()
        self.name = "research/checkpoints/synthetic-closed/MANIFEST.json"
        self.data = b"synthetic non-Lean fixture\n" * 30
        compressed = gzip.compress(self.data, mtime=0)
        wire = (base64.b64encode(self.data) if encoding == "base64" else
                compressed if encoding == "gzip" else base64.b64encode(compressed))
        self.parts = []
        for offset in range(0, len(wire), 64):
            raw = wire[offset:offset+64]
            path = "research/checkpoints/synthetic-carrier/part%04d" % len(self.parts)
            target = self.root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            target.chmod(0o644)
            self.parts.append({**audit.original.identity(raw), "order": len(self.parts)+1,
                               "commit": "1"*40, "path": path, "mode": "100644",
                               "offset": offset})
        obj = {"module": "SyntheticProvider", "encoding": encoding, "parts": self.parts,
               "expected_object": {**audit.original.identity(self.data), "permissions": 0o644}}
        if encoding != "base64":
            obj["compressed_object"] = audit.original.identity(compressed)
        self.value = {"schema": audit.SCHEMA, "complete": True,
                      "physical_custody_sha256": "0"*64,
                      "target_order": ["SyntheticTarget"],
                      "accepted_imports": {"SyntheticProvider": ["Std"]},
                      "objects": [obj], "unresolved": [], "activation_enabled": False}
        self.binding = {"provider_count": 1, "part_count": len(self.parts),
                        "targets": ["SyntheticTarget"], "declared_raw_bytes": len(self.data)}
        self.repin()

    def close(self):
        self.temp.cleanup()

    def repin(self):
        raw = (json.dumps(self.value, indent=2)+"\n").encode()
        path = self.root / self.name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        path.chmod(0o644)
        p = audit.original.identity(raw)
        self.binding["pin"] = {"bytes": p["bytes"], "sha256": p["sha256"],
                               "git_blob": p["git_blob_sha1"]}

    def verify(self):
        return audit._verify(self.root, self.name, self.value, self.binding)

class ClosedProviderTests(unittest.TestCase):
    def make(self, encoding="base64"):
        f = Fixture(encoding)
        self.addCleanup(f.close)
        return f

    def reject(self, f):
        with self.assertRaises((ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError)):
            f.verify()

    def test_three_actual_codecs_on_synthetic_bytes(self):
        for encoding in ("gzip", "base64-gzip", "base64"):
            with self.subTest(encoding=encoding):
                r = self.make(encoding).verify()
                self.assertEqual(r["decoded_objects_rehashed"], 1)
                self.assertTrue(r["all_payload_bytes_rehashed"])
                self.assertFalse(r["compiler_acceptance_claimed"])
                self.assertFalse(r["proofs_rerun"])

    def test_cycle_is_rejected(self):
        f = self.make()
        f.value["accepted_imports"]["SyntheticProvider"] = ["SyntheticProvider"]
        f.repin()
        self.reject(f)

    def test_missing_dependency_is_rejected(self):
        f = self.make()
        f.value["accepted_imports"]["SyntheticProvider"] = ["MissingProvider"]
        f.repin()
        self.reject(f)

    def test_duplicate_provider_is_rejected(self):
        f = self.make()
        f.value["objects"].append(copy.deepcopy(f.value["objects"][0]))
        f.binding["provider_count"] = 2
        f.repin()
        self.reject(f)

    def test_wrong_part_offset_is_rejected(self):
        f = self.make()
        f.parts[-1]["offset"] += 1
        f.repin()
        self.reject(f)

    def test_wrong_decoded_object_hash_is_rejected(self):
        f = self.make()
        f.value["objects"][0]["expected_object"]["sha256"] = "0"*64
        f.repin()
        self.reject(f)

    def test_same_size_changed_part_is_rejected(self):
        f = self.make()
        path = f.root / f.parts[0]["path"]
        raw = path.read_bytes()
        path.write_bytes(b"!" + raw[1:])
        self.reject(f)

    def test_missing_part_without_retained_tree_is_rejected(self):
        f = self.make()
        (f.root / f.parts[0]["path"]).unlink()
        with mock.patch.object(audit.git, "lookup", side_effect=ValueError("missing tree")):
            self.reject(f)

    def test_exact_tree_without_payload_is_explicitly_metadata_only(self):
        f = self.make()
        part = f.parts[0]
        (f.root / part["path"]).unlink()
        with mock.patch.object(audit.git, "lookup", return_value=("100644", part["git_blob_sha1"])):
            with mock.patch.object(audit.git, "git",
                                   side_effect=subprocess.CalledProcessError(1, ["git"])):
                r = f.verify()
        self.assertEqual(r["decoded_objects_rehashed"], 0)
        self.assertFalse(r["all_payload_bytes_rehashed"])
        self.assertEqual(r["carrier_status_counts"]["historical-tree-metadata-only"], 1)
        self.assertFalse(r["compiler_acceptance_claimed"])

    def test_wrong_historical_mode_is_rejected(self):
        f = self.make()
        part = f.parts[0]
        (f.root / part["path"]).unlink()
        with mock.patch.object(audit.git, "lookup", return_value=("100755", part["git_blob_sha1"])):
            self.reject(f)

    def test_available_historical_payload_is_rehashed(self):
        f = self.make()
        part = f.parts[0]
        path = f.root / part["path"]
        raw = path.read_bytes()
        path.unlink()
        def fake_git(root, *args):
            if args == ("cat-file", "-s", part["git_blob_sha1"]):
                return str(len(raw)).encode()
            if args == ("cat-file", "blob", part["git_blob_sha1"]):
                return raw
            raise ValueError("unexpected synthetic Git command")
        with mock.patch.object(audit.git, "lookup", return_value=("100644", part["git_blob_sha1"])):
            with mock.patch.object(audit.git, "git", side_effect=fake_git):
                r = f.verify()
        self.assertEqual(r["decoded_objects_rehashed"], 1)
        self.assertEqual(r["carrier_status_counts"]["historical-exact-bytes"], 1)

    def test_unreviewed_closed_path_fails(self):
        f = self.make()
        r = audit.inspect(f.name, f.value, [], root=f.root)
        self.assertEqual(r["status"], "needs-schema-review")

    def test_other_schema_and_original254_keep_their_dispatch(self):
        f = self.make()
        self.assertIsNone(audit.inspect("other.json", {"schema": "other"}, [], root=f.root))
        self.assertIsNone(audit.inspect(audit.original.NAME, f.value, [], root=f.root))

    def test_changed_raw_manifest_is_rejected(self):
        f = self.make()
        path = f.root / f.name
        path.write_bytes(path.read_bytes()+b" ")
        self.reject(f)

    def test_symlink_part_is_rejected(self):
        f = self.make()
        path = f.root / f.parts[0]["path"]
        original = path.with_name("elsewhere")
        path.rename(original)
        path.symlink_to(original.name)
        self.reject(f)

    def test_oversized_manifest_pin_is_rejected(self):
        f = self.make()
        f.binding["pin"]["bytes"] = audit.MAX_MANIFEST_BYTES+1
        self.reject(f)

    def test_reordered_parts_are_rejected(self):
        f = self.make()
        f.parts.reverse()
        f.repin()
        self.reject(f)

    def test_activation_cannot_be_enabled_by_reclassification(self):
        f = self.make()
        f.value["activation_enabled"] = True
        f.repin()
        self.reject(f)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True, type=Path)
    args = parser.parse_args()
    result = unittest.TextTestRunner(verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(ClosedProviderTests))
    actual = []
    for name, binding in audit.BINDINGS.items():
        try:
            root = args.repository.resolve()
            raw = audit.read_fixed(root, name, binding["pin"])
            row = audit.inspect(name, audit.parse(raw), [], root=root)
        except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
            row = {"path": name, "status": "needs-schema-review", "error": str(error)}
        actual.append(row)
    failed = [row for row in actual if row["status"] != "inspected-archive-metadata"]
    print(json.dumps({"schema": "p196-closed-provider-python-tests-v1",
                      "synthetic_tests": result.testsRun,
                      "synthetic_failures": len(result.failures),
                      "synthetic_errors": len(result.errors),
                      "actual_repository_cases": actual,
                      "actual_repository_failures": len(failed),
                      "proofs_rerun": False}, indent=2, sort_keys=True))
    return 0 if result.wasSuccessful() and not failed else 1

if __name__ == "__main__":
    raise SystemExit(main())
