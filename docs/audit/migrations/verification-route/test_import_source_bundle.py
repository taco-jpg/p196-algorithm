import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("import_source_bundle.py")

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE).decode().strip()

class SourceTransportTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.origin = self.root / "origin"
        self.origin.mkdir()
        git(self.origin, "init", "-q")
        git(self.origin, "config", "user.name", "Transport Test")
        git(self.origin, "config", "user.email", "transport@example.invalid")
        (self.origin / "README.md").write_text("original\n")
        git(self.origin, "add", "."); git(self.origin, "commit", "-qm", "baseline")
        self.base = git(self.origin, "rev-parse", "HEAD")
        (self.origin / "subject.txt").write_text("preserved source payload\n")
        git(self.origin, "add", "."); git(self.origin, "commit", "-qm", "subject candidate")
        self.candidate = git(self.origin, "rev-parse", "HEAD")
        self.tree = git(self.origin, "rev-parse", "HEAD^{tree}")
        self.bundle = self.root / "source.bundle"
        git(self.origin, "bundle", "create", str(self.bundle), "HEAD", "^" + self.base)
        git(self.origin, "checkout", "--detach", self.base)
        payload = self.origin / "transport/part000.bin"
        payload.parent.mkdir(); payload.write_bytes(self.bundle.read_bytes())
        git(self.origin, "add", "."); git(self.origin, "commit", "-qm", "immutable source carrier")
        self.carrier = git(self.origin, "rev-parse", "HEAD")
        data = payload.read_bytes()
        part = {"carrier_commit": self.carrier, "path": "transport/part000.bin",
            "git_blob": git(self.origin, "rev-parse", "HEAD:transport/part000.bin"),
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
        self.manifest = {"schema_version": 1, "candidate_commit": self.candidate,
            "candidate_tree": self.tree, "bundles": [{"prerequisites": [self.base],
                "source_commit": self.candidate, "tree": self.tree, "parts": [part],
                "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}]}
        self.target = self.root / "target"; self.target.mkdir()
        git(self.target, "init", "-q"); git(self.target, "remote", "add", "origin", str(self.origin))
        git(self.target, "fetch", "--no-tags", "--depth=1", "origin", self.base)
        git(self.target, "checkout", "--detach", self.base)

    def tearDown(self):
        self.temporary.cleanup()

    def run_import(self, document=None, expected_commit=None, manifest_digest=None):
        raw = (json.dumps(document or self.manifest, indent=2) + "\n").encode()
        path = self.root / "manifest.json"; path.write_bytes(raw)
        receipt = self.root / "receipt.json"
        result = subprocess.run([sys.executable, str(SCRIPT), str(path),
            "--sha256", manifest_digest or hashlib.sha256(raw).hexdigest(),
            "--expected-commit", expected_commit or self.candidate,
            "--expected-tree", self.tree, "--receipt", str(receipt)],
            cwd=self.target, capture_output=True)
        self.assertEqual(git(self.target, "rev-parse", "HEAD"), self.base)
        value = json.loads(receipt.read_bytes())
        self.assertFalse(value["main_updated"])
        self.assertEqual(value["native_verification"], "not-run")
        return result, value

    def test_fresh_checkout_fetches_missing_pinned_carrier_and_imports_exact_candidate(self):
        absent = subprocess.run(["git", "-C", str(self.target), "cat-file", "-e", self.carrier], capture_output=True)
        self.assertNotEqual(absent.returncode, 0)
        result, receipt = self.run_import()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(receipt["status"], "source-transport-passed")
        self.assertEqual(git(self.target, "rev-parse", self.candidate + "^{tree}"), self.tree)

    def test_wrong_declared_prerequisite_is_rejected_even_when_both_commits_exist(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["prerequisites"] = [self.carrier]
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("prerequisites differ", receipt["error"])

    def test_expected_candidate_must_match_manifest_before_any_fetch(self):
        result, receipt = self.run_import(expected_commit=self.carrier)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("expected workflow identity", receipt["error"])
        self.assertNotEqual(subprocess.run(["git", "-C", str(self.target), "cat-file", "-e", self.carrier], capture_output=True).returncode, 0)

    def test_corrupt_part_is_rejected(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["parts"][0]["sha256"] = "0" * 64
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("part byte identity mismatch", receipt["error"])

    def test_unsafe_source_path_is_rejected(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["parts"][0]["path"] = "../outside"
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unsafe", receipt["error"])

    def test_wrong_tree_is_rejected(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["tree"] = "0" * 40
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("commit tree mismatch", receipt["error"])

    def test_source_must_be_advertised_bundle_head(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["source_commit"] = self.base
        document["bundles"][0]["tree"] = git(self.origin, "rev-parse", self.base + "^{tree}")
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("advertised bundle head", receipt["error"])

    def test_failure_receipt_exists_for_wrong_manifest_digest(self):
        result, receipt = self.run_import(manifest_digest="0" * 64)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(receipt["status"], "source-transport-failed")
        self.assertEqual(receipt["bundles"], [])

if __name__ == "__main__":
    unittest.main()
