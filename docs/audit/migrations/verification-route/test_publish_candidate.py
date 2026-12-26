import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest
from test_import_source_bundle import SourceTransportTests, git
from publish_candidate import REVIEW_REF

class PublicationTests(unittest.TestCase):
    setUp = SourceTransportTests.setUp
    tearDown = SourceTransportTests.tearDown
    run_import = SourceTransportTests.run_import

    def publish(self, change=None):
        result, receipt = self.run_import()
        self.assertEqual(result.returncode, 0, result.stderr)
        if change:
            receipt.update(change)
            (self.root/"receipt.json").write_text(json.dumps(receipt))
        manifest = self.root/"manifest.json"
        result = subprocess.run([sys.executable, str(Path(__file__).with_name("publish_candidate.py")),
            "--manifest", str(manifest), "--manifest-sha256", hashlib.sha256(manifest.read_bytes()).hexdigest(),
            "--transport-receipt", str(self.root/"receipt.json"), "--expected-commit", self.candidate,
            "--expected-tree", self.tree, "--receipt", str(self.root/"publication.json")],
            cwd=self.target, capture_output=True)
        self.assertEqual(git(self.origin, "rev-parse", "HEAD"), self.carrier)
        return result, json.loads((self.root/"publication.json").read_bytes())

    def test_publishes_only_review_ref_and_checks_readback(self):
        result, receipt = self.publish()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(git(self.origin, "rev-parse", REVIEW_REF), self.candidate)
        self.assertEqual(receipt["status"], "review-ref-published")
        self.assertFalse(receipt["main_updated"])

    def test_receipt_candidate_mismatch_blocks_push(self):
        result, receipt = self.publish({"candidate_commit":self.carrier})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate identity mismatch",receipt["error"])
        self.assertNotEqual(subprocess.run(["git","-C",str(self.origin),"rev-parse","--verify",REVIEW_REF],capture_output=True).returncode,0)

    def test_follow_tags_configuration_cannot_publish_extra_refs(self):
        git(self.target, "config", "push.followTags", "true")
        git(self.target, "-c", "user.name=Publication Boundary Test", "-c",
            "user.email=publication@example.invalid", "tag", "-a", "unexpected-review-tag",
            "-m", "annotated tag must remain local", self.base)
        self.assertEqual(git(self.target, "cat-file", "-t", "refs/tags/unexpected-review-tag"), "tag")
        before = set(git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)").splitlines())
        result, receipt = self.publish()
        self.assertEqual(result.returncode, 0, result.stderr)
        after = set(git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)").splitlines())
        self.assertEqual(after, before | {REVIEW_REF + " " + self.candidate})
        self.assertEqual(receipt["status"], "review-ref-published")

    def test_failed_transport_blocks_push(self):
        result, receipt = self.publish({"status":"source-transport-failed"})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("did not pass", receipt["error"])

    def test_unsupported_native_claim_blocks_push(self):
        result, receipt = self.publish({"native_verification":"passed"})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unsupported acceptance claim", receipt["error"])

def load_tests(loader, tests, pattern):
    return loader.loadTestsFromTestCase(PublicationTests)

if __name__ == "__main__":
    unittest.main()
