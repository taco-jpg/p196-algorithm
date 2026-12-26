"""Independent synthetic transport boundary probes; never addresses a real remote."""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from test_import_source_bundle import SourceTransportTests, git
from publish_candidate import REVIEW_REF


class TransportBoundaryReview(unittest.TestCase):
    setUp = SourceTransportTests.setUp
    tearDown = SourceTransportTests.tearDown
    run_import = SourceTransportTests.run_import

    def capture(self, label, argv, env=None):
        result = subprocess.run(argv, cwd=self.target, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=30)
        (EVIDENCE / (label + ".log")).write_bytes(result.stdout)
        return result

    def publish(self, label, transport_changes=None):
        imported, transport = self.run_import()
        self.assertEqual(imported.returncode, 0, imported.stderr)
        if transport_changes:
            transport.update(transport_changes)
            (self.root / "receipt.json").write_text(json.dumps(transport))
        manifest = self.root / "manifest.json"
        args = [sys.executable, str(ROOT / "publish_candidate.py"),
                "--manifest", str(manifest), "--manifest-sha256", hashlib.sha256(manifest.read_bytes()).hexdigest(),
                "--transport-receipt", str(self.root / "receipt.json"),
                "--expected-commit", self.candidate, "--expected-tree", self.tree,
                "--receipt", str(self.root / "publication.json")]
        result = self.capture(label, args)
        return result, json.loads((self.root / "publication.json").read_bytes())

    def test_every_missing_part_carrier_is_fetched(self):
        data = self.bundle.read_bytes()
        halves = [data[:len(data)//2], data[len(data)//2:]]
        document = copy.deepcopy(self.manifest)
        parts = []
        for index, content in enumerate(halves):
            relative = "transport/split" + str(index) + ".bin"
            (self.origin / relative).write_bytes(content)
            git(self.origin, "add", relative)
            git(self.origin, "commit", "-qm", "separate source carrier " + str(index))
            carrier = git(self.origin, "rev-parse", "HEAD")
            self.assertNotEqual(subprocess.run(["git", "-C", str(self.target), "cat-file", "-e", carrier],
                                               capture_output=True).returncode, 0)
            parts.append({"carrier_commit": carrier, "path": relative,
                          "git_blob": git(self.origin, "rev-parse", carrier + ":" + relative),
                          "bytes": len(content), "sha256": hashlib.sha256(content).hexdigest()})
        document["bundles"][0]["parts"] = parts
        result, receipt = self.run_import(document)
        (EVIDENCE / "multiple-carrier-import.log").write_bytes(result.stdout + result.stderr)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(receipt["status"], "source-transport-passed")
        for part in parts:
            self.assertEqual(git(self.target, "cat-file", "-t", part["carrier_commit"]), "commit")

    def test_existing_tree_cannot_be_a_carrier_commit(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["parts"][0]["carrier_commit"] = git(self.target, "rev-parse", "HEAD^{tree}")
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not a commit", receipt["error"])
        self.assertEqual(receipt["bundles"], [])

    def test_part_blob_and_size_are_both_bound(self):
        for field, bad, message in [("git_blob", "0" * 40, "Git identity mismatch"),
                                    ("bytes", 1, "byte identity mismatch")]:
            with self.subTest(field=field):
                document = copy.deepcopy(self.manifest)
                document["bundles"][0]["parts"][0][field] = bad
                result, receipt = self.run_import(document)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, receipt["error"])

    def test_declared_prerequisite_superset_is_rejected(self):
        document = copy.deepcopy(self.manifest)
        document["bundles"][0]["prerequisites"].append(self.carrier)
        result, receipt = self.run_import(document)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("prerequisites differ", receipt["error"])

    def test_fetch_failure_observes_started_receipt_and_preserves_exit_code(self):
        raw = (json.dumps(self.manifest, indent=2) + "\n").encode()
        manifest = self.root / "manifest.json"
        manifest.write_bytes(raw)
        receipt_path = self.root / "receipt.json"
        wrapper_dir = self.root / "synthetic-git-wrapper"
        wrapper_dir.mkdir()
        real_git = shutil.which("git")
        program = ("#!" + sys.executable + "\nimport json,os,sys\n"
                   "if sys.argv[1:2] == ['fetch']:\n"
                   "    value=json.load(open(" + repr(str(receipt_path)) + "))\n"
                   "    assert value['status'] == 'started', value\n"
                   "    print('synthetic fetch failed after started receipt', file=sys.stderr)\n"
                   "    raise SystemExit(37)\n"
                   "os.execv(" + repr(real_git) + ", ['git'] + sys.argv[1:])\n")
        wrapper = wrapper_dir / "git"
        wrapper.write_text(program)
        wrapper.chmod(0o755)
        env = dict(os.environ, PATH=str(wrapper_dir) + os.pathsep + os.environ["PATH"])
        argv = [sys.executable, str(ROOT / "import_source_bundle.py"), str(manifest),
                "--sha256", hashlib.sha256(raw).hexdigest(), "--expected-commit", self.candidate,
                "--expected-tree", self.tree, "--receipt", str(receipt_path)]
        result = self.capture("fetch-failure-before-effects", argv, env)
        receipt = json.loads(receipt_path.read_bytes())
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(receipt["status"], "source-transport-failed")
        self.assertEqual(receipt["failed_command_returncode"], 37)
        self.assertIn(b"synthetic fetch failed after started receipt", result.stdout)

    def test_transport_expected_tree_mismatch_prevents_any_push(self):
        before = git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)")
        result, receipt = self.publish("transport-expected-tree-mismatch", {"expected_candidate_tree": "0" * 40})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not bound to the workflow", receipt["error"])
        self.assertEqual(git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)"), before)

    def test_non_fast_forward_candidate_ref_is_never_forced(self):
        git(self.origin, "update-ref", REVIEW_REF, self.carrier)
        before = git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)")
        result, receipt = self.publish("non-fast-forward-publication")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(receipt["status"], "failed")
        self.assertNotEqual(receipt["failed_command_returncode"], 0)
        self.assertIn(b"non-fast-forward", result.stdout)
        self.assertEqual(git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)"), before)

    def test_push_failure_observes_started_receipt_and_preserves_raw_error(self):
        hook = self.origin / ".git/hooks/pre-receive"
        receipt_path = self.root / "publication.json"
        hook.write_text("#!" + sys.executable + "\nimport json,sys\n"
                        "value=json.load(open(" + repr(str(receipt_path)) + "))\n"
                        "assert value['status'] == 'started', value\n"
                        "print('synthetic push rejection after started receipt', file=sys.stderr)\n"
                        "raise SystemExit(43)\n")
        hook.chmod(0o755)
        before = git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)")
        result, receipt = self.publish("push-failure-before-effects")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(receipt["status"], "failed")
        self.assertNotEqual(receipt["failed_command_returncode"], 0)
        self.assertIn(b"synthetic push rejection after started receipt", result.stdout)
        self.assertEqual(git(self.origin, "for-each-ref", "--format=%(refname) %(objectname)"), before)


def load_tests(loader, tests, pattern):
    return loader.loadTestsFromTestCase(TransportBoundaryReview)


if __name__ == "__main__":
    unittest.main()
