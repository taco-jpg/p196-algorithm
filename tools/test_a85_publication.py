"""Exercise fail-closed publication gates without network, remote Git writes or Lean."""
import copy
import hashlib
import json
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch
import subprocess
import tempfile

PATH = Path(__file__).resolve().parents[1] / "calculation/direct196_odd_overflow_5c8c/publication/publish_checked_catalog.py"
spec = importlib.util.spec_from_file_location("a85_publication_test", PATH)
publication = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publication)


class PublicationReceiptTests(unittest.TestCase):
    def receipt(self):
        return {
            "status": "PASS", "source_commit": "fixture", "checked_out_commit": "fixture",
            "invocations": [{"phase": phase, "status": "COMPLETED", "returncode": 0}
                            for phase in ("tests", "write", "check", "references", "checkpoints", "preservation")],
            "declared_outputs": ["fixture" + str(i) for i in range(14)],
            "obsolete_outputs": [], "unexpected_changed_paths": [],
            "missing_outputs": [], "undeleted_obsolete_outputs": [], "head_unchanged": True,
        }

    def check(self, receipt):
        publication.check_receipt(receipt, "fixture", ["fixture" + str(i) for i in range(14)], [])

    def test_exact_passed_scope(self):
        self.check(self.receipt())

    def test_each_failed_or_missing_gate_is_rejected(self):
        for index in range(6):
            with self.subTest(index=index):
                bad = self.receipt()
                bad["invocations"][index]["returncode"] = 1
                with self.assertRaises(ValueError):
                    self.check(bad)
                bad = self.receipt()
                del bad["invocations"][index]
                with self.assertRaises(ValueError):
                    self.check(bad)

    def test_wrong_checkout_or_nonoutput_mutation_is_rejected(self):
        for key, value in (
                ("status", "FAILED"), ("source_commit", "different"),
                ("checked_out_commit", "different"), ("head_unchanged", False),
                ("unexpected_changed_paths", ["lean/P196/Changed.lean"]),
                ("missing_outputs", ["fixture0"]),
                ("undeleted_obsolete_outputs", ["old"]),
                ("declared_outputs", ["fixture0"])):
            with self.subTest(key=key):
                bad = self.receipt()
                bad[key] = value
                with self.assertRaises(ValueError):
                    self.check(bad)

    def original_proof(self):
        # PATH is publication/publish_checked_catalog.py; bind the real immutable
        # report directly instead of mirroring an assumed synthetic schema.
        path = PATH.parent.parent / "verification/publication_A85/official.json"
        raw = path.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), publication.PROOF_SHA)
        return json.loads(raw)

    def test_proof_scope_does_not_accept_fresh_or_partial_replay(self):
        good = self.original_proof()
        publication.check_proof(good)
        self.assertEqual(
            {name: len(row["requested"]) for name, row in good["endpoint_audits"].items()},
            {"Direct196FullAContinuation": 68, "Direct196Overflow": 104})
        for key, value in (("accepted_unchanged_count", 84), ("requested_replay_count", 1),
                           ("incomplete_count", 1)):
            bad = copy.deepcopy(good)
            bad["phases"]["kernel_replay"][key] = value
            with self.assertRaises(ValueError):
                publication.check_proof(bad)

    def test_original_endpoint_project_map_and_each_axiom_binding_are_required(self):
        original = self.original_proof()
        malformed = copy.deepcopy(original)
        malformed["endpoint_audits"] = [{} for _ in range(172)]
        with self.assertRaises(ValueError):
            publication.check_proof(malformed)
        for project in ("Direct196FullAContinuation", "Direct196Overflow"):
            for defect in ("missing_project", "missing_request", "missing_audit", "extra_axiom"):
                with self.subTest(project=project, defect=defect):
                    bad = copy.deepcopy(original)
                    row = bad["endpoint_audits"][project]
                    name = row["requested"][0]
                    if defect == "missing_project":
                        del bad["endpoint_audits"][project]
                    elif defect == "missing_request":
                        row["requested"].pop()
                    elif defect == "missing_audit":
                        del row["observed_axioms"][name]
                    else:
                        row["observed_axioms"][name].append("unverified_axiom")
                    with self.assertRaises(ValueError):
                        publication.check_proof(bad)

    def test_written_tree_detects_after_check_mutation_and_unrelated_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            def local(*args):
                return subprocess.check_output(["git", *args], cwd=root)
            paths = ["out" + str(i) for i in range(14)]
            for path in paths:
                (root / path).write_bytes(b"old")
            (root / "source.txt").write_bytes(b"checked source")
            local("add", ".")
            local("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                  "commit", "-qm", "fixture")
            source = local("rev-parse", "HEAD").decode().strip()
            after = {}
            for path in paths:
                raw = ("checked " + path).encode()
                (root / path).write_bytes(raw)
                after[path] = publication.digest(raw)
            local("add", ".")
            tree = local("write-tree").decode().strip()
            with patch.object(publication, "ROOT", root):
                publication.check_written_tree(tree, source, paths, ["obsolete"], after, set(paths))
                # A mutation after a prior worktree hash must not be published.
                (root / paths[0]).write_bytes(b"unchecked late mutation")
                local("add", paths[0])
                mutated = local("write-tree").decode().strip()
                with self.assertRaises(ValueError):
                    publication.check_written_tree(mutated, source, paths, ["obsolete"], after, set(paths))
                local("read-tree", tree)
                (root / "source.txt").write_bytes(b"unchecked source mutation")
                local("add", "source.txt")
                mutated = local("write-tree").decode().strip()
                with self.assertRaises(ValueError):
                    publication.check_written_tree(mutated, source, paths, ["obsolete"], after, set(paths))
                local("read-tree", tree)
                (root / "obsolete").write_bytes(b"obsolete")
                local("add", "obsolete")
                mutated = local("write-tree").decode().strip()
                with self.assertRaises(ValueError):
                    publication.check_written_tree(mutated, source, paths, ["obsolete"], after,
                                                   set(paths) | {"obsolete"})



if __name__ == "__main__":
    unittest.main()
