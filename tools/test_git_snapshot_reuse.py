import copy
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

import git_snapshot_reuse as tool


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.repo = self.base / "repo"
        self.repo.mkdir()
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        (self.repo / "original").write_text("original")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.parent = self.git("rev-parse", "HEAD").strip()
        folder = self.repo / "snapshot"
        folder.mkdir()
        (folder / "one").write_bytes(b"a\x00b")
        (folder / "two").write_bytes(b"a\x00b")
        (folder / "empty").write_bytes(b"")
        # Git records executable status, not the caller's umask-specific mode.
        for name in ("one", "two", "empty"):
            (folder / name).chmod(0o644)
        (folder / "executable").write_text("#!/bin/sh\n")
        (folder / "executable").chmod(0o755)
        self.git("add", ".")
        self.git("commit", "-qm", "frozen source only")
        self.source = self.git("rev-parse", "HEAD").strip()
        self.git("tag", "custody")
        self.doc = tool.describe(self.repo, "refs/tags/custody", self.source, self.parent)

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True, stderr=subprocess.PIPE)

    def test_exact_metadata_and_restore(self):
        self.assertEqual(self.doc["added_paths"], 4)
        self.assertEqual(self.doc["unique_blobs"], 3)
        target = self.base / "restored"
        receipt = tool.restore(self.repo, self.doc, target)
        self.assertEqual(receipt["snapshot_paths_restored"], 4)
        self.assertFalse((target / "original").exists())
        for f in (self.repo / "snapshot").iterdir():
            restored = target / "snapshot" / f.name
            self.assertEqual(f.read_bytes(), restored.read_bytes())
            self.assertEqual(f.stat().st_mode & 0o777, restored.stat().st_mode & 0o777)
        with self.assertRaises(ValueError):
            tool.restore(self.repo, self.doc, target)

    def test_restore_uses_committed_mode_not_worktree_permissions(self):
        source = self.repo / "snapshot" / "one"
        source.chmod(0o600)
        target = self.base / "committed-mode"
        tool.restore(self.repo, self.doc, target)
        self.assertEqual(source.stat().st_mode & 0o777, 0o600)
        restored = target / "snapshot" / "one"
        self.assertEqual(restored.stat().st_mode & 0o777, 0o644)
        self.assertEqual(source.read_bytes(), restored.read_bytes())
        self.assertEqual((target / "snapshot" / "executable").stat().st_mode & 0o777,
                         0o755)

    def test_corrupt_inventory_pin_fails(self):
        for key, value in [("inventory_sha256", "0"*64), ("source_tree", "0"*40),
                           ("added_paths", 5), ("unique_blobs", 1)]:
            bad = copy.deepcopy(self.doc)
            bad[key] = value
            with self.assertRaises(ValueError):
                tool.checked_records(self.repo, bad)

    def test_reject_moved_tag(self):
        self.git("tag", "-f", "custody", self.parent)
        with self.assertRaises(ValueError):
            tool.checked_records(self.repo, self.doc)

    def test_modified_original_cannot_be_archive_pointer(self):
        (self.repo / "original").write_text("changed")
        self.git("add", ".")
        self.git("commit", "-qm", "original change")
        source = self.git("rev-parse", "HEAD").strip()
        self.git("tag", "second")
        with self.assertRaises(ValueError):
            tool.describe(self.repo, "refs/tags/second", source, self.source)

    def test_audit_rejects_live_snapshot_but_accepts_retired_paths(self):
        path = self.repo / "snapshot_manifest.json"
        path.write_text(json.dumps(self.doc))
        rows = []
        self.assertEqual(tool.inspect(path.name, self.doc, rows, root=self.repo)["status"], "needs-schema-review")
        self.git("rm", "-qr", "snapshot")
        result = tool.inspect(path.name, self.doc, rows, root=self.repo)
        self.assertEqual(result["status"], "inspected-archive-metadata")
        self.assertFalse(result["payload_bytes_rehashed"])
        self.assertFalse(result["compiler_acceptance_claimed"])
        self.assertFalse(rows)

    def test_cancelled_activation_is_metadata_not_native_acceptance(self):
        observed = {"run_id": 1, "job_id": 2, "conclusion": "cancelled", "native_invoked": False,
                    "checkout_conclusion": "cancelled", "native_step_conclusion": "skipped",
                    "receipt_step_conclusion": "failure"}
        doc = tool.describe(self.repo, "refs/tags/custody", self.source, self.parent, observed)
        self.assertEqual(doc["status"], tool.CANCELLED_STATUS)
        self.assertEqual(len(tool.checked_records(self.repo, doc)), 4)
        doc["workflow_observation"]["native_invoked"] = True
        with self.assertRaises(ValueError):
            tool.checked_records(self.repo, doc)

    def test_symlink_is_not_regular_snapshot(self):
        (self.repo / "link").symlink_to("original")
        self.git("add", ".")
        self.git("commit", "-qm", "symlink")
        source = self.git("rev-parse", "HEAD").strip()
        self.git("tag", "symlink")
        with self.assertRaises(ValueError):
            tool.describe(self.repo, "refs/tags/symlink", source, self.source)
