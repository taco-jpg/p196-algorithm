import copy
import tempfile
import unittest
from pathlib import Path
import subprocess
from unittest.mock import patch

import git_snapshot_reuse as snapshots
import prepare_git_evidence_refs as prep


class PrepareTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=self.root, stderr=subprocess.PIPE)
        self.git = git
        git("init", "-q")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        (self.root / "base").write_text("base")
        git("add", ".")
        git("commit", "-qm", "base")
        self.parent = git("rev-parse", "HEAD").decode().strip()
        (self.root / "new").write_text("new")
        git("add", ".")
        git("commit", "-qm", "snapshot")
        self.source = git("rev-parse", "HEAD").decode().strip()
        git("tag", "custody")
        self.doc = snapshots.describe(self.root, "refs/tags/custody", self.source, self.parent)

    def test_existing_snapshot_never_fetches_payloads(self):
        with patch.object(prep, "fetch") as fetch:
            r = prep.prepare(self.root, [self.doc], True)
            self.assertEqual(r["per_file_blob_count"], 0)
            self.assertEqual(r["tags"], 1)
            fetch.assert_not_called()

    def test_missing_tag_without_permission_fails(self):
        self.git("tag", "-d", "custody")
        with patch.object(prep, "fetch") as fetch:
            with self.assertRaises(ValueError):
                prep.prepare(self.root, [self.doc], False)
            fetch.assert_not_called()

    def test_missing_tag_fetch_is_metadata_only(self):
        self.git("tag", "-d", "custody")
        def local_fixture(_root, *args):
            self.assertEqual(args, ("--depth=1", "--filter=blob:none", "origin",
                                     "refs/tags/custody:refs/tags/custody"))
            self.git("tag", "custody", self.source)
        with patch.object(prep, "fetch", side_effect=local_fixture) as fetch:
            self.assertEqual(prep.prepare(self.root, [self.doc], True)["requested_blob_fetches"], 0)
            fetch.assert_called_once()

    def test_conflicting_or_moved_tag_never_forces(self):
        self.git("tag", "-f", "custody", self.parent)
        with patch.object(prep, "fetch") as fetch:
            with self.assertRaises(ValueError):
                prep.prepare(self.root, [self.doc], True)
            fetch.assert_not_called()
