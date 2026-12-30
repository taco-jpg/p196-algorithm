"""Exercise the worker helper entirely against a local Git server."""

import hashlib
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import lean_worker as worker


class LeanWorkerTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "source"
        self.seed = self.root / "seed"
        self.other = self.root / "second worker"
        worker.git(self.root, "init", "--quiet", "-b", "main", str(self.source))
        worker.git(self.source, "config", "uploadpack.allowFilter", "true")
        self.files = (
            "README.md", "lean/P196/A.lean", "lean/registry.d/topic/A.json",
            "lean/registry.json", "lean/lakefile.toml", "lean/lean-toolchain",
            "lean/lake-manifest.json", "tools/lean_source.py", "tools/verify.py",
            "calculation/new_structures/certificates/two-epoch-alert-regressions/test_alert_check.py",
            "calculation/decimal_frontier/lattice_kinks/data/lat_p12m9.txt",
        )
        self.omitted = ("calculation/release.zip", "reports/first.bin", "research/second.bin")
        self.payload = b"frozen\x00z\xff"
        for name in self.files + self.omitted:
            p = self.source / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(name.encode() if name in self.files else self.payload)
        worker.git(self.source, "add", ".")
        worker.git(self.source, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                   "-c", "commit.gpgSign=false", "commit", "-qm", "fixture")
        self.commit = worker.git(self.source, "rev-parse", "HEAD")
        remote = patch.object(worker, "REMOTE", self.source.as_uri())
        remote.start()
        self.addCleanup(remote.stop)

    def test_filtered_checkout_and_exact_restore(self):
        self.assertEqual(worker.create(self.seed, expect=self.commit), self.commit)
        for name in self.files:
            self.assertEqual((self.seed / name).read_bytes(), name.encode())
        for name in self.omitted:
            self.assertFalse((self.seed / name).exists())
        payload_id = worker.git(self.source, "rev-parse", "HEAD:" + self.omitted[0])
        missing = worker.git(self.seed, "rev-list", "--objects", "--missing=print", "HEAD")
        self.assertIn("?" + payload_id, missing.splitlines())
        worker.git(self.seed, "sparse-checkout", "add", "/reports/")
        self.assertEqual((self.seed / self.omitted[1]).read_bytes(), self.payload)
        self.assertFalse((self.seed / self.omitted[2]).exists())
        worker.git(self.seed, "sparse-checkout", "disable")
        for name in self.omitted:
            self.assertEqual(hashlib.sha256((self.seed / name).read_bytes()).digest(),
                             hashlib.sha256(self.payload).digest())
        self.assertEqual(worker.git(self.seed, "status", "--porcelain"), "")

    def test_shared_store_isolated_edits_and_pinned_mapping(self):
        worker.create(self.seed)
        worker.git(self.seed, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                   "-c", "commit.gpgSign=false", "commit", "--allow-empty", "-qm", "new work")
        self.assertNotEqual(worker.git(self.seed, "rev-parse", "HEAD"), self.commit)
        changed = self.seed / self.files[1]
        changed.write_text("work in progress")
        self.source.rename(self.root / "offline")
        worker.create(self.other, seed=self.seed, expect=self.commit)
        self.assertEqual(changed.read_text(), "work in progress")
        self.assertEqual((self.other / self.files[1]).read_text(), self.files[1])
        self.assertTrue((self.other / ".git").is_file())
        self.assertEqual(worker.git(self.other, "rev-parse", "HEAD"), self.commit)
        self.assertEqual(worker.git(self.other, "rev-parse", worker.BASE), self.commit)
        self.assertEqual(worker.git(self.other, "rev-parse", "--path-format=absolute",
                                    "--git-common-dir"), str((self.seed / ".git").resolve()))
        self.assertFalse((self.other / self.omitted[0]).exists())

    def test_ignore_inherited_repository_overrides(self):
        isolated = self.root / "unrelated"
        names = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
                 "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES")
        with patch.dict(os.environ, {name: str(isolated) for name in names}):
            worker.create(self.seed, expect=self.commit)
            worker.create(self.other, seed=self.seed)
        self.assertFalse(isolated.exists())
        self.assertEqual(worker.git(self.other, "rev-parse", "HEAD"), self.commit)

    def test_reject_nesting_in_either_direction(self):
        worker.create(self.seed)
        worker.create(self.other, seed=self.seed)
        for seed, parent in ((self.seed, self.other), (self.other, self.seed)):
            with self.assertRaises(ValueError):
                worker.create(parent / "nested", seed=seed, expect=self.commit)
            self.assertFalse((parent / "nested").exists())
            self.assertEqual(worker.git(parent, "status", "--porcelain"), "")

    def test_seed_must_be_the_original_manager(self):
        worker.create(self.seed)
        worker.create(self.other, seed=self.seed)
        third = self.root / "third"
        with self.assertRaises(ValueError):
            worker.create(third, seed=self.other)
        worker.git(self.seed, "remote", "set-url", "origin", self.root.as_uri())
        with self.assertRaises(ValueError):
            worker.create(third, seed=self.seed)
        with self.assertRaises(ValueError):
            worker.create(self.source / "nested")
        with self.assertRaises(ValueError):
            worker.create(self.source / "nested", seed=self.seed)
        self.assertFalse(third.exists())
        self.assertFalse((self.source / "nested").exists())
        for checkout in (self.source, self.seed, self.other):
            self.assertEqual(worker.git(checkout, "status", "--porcelain"), "")

    def test_reject_overwrite_and_moving_tip(self):
        with self.assertRaises(ValueError):
            worker.create(self.source)
        with self.assertRaises(ValueError):
            worker.create(self.seed, expect="0" * 40)
        self.assertFalse((self.seed / "README.md").exists())
        with self.assertRaises(ValueError):
            worker.create(self.other, seed=self.source)
        self.assertFalse(self.other.exists())
