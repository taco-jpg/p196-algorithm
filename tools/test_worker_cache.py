"""Test offline worker creation using only tiny local Git repositories."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import lean_worker as worker
import worker_cache as cache


def git(directory, *args):
    return subprocess.check_output(
        ["git", "-C", str(directory), *args], text=True, env=cache.environment()
    ).strip()


def snapshot(root):
    return {
        p.relative_to(root): (p.stat().st_mtime_ns, p.stat().st_nlink,
                              hashlib.sha256(p.read_bytes()).digest() if p.is_file() else None)
        for p in root.rglob("*")
    }


class WorkerCacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "retained donor"
        self.objects = self.source / ".git/objects"
        self.dest = self.root / "new worker"
        git(self.root, "init", "-q", "--template=", "--object-format=sha1", str(self.source))
        git(self.source, "config", "user.name", "Test")
        git(self.source, "config", "user.email", "test@example.org")
        git(self.source, "commit", "-qm", "parent", "--allow-empty")
        for name, data in (("lean/A.lean", b"-- source\n"), ("reports/past.bin", b"\0\xff")):
            path = self.source / name
            path.parent.mkdir()
            path.write_bytes(data)
        git(self.source, "add", ".")
        git(self.source, "commit", "-qm", "pinned")
        self.commit = git(self.source, "rev-parse", "HEAD")

    def test_isolated_offline_workers_and_exact_restore(self):
        before = snapshot(self.source)
        poison = {"GIT_DIR": str(self.source / ".git"), "GIT_WORK_TREE": str(self.source),
                  "GIT_OBJECT_DIRECTORY": str(self.objects), "GIT_INDEX_FILE": str(self.root / "bad"),
                  "GIT_COMMON_DIR": str(self.source / ".git"),
                  "GIT_ALTERNATE_OBJECT_DIRECTORIES": str(self.root / "missing"),
                  "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.bare",
                  "GIT_CONFIG_VALUE_0": "true"}
        with patch.dict(os.environ, poison):
            result = worker.create(self.dest, cache=self.objects, expect=self.commit,
                                   allow_cache_mtime=True)
        self.assertEqual(result, self.commit)
        self.assertEqual(git(self.dest, "rev-list", "HEAD"), self.commit)
        self.assertEqual(git(self.dest, "rev-parse", worker.BASE), self.commit)
        self.assertEqual(git(self.dest, "remote"), "")
        self.assertEqual((self.dest / ".git/HEAD").read_text().strip(), self.commit)
        private = self.dest / ".git/objects"
        self.assertEqual((private / "info/alternates").read_text(), f"{self.objects.resolve()}\n")
        files = [p for p in private.rglob("*") if p.is_file()]
        self.assertEqual(files, [private / "info/alternates"])
        self.assertFalse((self.dest / "reports/past.bin").exists())
        (self.dest / "lean/A.lean").write_text("local edit")
        other = self.root / "second"
        with self.assertRaises(ValueError):
            worker.create(other, seed=self.dest)
        worker.create(other, cache=self.objects, expect=self.commit, allow_cache_mtime=True)
        self.assertEqual((other / "lean/A.lean").read_bytes(), b"-- source\n")
        git(other, "sparse-checkout", "disable")
        self.assertEqual((other / "reports/past.bin").read_bytes(), b"\0\xff")
        self.assertEqual((self.dest / "lean/A.lean").read_text(), "local edit")
        self.assertEqual(snapshot(self.source), before)
        self.assertFalse((self.root / "bad").exists())

    def test_packed_store_requires_permission_on_writable_mount(self):
        git(self.source, "repack", "-adq")
        before = snapshot(self.objects)
        args = [sys.executable, "-B", worker.__file__, str(self.dest),
                "--cache", str(self.objects), "--expect", self.commit]
        denied = subprocess.run(args, capture_output=True, text=True)
        self.assertNotEqual(denied.returncode, 0)
        self.assertIn("--allow-cache-mtime", denied.stderr)
        self.assertFalse(self.dest.exists())
        self.assertEqual(snapshot(self.objects), before)
        subprocess.run([*args, "--allow-cache-mtime"], check=True, capture_output=True)
        self.assertEqual(git(self.dest, "rev-parse", "HEAD"), self.commit)
        git(self.dest, "sparse-checkout", "disable")
        git(self.dest, "sparse-checkout", "set", "--cone", "lean")
        # Git can refresh timestamps. Every byte and link count must survive.
        self.assertEqual({p: row[1:] for p, row in snapshot(self.objects).items()},
                         {p: row[1:] for p, row in before.items()})

    def test_read_only_mount_and_unknown_mount_flags(self):
        with patch.object(os, "ST_RDONLY", 1, create=True):
            with patch.object(os, "statvfs", create=True) as info:
                info.return_value.f_flag = 1
                self.assertTrue(cache._read_only_mount(self.objects))
                worker.create(self.dest, cache=self.objects, expect=self.commit)
                self.assertEqual(git(self.dest, "rev-parse", "HEAD"), self.commit)
                info.return_value.f_flag = 0
                self.assertFalse(cache._read_only_mount(self.objects))
        with patch.object(os, "ST_RDONLY", 0, create=True):
            self.assertFalse(cache._read_only_mount(self.objects))

    def test_rejects_timestamp_consent_without_cache(self):
        with self.assertRaisesRegex(ValueError, "requires --cache"):
            worker.create(self.dest, allow_cache_mtime=True)
        self.assertFalse(self.dest.exists())

    def test_rejects_missing_archived_blob_before_checkout(self):
        oid = git(self.source, "rev-parse", "HEAD:reports/past.bin")
        (self.objects / oid[:2] / oid[2:]).rename(self.root / "held-out-blob")
        with self.assertRaisesRegex(ValueError, "restore"):
            worker.create(self.dest, cache=self.objects, expect=self.commit,
                          allow_cache_mtime=True)
        self.assertFalse((self.dest / "lean").exists())

    def test_cache_requires_exact_commit(self):
        for pin in (None, "", self.commit[:12], "main", "HEAD"):
            with self.assertRaises(ValueError):
                worker.create(self.dest, cache=self.objects, expect=pin)
        self.assertFalse(self.dest.exists())
        tree = git(self.source, "rev-parse", "HEAD^{tree}")
        with self.assertRaises(ValueError):
            cache.init_seed(self.dest, self.objects, tree, allow_cache_mtime=True)

    def test_rejects_nested_or_existing_paths_and_chained_cache(self):
        alias = self.root / "alias"
        alias.symlink_to(self.source, target_is_directory=True)
        for dest in (alias / "worker", self.objects / "worker", self.source, alias):
            with self.assertRaises(ValueError):
                cache.init_seed(dest, self.objects, self.commit)
        (self.objects / "info/alternates").write_text("/some/other/cache\n")
        with self.assertRaises(ValueError):
            cache.init_seed(self.dest, self.objects, self.commit)
        self.assertFalse(self.dest.exists())

    @unittest.skipUnless(hasattr(os, "getuid"), "POSIX ownership")
    def test_refuses_another_users_cache(self):
        with patch.object(os, "getuid", return_value=self.objects.stat().st_uid + 1):
            with self.assertRaisesRegex(ValueError, "owned"):
                cache.init_seed(self.dest, self.objects, self.commit)
        self.assertFalse(self.dest.exists())

    def test_bare_cache_and_offline_transport_policy(self):
        bare = self.root / "bare.git"
        (self.source / ".git").rename(bare)
        git(bare, "config", "core.bare", "true")
        with self.assertRaises(ValueError):
            cache.init_seed(bare / "worker", bare / "objects", self.commit)
        worker.create(self.dest, cache=bare / "objects", expect=self.commit,
                      allow_cache_mtime=True)
        self.assertEqual(git(self.dest, "rev-parse", "HEAD"), self.commit)
        blocked = subprocess.run(["git", "ls-remote", bare.as_uri()], capture_output=True,
                                 env=cache.environment())
        self.assertNotEqual(blocked.returncode, 0)
        self.assertIn(b"not allowed", blocked.stderr)
