#!/usr/bin/env python3
"""Small isolated Git/scope fixtures; no repository catalog, Lean, or remote calls."""
import csv
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("refresh", Path(__file__).with_name("refresh.py"))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

class ScopeTests(unittest.TestCase):
    def test_changed_history_allowed(self):
        a = {"history": {"sha": "a"}, "source": {"sha": "s"}}
        b = {"history": {"sha": "b"}, "source": {"sha": "s"}}
        m.check_scope(a, b, ["history"])

    def test_changed_source_refused(self):
        with self.assertRaises(RuntimeError):
            m.check_scope({"source": 1}, {"source": 2}, ["history"])

    def test_new_unreviewed_path_refused(self):
        with self.assertRaises(RuntimeError):
            m.check_scope({}, {"unexpected": 1}, ["history"])

    def test_deleted_path_refused(self):
        with self.assertRaises(RuntimeError):
            m.check_scope({"history": 1}, {}, ["history"])

    def test_payload_and_protected_pins(self):
        record = {"mode": "100644", "type": "blob", "sha": "a"}
        payload = [{"path": "source", **record}]
        cfg = {g: {} for g in ("source_files", "registry_files", "import_sources", "protected_files")}
        cfg["source_files"]["source"] = "a"
        m.check_pins({"source": record}, cfg, payload)
        with self.assertRaises(RuntimeError):
            m.check_pins({"source": {**record, "sha": "b"}}, cfg, payload)

    def test_actual_history_csv(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "docs/catalog").mkdir(parents=True)
            data = b"actual current history\n"
            (root / "history.md").write_bytes(data)
            with (root / "docs/catalog/files.csv").open("w", newline="") as stream:
                w = csv.DictWriter(stream, fieldnames=["path", "bytes", "sha256"])
                w.writeheader()
                w.writerow({"path": "history.md", "bytes": len(data), "sha256": m.sha256(data)})
            self.assertEqual(m.history_rows(root, ["history.md"])["history.md"]["source"], m.pin(data))
            (root / "history.md").write_bytes(b"later history\n")
            with self.assertRaises(RuntimeError):
                m.history_rows(root, ["history.md"])

class PushTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.bare = self.root / "remote.git"
        self.repo = self.root / "repo"
        m.git(self.root, "init", "--bare", str(self.bare))
        m.git(self.root, "init", "-b", "main", str(self.repo))
        m.git(self.repo, "remote", "add", "origin", str(self.bare))
        self.tree = m.textgit(self.repo, "mktree", data=b"")
        self.base = m.create_commit(self.repo, self.tree, [], "fixture base")
        m.git(self.repo, "update-ref", "refs/heads/main", self.base)
        m.git(self.repo, "push", "origin", self.base + ":refs/heads/main")
        self.hooks = self.root / "hooks"
        self.hooks.mkdir()
        self.hook = self.hooks / "pre-push"
        self.hook.write_text(m.HOOK)
        self.hook.chmod(0o700)

    def tearDown(self):
        self.temp.cleanup()

    def proposed(self, parent=None):
        return m.create_commit(self.repo, self.tree, [parent or self.base], "fixture proposal")

    def guarded_push(self, proposed, expected):
        return m.git(self.repo, "-c", "core.hooksPath=" + str(self.hooks), "push", "--porcelain",
                     "origin", proposed + ":refs/heads/main", check=False, env={
                         "W20_EXPECTED_MAIN": expected, "W20_PROPOSED_MAIN": proposed})

    def test_normal_nonforce_compare_and_swap(self):
        proposed = self.proposed()
        result = self.guarded_push(proposed, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(m.remote_main(self.repo), proposed)

    def test_advertised_parent_race_rejected(self):
        advanced = m.create_commit(self.repo, self.tree, [self.base], "concurrent update")
        m.git(self.repo, "push", "origin", advanced + ":refs/heads/main")
        result = self.guarded_push(self.proposed(), self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(m.remote_main(self.repo), advanced)
        self.assertIn(b"CAS refused", result.stderr)

    def test_hook_refuses_wrong_ref_or_extra_ref(self):
        proposed = self.proposed()
        env = {**os.environ, "W20_EXPECTED_MAIN": self.base, "W20_PROPOSED_MAIN": proposed}
        for data in [
            f"x {proposed} refs/heads/other {self.base}\n",
            f"x {proposed} refs/heads/main {self.base}\nx {proposed} refs/heads/main {self.base}\n",
            f"x {self.base} refs/heads/main {self.base}\n",
        ]:
            p = subprocess.run([str(self.hook)], input=data.encode(), capture_output=True, env=env)
            self.assertNotEqual(p.returncode, 0)

    def test_non_descendant_cannot_fast_forward(self):
        orphan = m.create_commit(self.repo, self.tree, [], "unrelated root")
        result = self.guarded_push(orphan, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(m.remote_main(self.repo), self.base)

if __name__ == "__main__":
    unittest.main(verbosity=2)

