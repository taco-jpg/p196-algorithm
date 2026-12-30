import copy
import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

import git_evidence_reuse as tool


class ReuseTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.input = self.root / "run"
        self.input.mkdir()
        self.data = b"\x00test\xff\r\n"
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=self.repo, stderr=subprocess.PIPE)
        self.git = git
        git("init", "-q")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        (self.repo / "payload").write_bytes(self.data)
        (self.repo / "empty").write_bytes(b"")
        (self.repo / "link").symlink_to("payload")
        git("add", ".")
        git("commit", "-qm", "retained")
        self.commit = git("rev-parse", "HEAD").decode().strip()
        git("tag", "immutable-fixture")
        for p in ("first", "second"):
            (self.input / p).write_bytes(self.data)
        (self.input / "stderr").write_bytes(b"")
        self.requests = [{"path": p, "source_path": "payload", "role": "result"} for p in ("first", "second")]
        self.requests.append({"path": "stderr", "source_path": "empty", "role": "compiler-stderr"})
        self.doc = tool.plan(self.repo, self.input, "refs/tags/immutable-fixture",
                             self.commit, "example", "fixture", self.requests)

    def test_reuse_restore_distinct_logical_paths_and_empty(self):
        self.assertEqual(self.doc["entries"][0]["git_blob"], self.doc["entries"][1]["git_blob"])
        self.assertEqual(self.doc["entries"][2]["bytes"], 0)
        self.assertEqual(len(tool.verify(self.repo, self.doc)), 3)
        target = self.root / "restored"
        tool.restore(self.repo, self.doc, target)
        for entry in self.doc["entries"]:
            self.assertEqual((target / entry["path"]).read_bytes(), (self.input / entry["path"]).read_bytes())
        self.assertEqual(self.git("status", "--porcelain"), b"")
        with self.assertRaises(ValueError):
            tool.restore(self.repo, self.doc, target)

    def test_wrong_digest_length_and_role_fail_closed(self):
        for key, val in [("sha256", "0"*64), ("bytes", 1024), ("mode", "100755"),
                         ("git_blob", "0"*40), ("role", "")]:
            altered = copy.deepcopy(self.doc)
            altered["entries"][0][key] = val
            target = self.root / "rejected"
            with self.assertRaises(ValueError):
                tool.restore(self.repo, altered, target)
            self.assertFalse(target.exists())

    def test_path_traversal_and_symlink_rejected(self):
        for name in ("../oops", "x/../oops", "A/.git/config", "/oops", "x\\y"):
            altered = copy.deepcopy(self.doc)
            altered["entries"][0]["path"] = name
            with self.assertRaises(ValueError):
                tool.verify(self.repo, altered)
        altered = copy.deepcopy(self.doc)
        altered["entries"][0]["source_path"] = "link"
        with self.assertRaises(ValueError):
            tool.verify(self.repo, altered)

    def test_pinned_path_matches_blob_not_another_path(self):
        altered = copy.deepcopy(self.doc)
        altered["entries"][0]["source_path"] = "empty"
        with self.assertRaises(ValueError):
            tool.verify(self.repo, altered)

    def test_tag_movement_rejected(self):
        (self.repo / "next").write_text("more")
        self.git("add", ".")
        self.git("commit", "-qm", "next")
        self.git("tag", "-f", "immutable-fixture")
        with self.assertRaises(ValueError):
            tool.verify(self.repo, self.doc)

    def test_input_mismatch_and_absent_empty_fail(self):
        (self.input / "first").write_bytes(b"not same")
        with self.assertRaises(ValueError):
            tool.plan(self.repo, self.input, "refs/tags/immutable-fixture", self.commit,
                      "example", "fixture", self.requests)
        (self.input / "first").write_bytes(self.data)
        (self.input / "stderr").unlink()
        with self.assertRaises(ValueError):
            tool.plan(self.repo, self.input, "refs/tags/immutable-fixture", self.commit,
                      "example", "fixture", self.requests)

    def test_plan_mode_and_duplicate_json_rejected(self):
        (self.input / "first").chmod(0o755)
        with self.assertRaises(ValueError):
            tool.plan(self.repo, self.input, "refs/tags/immutable-fixture", self.commit,
                      "example", "fixture", self.requests)
        path = self.root / "bad.json"
        path.write_text('{"schema":"first","schema":"second"}')
        with self.assertRaises(ValueError):
            tool.read_manifest(path)

    def test_narrow_audit_accepts_only_verified_schema(self):
        rows = []
        self.assertIsNone(tool.inspect("another.json", {}, rows, root=self.repo))
        (self.repo / "reuse_manifest.json").write_text(json.dumps(self.doc))
        result = tool.inspect("reuse_manifest.json", self.doc, rows, root=self.repo)
        self.assertEqual(result["status"], "inspected")
        self.assertEqual(len(rows), 3)
        self.assertTrue(all(not row["compiler_acceptance_claimed"] for row in rows))
        altered = copy.deepcopy(self.doc)
        altered["entries"][0]["sha256"] = hashlib.sha256(b"failure").hexdigest()
        rows = []
        (self.repo / "reuse_manifest.json").write_text(json.dumps(altered))
        result = tool.inspect("reuse_manifest.json", altered, rows, root=self.repo)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertFalse(rows)
