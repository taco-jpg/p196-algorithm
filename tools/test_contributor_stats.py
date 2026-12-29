"""Offline tests using disposable Git histories and a stub metadata endpoint."""
from contextlib import redirect_stdout
from io import BytesIO, StringIO
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import contributor_stats as stats


class Contributors(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.path = self.root / "repo"
        self.path.mkdir()
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Example | User")
        self.git("config", "user.email", "example@example.invalid")

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.path), *args],
                                       env=stats.ENV).decode().strip()

    def commit(self, name="test"):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", name)
        return self.git("rev-parse", "HEAD")

    def repo(self):
        return stats.Repo(self.path, "main")

    def report(self, old=None, **opts):
        return stats.calculate(self.repo(), stats.decode(old) if old else None, **opts)

    def test_root_empty_binary_renames_and_odd_paths(self):
        self.commit()
        file = self.path / "a\tb\n@name"
        file.write_bytes(b"one\ntwo\nthree\nfour")
        self.commit()
        file = file.rename(self.path / "moved")
        self.commit()
        file = file.rename(self.path / "changed")
        file.write_bytes(b"one\ntwo\nthree\nfive")
        self.commit()
        (self.path / "binary").write_bytes(b"a\0b\n")
        self.commit()
        self.commit()
        table = self.report()
        self.assertIn("Example &#124; User", table)
        self.assertNotIn("example.invalid", table)
        self.assertIn("2 are empty", table)
        self.assertEqual(list(stats.decode(table)["totals"].values()), [[4, 5, 1, 1]])
        self.assertEqual(self.report(table), table)

    def test_high_water_includes_newly_reachable_side_branch(self):
        file = self.path / "root"
        file.write_text("A\n")
        self.commit()
        self.git("switch", "-q", "-c", "side")
        (self.path / "other").write_text("B\nC\n")
        side = self.commit()
        self.git("switch", "-q", "main")
        file.write_text("D\n")
        self.commit()
        first = self.report()
        self.git("merge", "-q", "--no-ff", "-m", "merge", "side")
        repo = self.repo()
        with patch.object(repo, "numstat", wraps=repo.numstat) as diffs:
            result = stats.calculate(repo, stats.decode(first))
        diffs.assert_called_once_with([side])
        self.assertEqual(result, self.report())
        self.assertIn("1 are merges", result)
        self.assertEqual(list(stats.decode(result)["totals"].values()), [[3, 4, 1, 0]])

    def test_mailmap_uses_the_pinned_tree(self):
        (self.path / "f").write_text("A\n")
        self.commit()
        old = self.report()
        self.git("config", "user.email", "alias@example.invalid")
        file = self.path / ".mailmap"
        file.write_text("Canonical <example@example.invalid> <alias@example.invalid>\n"
                        "Canonical <example@example.invalid>\n")
        self.commit()
        file.write_text("Uncommitted <example@example.invalid>\n")
        report = self.report()
        self.assertIn("Canonical", report)
        self.assertNotIn("Uncommitted", report)
        self.assertEqual(len(stats.decode(report)["totals"]), 1)
        with self.assertRaisesRegex(ValueError, "mailmap changed"):
            self.report(old)

    def test_reject_shallow_corrupt_and_unrelated_history(self):
        (self.path / "a").write_text("one\n")
        root = self.commit()
        (self.path / "b").write_text("two\n")
        self.commit()
        table = self.report()
        target = self.root / "shallow"
        self.git("clone", "-q", "--depth=1", self.path.as_uri(), str(target))
        with self.assertRaisesRegex(ValueError, "shallow"):
            stats.Repo(target, "main")
        with self.assertRaises(ValueError):
            stats.decode(table.replace(stats.MARK, stats.MARK + "bad"))
        with self.assertRaises(subprocess.CalledProcessError):
            stats.calculate(stats.Repo(self.path, root), stats.decode(table))

    def test_missing_object_is_unmeasured_until_retry(self):
        f = self.path / "first"
        f.write_text("1\n")
        self.commit()
        f.rename(self.path / "second")
        self.commit()
        (self.path / "third").write_text("3\n")
        self.commit()
        full = self.report()
        sha = self.git("rev-parse", "HEAD:second")
        blob = self.path / ".git" / "objects" / sha[:2] / sha[2:]
        saved = blob.rename(self.root / "saved")
        wanted = BytesIO()
        self.report(missing_out=wanted)
        self.assertEqual(wanted.getvalue(), (sha + "\n").encode())
        partial = self.report(partial=True)
        self.assertIn("1 of 3", partial)
        saved.rename(blob)
        self.assertEqual(self.report(partial, partial=True), partial)
        self.assertEqual(self.report(partial, retry=True), full)

    def test_refresh_reuses_filtered_cache_and_ignores_old_blobs(self):
        self.git("config", "uploadpack.allowFilter", "true")
        link = self.root / "upstream.git"
        link.symlink_to(self.path, target_is_directory=True)
        cache = self.root / "cache.git"
        (self.path / "untouched").write_text("early archive\n")
        (self.path / "file").write_text("old\n")
        self.commit()
        baseline = stats.decode(self.report())
        (self.path / "file").write_text("changed\n")
        self.commit()
        with patch.object(stats, "URL", link.as_uri()[:-4]):
            report = stats.calculate(stats.refresh(cache, baseline), baseline)
            self.assertEqual(report, self.report())
            current = stats.decode(report)
            self.assertEqual(stats.calculate(stats.refresh(cache, current), current), report)
            oid = self.git("rev-parse", "HEAD:untouched")
            self.assertIn(b"missing", stats.Repo(cache, "origin/main").run(
                "cat-file", "--batch-check", data=(oid + "\n").encode()))

    def test_per_commit_metadata_and_local_increment(self):
        (self.path / "file").write_text("one\n")
        sha = self.commit()
        def response(req, timeout):
            query = json.loads(req.data)["query"]
            self.assertEqual(re.findall('oid:"([0-9a-f]+)"', query), [sha])
            data = {"rateLimit": {"remaining": 90},
                    "repository": {"c0": {"oid": sha, "additions": 1, "deletions": 0}}}
            return BytesIO(json.dumps({"data": data}).encode())
        with patch.dict(os.environ, {"GH_TOKEN": "stub"}), \
                patch("urllib.request.urlopen", response), redirect_stdout(StringIO()):
            first = self.report(github=True)
        (self.path / "file").write_text("two\n")
        self.commit()
        new = self.report(first)
        self.assertEqual(stats.decode(new)["totals"], stats.decode(self.report())["totals"])
        self.assertEqual(stats.decode(new)["github"], 1)


if __name__ == "__main__":
    unittest.main()
