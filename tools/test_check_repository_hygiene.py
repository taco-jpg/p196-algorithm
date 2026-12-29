"""Exercise the PR command on small local commits without mutating a real checkout."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import check_repository_hygiene as hygiene


class HygieneTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="")

        def put(name, data):
            destination = root / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data if isinstance(data, bytes) else data.encode())

        def git(*args):
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                            "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                           check=True, cwd=root, env=env)

        git("init", "-q")
        put("old.bin", b"a" * hygiene.LARGE)
        put("moved.bin", b"b" * hygiene.LARGE)
        put("small.bin", b"c" * (hygiene.LARGE - 1))
        put("old-copy.bin", b"b" * hygiene.LARGE)
        put("docs/with spaces.md", "# Topic")
        put("README.md", "[renamed](moved.bin) [already missing](stale.md)")
        put("research/checkpoints/README.md", "[old data](p/gone) [retained](p/data)")
        put("research/checkpoints/p/data", "old")
        put("research/checkpoints/p/gone", "old")
        pin = {"bytes": 3, "sha256": hashlib.sha256(b"old").hexdigest()}
        put("research/checkpoints/p/source_manifest.json", json.dumps({"files": {"./data": pin, "../p/gone": pin}}))
        prefix = ".github/workflows/research-2fda-checkpoint"
        publisher = "on:\n  push:\n    branches: [research/checkpoint]\npermissions:\n  contents: write\n"
        put(prefix + "158-publication.yml", publisher)
        git("add", ".")
        git("commit", "-qm", "base")

        put("copies/bad,percent%\n::error::file", b"a" * hygiene.LARGE)
        (root / "moved.bin").rename(root / "new-name.bin")
        put("small-copy.bin", b"c" * (hygiene.LARGE - 1))
        put("reports/research/t/a", b"d" * hygiene.LARGE)
        put("reports/research/t/b", b"d" * hygiene.LARGE)
        put("reports/research/t/README.md", "# Topic")
        put("research/checkpoints/orphan/data.zip", b"x" * hygiene.LARGE)
        put("research/checkpoints/p/data", "new")
        (root / "research/checkpoints/p/gone").unlink()
        put("research/checkpoints/frozen/manifest.json",
            json.dumps({"source_commit": "f" * 40, "files": {"historical": pin}}))
        put("docs/guide.md", "[valid](with%20spaces.md#topic) [root](/docs/) [web](https://example.org)\n"
                             "[broken](gone.md) `[example](absent.md)`")
        put("docs/page.html", '<img src="../missing.png">')
        package = dict(schema="p196-evidence-v1", repository="taco-jpg/p196-algorithm",
                       source_ref="HEAD", source_commit="a" * 40, release_tag="evidence",
                       command="test", toolchain="tool", files=[{"path": "external"}])
        put("docs/audit/evidence/incomplete.json", json.dumps(package))
        package["receipts"] = [{"path": "inline"}]
        put("docs/audit/evidence/envelope.json", json.dumps(package))
        put(prefix + "159-publication.yml", publisher.replace("checkpoint", "checkpoint159"))
        put(prefix + "160-publication.yml", publisher.replace("write", "read"))
        git("add", ".")
        git("commit", "-qm", "candidate")
        put("docs/gone.md", "untracked file")
        command = [sys.executable, "-B", hygiene.__file__, "--base", "HEAD^1"]
        cls.report = subprocess.check_output(command, cwd=root, text=True,
                                             env=dict(env, GITHUB_ACTIONS="true"))

    def test_large_copies_and_moves(self):
        self.assertEqual(self.report.count("Extra copies"), 2)
        self.assertIn("old.bin", self.report)
        self.assertIn("reports/research/t/a", self.report)
        self.assertNotIn("small", self.report)
        self.assertNotIn("new-name", self.report)
        self.assertIn("bad%2Cpercent%25%0A%3A%3Aerror%3A%3Afile", self.report)
        self.assertNotIn("\n::error", self.report)

    def test_only_missing_local_links_in_committed_documents(self):
        self.assertEqual(self.report.count("Missing local link target"), 4)
        self.assertIn("file=docs/guide.md,line=2", self.report)
        self.assertIn("docs/gone.md", self.report)
        self.assertIn("missing.png", self.report)

    def test_unchanged_ancestor_readmes_only_flag_new_breakage(self):
        self.assertIn("file=README.md,line=1::Missing local link target moved.bin", self.report)
        self.assertIn("file=research/checkpoints/README.md,line=1::Missing local link target", self.report)
        self.assertNotIn("stale.md", self.report)

    def test_stale_evidence_and_orphans(self):
        self.assertIn("SHA-256 differ for research/checkpoints/p/data", self.report)
        self.assertIn("Missing local manifest target research/checkpoints/p/gone", self.report)
        self.assertIn("Incomplete release evidence", self.report)
        self.assertNotIn("envelope.json", self.report)
        self.assertNotIn("historical", self.report)
        self.assertEqual(self.report.count("without a nearby README"), 1)
        self.assertIn("orphan/data.zip", self.report)

    def test_only_new_branch_specific_writable_publishers(self):
        self.assertEqual(self.report.count("Numbered branch-specific"), 1)
        self.assertIn("checkpoint159-publication.yml", self.report)
        self.assertNotIn("checkpoint160-publication.yml", self.report)
