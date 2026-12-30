"""Keep the fixed earlier organization pipeline out of current acceptance."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import checkpoint_migration
from physical_migration import DEFAULT_MANIFEST, git_blob

LEGACY = b'''import argparse,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--root');p.add_argument('--output');a=p.parse_args()
r=Path(a.root);o=Path(a.output);o.mkdir(parents=True,exist_ok=True)
assert (r/'reports/Agent7/note.txt').read_bytes()==b'original note\\n'
assert not (r/'reports/carry/note.txt').exists()
paths=subprocess.check_output(['git','ls-files','--cached','--others','--exclude-standard','-z'],cwd=r).decode().split('\\0')
assert set(paths)-{''}=={'reports/Agent7/note.txt','tools/audit_organization_snapshot.py'}
(o/'physical_source_audit.json').write_text(json.dumps({'status':'passed','legacy_input':str(r),'index':os.environ['GIT_INDEX_FILE']}))
print('checked exact immutable tree')
'''


class OrganizationSnapshotMigrationTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="p196-organization-scope-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name) / "repo"
        self.root.mkdir()
        self.output = Path(temporary.name) / "audit"
        self.git("init", "--quiet")
        self.put("tools/audit_organization_snapshot.py", LEGACY)
        self.put("reports/Agent7/note.txt", b"original note\n")
        self.git("add", "--all")
        self.commit("historical audit")
        self.base = self.git("rev-parse", "HEAD").decode().strip()
        self.new = "reports/carry/note.txt"
        (self.root / "reports/Agent7/note.txt").unlink()
        self.put(self.new, b"current note with revised links\n")
        original, current = b"original note\n", (self.root / self.new).read_bytes()
        self.document = {"schema_version": 1, "base_commit": self.base,
            "moves": [{"old_path": "reports/Agent7/note.txt", "new_path": self.new,
                "old_blob": git_blob(original), "new_blob": git_blob(current),
                "old_mode": "100644", "new_mode": "100644", "reason": "Migrate note by subject."}],
            "edits": [{"path": self.new, "old_blob": git_blob(original),
                "new_blob": git_blob(current), "reason": "Review exact navigation changes."}]}
        self.save()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, stderr=subprocess.DEVNULL)

    def commit(self, message):
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", message)

    def put(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def save(self):
        self.put(DEFAULT_MANIFEST, json.dumps(self.document).encode())

    def run_audit(self, requested=None, arguments=()):
        return checkpoint_migration.run_historical_organization_snapshot(
            self.root, self.output, self.base if requested is None else requested, list(arguments))

    def test_exact_explicit_context_uses_old_index_without_current_acceptance(self):
        index = (self.root / ".git/index").read_bytes()
        before = (self.root / self.new).read_bytes()
        report, code = self.run_audit()
        self.assertEqual(code, 0, report)
        self.assertEqual(report["status"], "historical-only")
        self.assertEqual(report["historical_audit_status"], "passed")
        self.assertEqual(report["verification_scope"], "historical-baseline-only")
        self.assertEqual(report["physical_migration_validation"], "passed-before-and-after")
        for field in ("current_source_acceptance_claimed", "compiler_acceptance_claimed", "canonical_acceptance_claimed"):
            self.assertIs(report[field], False)
        self.assertFalse((self.output / "physical_source_audit.json").exists())
        historical = json.loads((self.output / report["historical_output"]).read_text())
        self.assertFalse(Path(historical["legacy_input"]).is_relative_to(self.root))
        self.assertFalse(Path(historical["legacy_input"]).exists())
        self.assertFalse(Path(historical["index"]).exists())
        self.assertEqual((self.root / ".git/index").read_bytes(), index)
        self.assertEqual((self.root / self.new).read_bytes(), before)
        self.assertFalse((self.root / "reports/Agent7/note.txt").exists())

    def test_absent_or_different_explicit_context_fails_closed(self):
        for requested in (None, "0" * 40):
            with self.subTest(requested=requested):
                report, code = checkpoint_migration.run_historical_organization_snapshot(
                    self.root, self.output, requested, [])
                self.assertNotEqual(code, 0)
                self.assertEqual(report["status"], "historical-context-rejected")
                self.assertTrue(any("--historical-context" in item for item in report["errors"]))
                self.assertFalse((self.output / "historical_pipeline").exists())

    def test_unreviewed_current_corruption_is_rejected_before_old_pipeline(self):
        self.put(self.new, b"corrupt current destination\n")
        report, code = self.run_audit()
        self.assertNotEqual(code, 0)
        self.assertTrue(any("Physical migration validation failed" in item for item in report["errors"]))
        self.assertFalse((self.output / "historical_pipeline").exists())

    def test_source_mutation_during_old_pipeline_rejects_success(self):
        original_run = checkpoint_migration.subprocess.run
        def run(command, *args, **kwargs):
            result = original_run(command, *args, **kwargs)
            if len(command) > 2 and command[1] == "-B":
                self.put(self.new, b"concurrently changed bytes\n")
            return result
        with patch.object(checkpoint_migration.subprocess, "run", side_effect=run):
            report, code = self.run_audit()
        self.assertNotEqual(code, 0)
        self.assertEqual(report["status"], "historical-context-rejected")
        self.assertEqual(report["historical_audit_status"], "passed")
        self.assertTrue(any("Current inputs changed" in error for error in report["errors"]))
        self.assertFalse(report["current_source_acceptance_claimed"])

    def test_actual_old_pipeline_failure_is_preserved(self):
        self.root.joinpath(DEFAULT_MANIFEST).unlink()
        (self.root / self.new).unlink()
        self.put("reports/Agent7/note.txt", b"bad old note\n")
        self.git("add", "--all")
        self.commit("bad original snapshot fixture")
        self.document.update(base_commit=self.git("rev-parse", "HEAD").decode().strip(), moves=[], edits=[])
        self.save()
        report, code = self.run_audit(requested=self.document["base_commit"])
        self.assertNotEqual(code, 0)
        self.assertEqual(report["historical_audit_status"], "failed")
        self.assertIn("AssertionError", (self.output / "historical_pipeline.log").read_text())

    def test_context_cannot_override_root_output_or_run_inside_repository(self):
        for flag in ("--root", "--output", "--historical-context"):
            report, code = self.run_audit(arguments=[flag, "other"])
            self.assertNotEqual(code, 0)
            self.assertTrue(any("fixed by the adapter" in error for error in report["errors"]))
        with self.assertRaisesRegex(ValueError, "outside"):
            checkpoint_migration.run_historical_organization_snapshot(
                self.root, self.root / "out", self.base, [])


if __name__ == "__main__":
    unittest.main()
