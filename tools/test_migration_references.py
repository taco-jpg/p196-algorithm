"""Physical navigation must not be hidden behind historical path aliases."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import check_references
from physical_migration import git_blob


class MigratedReferenceTests(unittest.TestCase):
    def fixture(self, directory, *, policy="historical", fragment="original"):
        root = Path(directory)
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        files = {
            "reports/old/Report.md": f"# Frozen report\n\n[Statement](../Target.md#{fragment})\n".encode(),
            "reports/Target.md": b"# Original\n\nAn original scoped statement.\n",
        }
        for name, body in files.items():
            p = root / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(body)
        subprocess.run(["git", "add", "."], cwd=root, check=True)
        subprocess.run(["git", "-c", "user.name=Migration fixture", "-c", "user.email=fixture@example.invalid",
                        "commit", "-qm", "original source identities"], cwd=root, check=True)
        base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        mapping = {"reports/old/Report.md": "reports/prefixes/family/report.md",
                   "reports/Target.md": "reports/foundations/statements.md"}
        moves, edits = [], []
        for old, new in mapping.items():
            body = files[old] if old.endswith("Report.md") else b"# Revised\n\nCurrent source after reference repair.\n"
            p = root / new
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(body)
            (root / old).unlink()
            row = {"old_path": old, "new_path": new, "old_blob": git_blob(files[old]),
                   "new_blob": git_blob(body), "old_mode": "100644", "new_mode": "100644",
                   "reason": "Fixture physical subject migration"}
            if old.endswith("Report.md"):
                row["reference_policy"] = policy
            else:
                edits.append({"path": new, "old_blob": row["old_blob"], "new_blob": row["new_blob"],
                              "reason": "Reviewed fixture source update"})
            moves.append(row)
        document = {"schema_version": 1, "base_commit": base, "scope": "fixture", "moves": moves, "edits": edits}
        manifest = root / "docs/history/physical_migration.json"
        manifest.parent.mkdir(parents=True)
        manifest.write_text(json.dumps(document))
        return root, base, mapping, document

    def test_frozen_reference_uses_original_anchor_and_reports_provenance(self):
        with tempfile.TemporaryDirectory() as directory:
            root, base, mapping, _ = self.fixture(directory)
            result = check_references.check(root)
            self.assertEqual(result["errors"], [])
            rows = [r for r in result["references"] if r["source"] == mapping["reports/old/Report.md"]]
            self.assertEqual(len(rows), 1)
            row = rows[0]
            self.assertEqual(row["status"], "historical-migration-reference")
            self.assertEqual(row["snapshot_commit"], base)
            self.assertEqual(row["snapshot_path"], "reports/Target.md")
            self.assertEqual(row["resolved"], mapping["reports/Target.md"])

    def test_live_document_does_not_receive_a_path_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, _, _ = self.fixture(directory, policy="live")
            result = check_references.check(root)
            self.assertEqual(len(result["errors"]), 1)
            self.assertEqual(result["errors"][0]["status"], "missing-path")

    def test_bad_original_fragment_still_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, _, _ = self.fixture(directory, fragment="missing")
            result = check_references.check(root)
            self.assertEqual(len(result["errors"]), 1)
            self.assertEqual(result["errors"][0]["status"], "missing-anchor")

    def test_tampered_retained_document_is_rejected_before_aliasing(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, mapping, _ = self.fixture(directory)
            (root / mapping["reports/old/Report.md"]).write_text("Altered frozen report\n")
            with self.assertRaisesRegex(ValueError, "Invalid physical migration"):
                check_references.check(root)

    def test_new_live_link_to_removed_old_path_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, _, _ = self.fixture(directory)
            (root / "README.md").write_text("[Old location](reports/old/Report.md)\n")
            result = check_references.check(root)
            self.assertEqual(len(result["errors"]), 1)
            self.assertEqual(result["errors"][0]["source"], "README.md")



    def add_relocated_public_document(self, root, document):
        current, prior = "reports/dynamics/new-result.md", "reports/Agent84Result.md"
        body = b"# Scoped result\n\nConditional source only.\n"
        path = root / current
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
        document["new_files"] = [{"path": current, "blob": git_blob(body), "mode": "100644",
            "reason": "Exact public addition with a recorded literal relocation.",
            "path_relocations": [{"old_path": prior, "new_path": current,
                "source_commit": "a" * 40, "target_commit": "b" * 40,
                "mode": "100644", "bytes": len(body), "git_blob": git_blob(body)}]}]
        (root / "docs/history/physical_migration.json").write_text(json.dumps(document))
        return prior, current

    def test_literal_prior_public_path_resolves_with_explicit_historical_location(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, _, document = self.fixture(directory)
            prior, current = self.add_relocated_public_document(root, document)
            (root / "README.md").write_text(f"Prior source location: \u0060{prior}\u0060.\n")
            result = check_references.check(root)
            self.assertEqual(result["errors"], [])
            rows = [r for r in result["references"] if r["source"] == "README.md"]
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["kind"], "source-path")
            self.assertEqual(rows[0]["resolved"], current)
            self.assertEqual(rows[0]["historical_path"], prior)

    def test_relocation_alias_does_not_make_removed_clickable_links_work(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, _, document = self.fixture(directory)
            prior, current = self.add_relocated_public_document(root, document)
            for target in (prior, "https://github.com/taco-jpg/p196-algorithm/blob/main/" + prior):
                with self.subTest(target=target):
                    (root / "README.md").write_text(f"[Old location]({target})\n")
                    result = check_references.check(root)
                    errors = [r for r in result["errors"] if r["source"] == "README.md"]
                    self.assertEqual(len(errors), 1)
                    self.assertEqual(errors[0]["status"], "missing-path")
            (root / "README.md").write_text(f"[Current location]({current})\n")
            self.assertEqual(check_references.check(root)["errors"], [])

    def test_tampered_public_addition_is_rejected_before_historical_aliasing(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, _, document = self.fixture(directory)
            prior, current = self.add_relocated_public_document(root, document)
            (root / "README.md").write_text(f"Prior source location: \u0060{prior}\u0060.\n")
            (root / current).write_text("Unreviewed stronger theorem\n")
            with self.assertRaisesRegex(ValueError, "Invalid physical migration"):
                check_references.check(root)


if __name__ == "__main__":
    unittest.main()
