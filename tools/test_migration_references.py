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


if __name__ == "__main__":
    unittest.main()
