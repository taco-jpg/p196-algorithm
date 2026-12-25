"""Pinned partial-snapshot contexts must not weaken release or active-link checks."""
import csv
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

import check_references as references
import reference_snapshot_context as snapshots


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


class SnapshotContexts(unittest.TestCase):
    def fixture(self, root, text="[prior](../reports/prior.md#original-heading)\n"):
        rows = [{"path": "reports/prior.md", "sha256": "d" * 64, "entry_type": "file"},
                {"path": "docs/index.md", "sha256": "", "entry_type": "file"},
                {"path": "docs/catalog/files.csv", "sha256": "", "entry_type": "file"}]
        stream = io.StringIO()
        writer = csv.DictWriter(stream, fieldnames=["path", "sha256", "entry_type"])
        writer.writeheader()
        writer.writerows(rows)
        members = {"docs/index.md": text.encode(), "docs/catalog/files.csv": stream.getvalue().encode()}
        path = root / "evidence/snapshot.zip"
        path.parent.mkdir(parents=True)
        with zipfile.ZipFile(path, "w") as archive:
            for name, raw in members.items():
                archive.writestr(name, raw)
        raw = path.read_bytes()
        receipt = {
            "source_commit": "a" * 40, "checked_out_commit": "a" * 40,
            "source_tree": "b" * 40, "head_unchanged": True,
            "catalog_tool_sha256": "c" * 64,
            "invocations": [{"phase": phase, "command": ["python3", "tools/research_catalog.py", "--" + phase],
                             "status": "COMPLETED", "returncode": 0} for phase in ("write", "check")],
            "generated_archive": {"bytes": len(raw), "sha256": snapshots.digest(raw), "members": list(members)},
            "declared_outputs": list(members), "declared_output_count": len(members),
            "after": {name: snapshots.digest(data) for name, data in members.items()},
        }
        receipt_path = root / "evidence/receipt.json"
        receipt_path.write_bytes(encoded(receipt))
        entry = {
            "archive": "evidence/snapshot.zip", "bytes": len(raw), "sha256": snapshots.digest(raw),
            "receipt": "evidence/receipt.json", "receipt_sha256": snapshots.digest(encoded(receipt)),
            "source_commit": "a" * 40, "source_tree": "b" * 40,
            "catalog_tool_sha256": "c" * 64, "declared_output_count": len(members),
            "inventory_member": "docs/catalog/files.csv",
            "inventory_sha256": receipt["after"]["docs/catalog/files.csv"],
        }
        (root / "docs").mkdir()
        config = {"schema": 1, "contexts": [entry]}
        (root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json").write_bytes(encoded(config))
        return config, receipt

    def save(self, root, config, receipt=None):
        if receipt is not None:
            raw = encoded(receipt)
            (root / "evidence/receipt.json").write_bytes(raw)
            config["contexts"][0]["receipt_sha256"] = snapshots.digest(raw)
        (root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json").write_bytes(encoded(config))

    def test_exact_original_inventory_is_historical_only(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root)
            report = references.check(root)
            self.assertEqual(report["errors"], [])
            rows = [r for r in report["references"] if r["status"] == "historical-snapshot-path"]
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["resolved"], "reports/prior.md")
            self.assertEqual(rows[0]["source_commit"], "a" * 40)
            self.assertFalse((root / "reports/prior.md").exists())

    def test_unknown_archive_and_active_paths_still_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, "[missing](../reports/absent.md)\n")
            (root / "README.md").write_text("[missing](active-missing.md)\n")
            statuses = {r["status"] for r in references.check(root)["errors"]}
            self.assertEqual(statuses, {"missing-path", "missing-archive-path"})

    def test_unregistered_release_remains_archive_local(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root)
            (root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json").unlink()
            self.assertEqual(len(references.check(root)["errors"]), 1)
            self.assertEqual(references.check(root)["errors"][0]["status"], "missing-archive-path")

    def test_archive_local_heading_is_still_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, "[local](index.md#missing)\n")
            self.assertEqual(references.check(root)["errors"][0]["status"], "missing-anchor")

    def test_archive_bytes_and_receipt_digest_are_bound(self):
        for field in ("archive", "receipt"):
            with self.subTest(field=field), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                config, _ = self.fixture(root)
                path = root / config["contexts"][0][field]
                path.write_bytes(path.read_bytes() + b" ")
                with self.assertRaises(ValueError):
                    snapshots.load_contexts(root)

    def test_source_and_successful_original_commands_are_bound(self):
        for mutation in ("source", "tree", "producer", "failed-check", "duplicate-write"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                config, receipt = self.fixture(root)
                if mutation == "source":
                    receipt["source_commit"] = "e" * 40
                elif mutation == "tree":
                    receipt["source_tree"] = "e" * 40
                elif mutation == "producer":
                    receipt["catalog_tool_sha256"] = "e" * 64
                elif mutation == "failed-check":
                    receipt["invocations"][1]["returncode"] = 1
                else:
                    receipt["invocations"].append(dict(receipt["invocations"][0]))
                self.save(root, config, receipt)
                with self.assertRaises(ValueError):
                    snapshots.load_contexts(root)

    def test_member_and_inventory_digests_are_bound(self):
        for mutation in ("member", "inventory", "members", "outputs"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                config, receipt = self.fixture(root)
                if mutation == "member":
                    receipt["after"]["docs/index.md"] = "e" * 64
                elif mutation == "inventory":
                    config["contexts"][0]["inventory_sha256"] = "e" * 64
                elif mutation == "members":
                    receipt["generated_archive"]["members"].append("missing.md")
                else:
                    receipt["declared_outputs"].append("docs/index.md")
                self.save(root, config, receipt)
                with self.assertRaises(ValueError):
                    snapshots.load_contexts(root)

    def test_context_paths_cannot_escape_and_duplicates_fail(self):
        for mutation in ("escape", "duplicate"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                config, _ = self.fixture(root)
                if mutation == "escape":
                    config["contexts"][0]["receipt"] = "../outside.json"
                else:
                    config["contexts"].append(dict(config["contexts"][0]))
                self.save(root, config)
                with self.assertRaises(ValueError):
                    snapshots.load_contexts(root)

    def test_no_generic_fallback_to_current_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, "[new](../new.md)\n")
            (root / "new.md").write_text("# Current only\n")
            self.assertEqual(references.check(root)["errors"][0]["status"], "missing-archive-path")


if __name__ == "__main__":
    unittest.main()
