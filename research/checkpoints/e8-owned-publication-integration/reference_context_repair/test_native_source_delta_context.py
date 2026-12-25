"""Exact native source snapshots retain strict unknown/current/anchor failures."""
import copy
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


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


class NativeSourceDeltaContexts(unittest.TestCase):
    def save(self, root, config, manifest):
        raw = encoded(manifest)
        (root / "evidence/manifest.json").write_bytes(raw)
        entry = config["contexts"][0]
        entry.update(manifest_bytes=len(raw), manifest_sha256=snapshots.digest(raw))
        (root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json").write_bytes(encoded(config))

    def repack(self, root, config, manifest, members):
        path = root / "evidence/source_delta.zip"
        with zipfile.ZipFile(path, "w") as archive:
            for name, raw in sorted(members.items()):
                archive.writestr(name, raw)
        raw = path.read_bytes()
        manifest["delta"].update(bytes=len(raw), sha256=snapshots.digest(raw))
        config["contexts"][0].update(bytes=len(raw), sha256=snapshots.digest(raw))
        self.save(root, config, manifest)

    def fixture(self, root, text="[prior](../reports/prior.md#original-heading)\n"):
        (root / "evidence").mkdir()
        (root / "docs").mkdir()
        plan_path = "research/source_plan.json"
        plan = b'{"fixture":true}\n'
        rows = [
            {"path": "reports/prior.md", "sha256": "d" * 64, "entry_type": "file"},
            {"path": "tools/research_catalog.py", "sha256": "c" * 64, "entry_type": "file"},
            {"path": "docs/index.md", "sha256": "", "entry_type": "generated"},
            {"path": "docs/catalog/files.csv", "sha256": "", "entry_type": "generated"},
            {"path": plan_path, "sha256": snapshots.digest(plan), "entry_type": "file"},
        ]
        stream = io.StringIO()
        writer = csv.DictWriter(stream, fieldnames=["path", "sha256", "entry_type"])
        writer.writeheader(); writer.writerows(rows)
        inventory = stream.getvalue().encode()
        members = {"docs/index.md": text.encode(), "docs/catalog/files.csv": inventory, plan_path: plan}
        changes = []
        for name, raw in members.items():
            new = name != "docs/catalog/files.csv"
            changes.append({"path": name, "status": "A" if new else "M",
                            "old_mode": "000000" if new else "100644", "new_mode": "100644",
                            "old_blob": "0" * 40 if new else "1" * 40, "new_blob": git_blob(raw)})
        changes.append({"path": "retired/old.md", "status": "D", "old_mode": "100644",
                        "new_mode": "000000", "old_blob": "2" * 40, "new_blob": "0" * 40})
        manifest = {
            "schema": "e8-native-source-packet-v1", "base_commit": "a" * 40,
            "source_commit": "b" * 40, "source_tree": "c" * 40, "source_plan_path": plan_path,
            "bundle": {"file": "native_source.bundle", "prerequisites": ["a" * 40], "sha256": "a" * 64},
            "delta": {"file": "source_delta.zip", "changes": changes},
            "tracked_inputs": {plan_path: {"bytes": len(plan), "sha256": snapshots.digest(plan),
                                          "git_blob": git_blob(plan), "git_mode": "100644"}},
        }
        entry = {"context_kind": "native-source-delta-v1", "archive": "evidence/source_delta.zip",
                 "manifest": "evidence/manifest.json", "base_commit": "a" * 40,
                 "source_commit": "b" * 40, "source_tree": "c" * 40, "source_plan_path": plan_path,
                 "inventory_member": "docs/catalog/files.csv", "inventory_sha256": snapshots.digest(inventory),
                 "catalog_tool_sha256": "c" * 64,
                 "generated_outputs": ["docs/index.md", "docs/catalog/files.csv"]}
        config = {"schema": 1, "contexts": [entry]}
        self.repack(root, config, manifest, members)
        return config, manifest, members

    def test_exact_delta_inventory_is_historical_only(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root)
            report = references.check(root)
            self.assertEqual(report["errors"], [])
            rows = [r for r in report["references"] if r["status"] == "historical-snapshot-path"]
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["resolved"], "reports/prior.md")
            self.assertEqual(rows[0]["source_commit"], "b" * 40)
            self.assertFalse((root / "reports/prior.md").exists())

    def test_unknown_context_kind_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); config, manifest, _ = self.fixture(root)
            config["contexts"][0]["context_kind"] = "unreviewed-fallback"
            self.save(root, config, manifest)
            with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_original_archive_and_manifest_digests(self):
        for name in ("source_delta.zip", "manifest.json"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); self.fixture(root)
                path = root / "evidence" / name
                path.write_bytes(path.read_bytes() + b" ")
                with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_manifest_source_identity_cannot_change(self):
        for key in ("source_commit", "source_tree", "base_commit", "source_plan_path"):
            with self.subTest(key=key), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); config, manifest, _ = self.fixture(root)
                manifest[key] = "other/plan.json" if key == "source_plan_path" else "e" * 40
                self.save(root, config, manifest)
                with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_unique_exact_amd_membership(self):
        for change in ("extra-member", "missing-member", "deleted-member", "duplicate-path", "unknown-status"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); config, manifest, members = self.fixture(root)
                if change == "extra-member": members["extra.md"] = b"extra\n"
                elif change == "missing-member": members.pop("docs/index.md")
                elif change == "deleted-member": members["retired/old.md"] = b"old\n"
                elif change == "duplicate-path": manifest["delta"]["changes"].append(copy.deepcopy(manifest["delta"]["changes"][0]))
                else: manifest["delta"]["changes"][0]["status"] = "R"
                self.repack(root, config, manifest, members)
                with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_mode_and_git_blob_bindings(self):
        for key, value in (("new_blob", "e" * 40), ("new_mode", "120000"),
                           ("old_blob", "e" * 40), ("old_mode", "100644")):
            with self.subTest(key=key), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); config, manifest, _ = self.fixture(root)
                manifest["delta"]["changes"][0][key] = value
                self.save(root, config, manifest)
                with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_complete_inventory_digest_and_presence(self):
        for change in ("missing", "mutated", "wrong-pin"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); config, manifest, members = self.fixture(root)
                if change == "missing": members.pop("docs/catalog/files.csv")
                elif change == "mutated":
                    members["docs/catalog/files.csv"] += b"reports/invented.md," + b"f" * 64 + b",file\n"
                    for row in manifest["delta"]["changes"]:
                        if row["path"] == "docs/catalog/files.csv": row["new_blob"] = git_blob(members[row["path"]])
                else: config["contexts"][0]["inventory_sha256"] = "e" * 64
                self.repack(root, config, manifest, members)
                with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_inventory_member_digest_agreement(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); config, manifest, members = self.fixture(root)
            inventory = members["docs/catalog/files.csv"].replace(snapshots.digest(members["research/source_plan.json"]).encode(), b"e" * 64)
            members["docs/catalog/files.csv"] = inventory
            config["contexts"][0]["inventory_sha256"] = snapshots.digest(inventory)
            for row in manifest["delta"]["changes"]:
                if row["path"] == "docs/catalog/files.csv": row["new_blob"] = git_blob(inventory)
            self.repack(root, config, manifest, members)
            with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_tracked_inputs_and_producer_are_bound(self):
        for change in ("tracked-sha", "tracked-plan-missing", "producer", "generated-list"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); config, manifest, members = self.fixture(root)
                if change == "tracked-sha": manifest["tracked_inputs"][manifest["source_plan_path"]]["sha256"] = "e" * 64
                elif change == "tracked-plan-missing": manifest["tracked_inputs"] = {}
                elif change == "producer": config["contexts"][0]["catalog_tool_sha256"] = "e" * 64
                else: config["contexts"][0]["generated_outputs"].append("new/generated.md")
                self.save(root, config, manifest)
                with self.assertRaises(ValueError): snapshots.load_contexts(root)

    def test_unknown_and_current_paths_still_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, "[unknown](../new.md)\n")
            (root / "new.md").write_text("# Current only\n")
            (root / "README.md").write_text("[missing](reports/prior.md)\n")
            errors = references.check(root)["errors"]
            self.assertEqual({row["status"] for row in errors}, {"missing-path", "missing-archive-path"})

    def test_archive_local_anchor_still_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); self.fixture(root, "[local](index.md#missing)\n")
            self.assertEqual(references.check(root)["errors"][0]["status"], "missing-anchor")

    def test_unregistered_native_delta_remains_archive_local(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); self.fixture(root)
            (root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json").unlink()
            self.assertEqual(references.check(root)["errors"][0]["status"], "missing-archive-path")

    def test_escaping_and_duplicate_context_paths_rejected(self):
        for change in ("escape", "duplicate"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); config, manifest, _ = self.fixture(root)
                if change == "escape": config["contexts"][0]["manifest"] = "../outside.json"
                else: config["contexts"].append(copy.deepcopy(config["contexts"][0]))
                self.save(root, config, manifest)
                with self.assertRaises(ValueError): snapshots.load_contexts(root)


if __name__ == "__main__":
    unittest.main()
