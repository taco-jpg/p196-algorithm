"""Focused migrated-documentation provenance regressions.

The fixtures use tiny isolated Git object stores. They never operate on the
research repository, its refs, or its migration map.
"""
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest import mock

import audit_checkpoints as AUDIT

PROVENANCE = AUDIT.DocumentationTranslationProvenance
SIDECAR = "docs/audit/documentation_translation_provenance.json"
MIGRATION = "docs/history/physical_migration.json"
ARCHIVE = "docs/audit/history/documentation_originals_fixture.tar.gz"
OLD_DOC = "reports/OriginalReading.md"
NEW_DOC = "reports/dynamics/original-reading.md"
OLD_MANIFEST = "reproduction/original/checkpoint.json"
NEW_MANIFEST = "reproduction/dynamics/checkpoint.json"


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob_sha1": hashlib.sha1(
            b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


class MigratedDocumentationProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(
            prefix="documentation-schema2-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.env = os.environ.copy()
        for key in tuple(self.env):
            if key.startswith("GIT_"):
                self.env.pop(key)
        self.env.update({
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_AUTHOR_NAME": "Documentation fixture",
            "GIT_AUTHOR_EMAIL": "fixture@example.invalid",
            "GIT_COMMITTER_NAME": "Documentation fixture",
            "GIT_COMMITTER_EMAIL": "fixture@example.invalid",
            "GIT_AUTHOR_DATE": "2000-01-01T00:00:00+0000",
            "GIT_COMMITTER_DATE": "2000-01-01T00:00:00+0000",
            "GIT_NO_REPLACE_OBJECTS": "1",
        })
        self.git("init", "-q")
        self.original_doc = b"Original source reading copy.\n"
        self.current_doc = b"Current English reading copy with relocated references.\n"
        self.original_manifest = (
            json.dumps({"document": OLD_DOC, "sha256": identity(self.original_doc)["sha256"]},
                       sort_keys=True) + "\n").encode()
        self.current_manifest = (
            json.dumps({"document": NEW_DOC, "sha256": identity(self.original_doc)["sha256"]},
                       sort_keys=True) + "\n").encode()
        self.source_commit = self.commit({
            OLD_DOC: self.original_doc,
            OLD_MANIFEST: self.original_manifest,
        }, b"Exact original source context\n")
        # Baseline/current bytes deliberately differ from the archived source.
        # Original manifests must be read from source_commit, never read_before.
        self.base_commit = self.commit({
            OLD_DOC: self.current_doc,
            OLD_MANIFEST: self.current_manifest,
        }, b"Distinct preservation baseline\n")
        self.archive_originals = {OLD_DOC: self.original_doc}
        self.configure_baseline()

    def git(self, *args, data=None):
        result = subprocess.run(
            ["git", *args], cwd=self.root, env=self.env, input=data,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False, timeout=20)
        self.assertEqual(result.returncode, 0, result.stderr.decode("utf-8", "replace"))
        return result.stdout.strip().decode("ascii")

    def commit(self, files, message):
        tree = {}
        for name, raw in files.items():
            cursor = tree
            pieces = name.split("/")
            for piece in pieces[:-1]:
                cursor = cursor.setdefault(piece, {})
            cursor[pieces[-1]] = self.git("hash-object", "-w", "--stdin", data=raw)

        def encode_tree(node):
            rows = []
            for name, child in node.items():
                if isinstance(child, dict):
                    rows.append(("040000", "tree", encode_tree(child), name))
                else:
                    rows.append(("100644", "blob", child, name))
            payload = b"".join(
                ("%s %s %s\t%s\0" % row).encode("utf-8")
                for row in sorted(rows, key=lambda row: row[3]))
            return self.git("mktree", "-z", data=payload)
        return self.git("commit-tree", encode_tree(tree), data=message)

    def write(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        path.chmod(0o644)
        return path

    def origin(self, name, raw):
        return {
            "source_commit": self.source_commit,
            "source_path": name,
            "source_blob": identity(raw)["git_blob_sha1"],
            "source_mode": "100644",
        }

    def current_pin(self, name, raw, origin=None):
        return {"path": name, **identity(raw), "post_baseline_origin": origin}

    def configure_baseline(self):
        moves = []
        for old, new, raw in (
            (OLD_DOC, NEW_DOC, self.current_doc),
            (OLD_MANIFEST, NEW_MANIFEST, self.current_manifest),
        ):
            moves.append({
                "old_path": old, "new_path": new,
                "old_blob": identity(raw)["git_blob_sha1"],
                "new_blob": identity(raw)["git_blob_sha1"],
                "old_mode": "100644", "new_mode": "100644",
                "reason": "One-hop subject organization",
            })
        self.mapping = {
            "schema_version": 1, "base_commit": self.base_commit,
            "moves": moves, "edits": [], "new_files": [],
        }
        self.document_origin = None
        self.manifest_origin = None
        self.configure_sidecar()

    def configure_added(self):
        self.base_commit = self.commit(
            {"BASELINE.txt": b"Preservation baseline without these documents.\n"},
            b"Post-baseline fixture\n")
        self.document_origin = self.origin(OLD_DOC, self.original_doc)
        self.manifest_origin = self.origin(OLD_MANIFEST, self.original_manifest)
        new_files = []
        for name, raw, origin in (
            (NEW_DOC, self.current_doc, self.document_origin),
            (NEW_MANIFEST, self.current_manifest, self.manifest_origin),
        ):
            new_files.append({
                "path": name, "blob": identity(raw)["git_blob_sha1"],
                "mode": "100644", "reason": "Preserved incoming reading copy",
                "sha256": identity(raw)["sha256"], "bytes": len(raw),
                "post_baseline_origin": copy.deepcopy(origin),
            })
        self.mapping = {
            "schema_version": 1, "base_commit": self.base_commit,
            "moves": [], "edits": [], "new_files": new_files,
        }
        self.configure_sidecar()

    def configure_sidecar(self):
        self.value = {
            "schema_version": 2,
            "source_commit": self.source_commit,
            "migration": {"path": MIGRATION, "base_commit": self.base_commit},
            "archive": {},
            "documents": {
                OLD_DOC: {
                    "archive_member": OLD_DOC,
                    "original": identity(self.original_doc),
                    "current": self.current_pin(
                        NEW_DOC, self.current_doc, copy.deepcopy(self.document_origin)),
                    "manifests": {
                        OLD_MANIFEST: {
                            "original": identity(self.original_manifest),
                            "current": self.current_pin(
                                NEW_MANIFEST, self.current_manifest,
                                copy.deepcopy(self.manifest_origin)),
                        },
                    },
                },
            },
        }
        self.write(NEW_DOC, self.current_doc)
        self.write(NEW_MANIFEST, self.current_manifest)
        self.write_archive()
        self.save()

    def configure_companion(self, *, post_baseline=False):
        self.preserved_document = "reports/dynamics/preserved-original.md"
        english_commit = self.commit(
            {OLD_DOC: self.current_doc, OLD_MANIFEST: self.original_manifest},
            b"Incoming English source for an additional reading copy\n")
        english_origin = {
            "source_commit": english_commit, "source_path": OLD_DOC,
            "source_blob": identity(self.current_doc)["git_blob_sha1"],
            "source_mode": "100644",
        }
        base_files = {OLD_MANIFEST: self.current_manifest}
        if not post_baseline:
            base_files[OLD_DOC] = self.original_doc
        self.base_commit = self.commit(base_files, b"Companion preservation baseline\n")
        moves = [{
            "old_path": OLD_MANIFEST, "new_path": NEW_MANIFEST,
            "old_blob": identity(self.current_manifest)["git_blob_sha1"],
            "new_blob": identity(self.current_manifest)["git_blob_sha1"],
            "old_mode": "100644", "new_mode": "100644",
            "reason": "One-hop manifest organization",
        }]
        additions = [{
            "path": NEW_DOC, "blob": identity(self.current_doc)["git_blob_sha1"],
            "mode": "100644", "reason": "Additional English reading copy",
            "bytes": len(self.current_doc), "sha256": identity(self.current_doc)["sha256"],
            "post_baseline_origin": copy.deepcopy(english_origin),
        }]
        preserved_origin = None
        if post_baseline:
            preserved_origin = self.origin(OLD_DOC, self.original_doc)
            additions.append({
                "path": self.preserved_document,
                "blob": identity(self.original_doc)["git_blob_sha1"], "mode": "100644",
                "reason": "Exact original checkpoint",
                "bytes": len(self.original_doc), "sha256": identity(self.original_doc)["sha256"],
                "post_baseline_origin": copy.deepcopy(preserved_origin),
            })
        else:
            moves.append({
                "old_path": OLD_DOC, "new_path": self.preserved_document,
                "old_blob": identity(self.original_doc)["git_blob_sha1"],
                "new_blob": identity(self.original_doc)["git_blob_sha1"],
                "old_mode": "100644", "new_mode": "100644",
                "reason": "Exact original checkpoint",
            })
        self.mapping = {
            "schema_version": 1, "base_commit": self.base_commit,
            "moves": moves, "edits": [], "new_files": additions,
        }
        self.value["migration"]["base_commit"] = self.base_commit
        document = self.value["documents"][OLD_DOC]
        document["current"] = self.current_pin(
            NEW_DOC, self.current_doc, copy.deepcopy(english_origin))
        document["preserved_original"] = self.current_pin(
            self.preserved_document, self.original_doc, copy.deepcopy(preserved_origin))
        document["manifests"][OLD_MANIFEST]["current"] = self.current_pin(
            NEW_MANIFEST, self.current_manifest)
        self.write(self.preserved_document, self.original_doc)
        self.write(NEW_DOC, self.current_doc)
        self.write(NEW_MANIFEST, self.current_manifest)
        self.save()

    def write_archive(self):
        stream = io.BytesIO()
        with tarfile.open(fileobj=stream, mode="w:gz") as archive:
            for name, raw in self.archive_originals.items():
                member = tarfile.TarInfo(name)
                member.size = len(raw)
                member.mode = 0o644
                member.mtime = 0
                archive.addfile(member, io.BytesIO(raw))
        packed = stream.getvalue()
        self.write(ARCHIVE, packed)
        self.value["archive"] = {
            "path": ARCHIVE, "bytes": len(packed),
            "sha256": hashlib.sha256(packed).hexdigest(),
        }

    def save(self):
        self.write(MIGRATION, (json.dumps(self.mapping, indent=2) + "\n").encode())
        self.write(SIDECAR, (json.dumps(self.value, indent=2) + "\n").encode())

    def load(self):
        return PROVENANCE(self.root)

    def accepted(self):
        provenance = self.load()
        self.assertEqual(provenance.report["status"], "verified-archive-provenance",
                         provenance.report)
        return provenance

    def rejected(self):
        provenance = self.load()
        self.assertNotEqual(provenance.report["status"], "verified-archive-provenance")
        self.assertEqual(provenance.documents, {})
        self.assertEqual(provenance.originals, {})
        return provenance

    def row(self, **changes):
        result = {
            "manifest": NEW_MANIFEST,
            "declared_path": "original-reading.md",
            "resolved_path": NEW_DOC,
            "role": "file",
            "status": "digest-mismatch",
            "expected_sha256": identity(self.original_doc)["sha256"],
            "expected_bytes": len(self.original_doc),
            "actual_sha256": identity(self.current_doc)["sha256"],
            "bytes": len(self.current_doc),
        }
        result.update(changes)
        return result

    def test_public_reader_returns_archive_not_baseline_or_current_english(self):
        for added in (False, True):
            with self.subTest(post_baseline=added):
                if added:
                    self.configure_added()
                provenance = self.accepted()
                row = self.row(
                    expected_git_blob_sha1=identity(self.original_doc)["git_blob_sha1"])
                returned = provenance.historical_bytes(
                    row, self.root / NEW_DOC, self.current_doc)
                self.assertEqual(returned, self.original_doc)
                self.assertNotEqual(returned, self.current_doc)
                self.assertEqual(row["status"], "verified-historical-documentation")
                self.assertEqual(row["snapshot_sha256"], identity(self.original_doc)["sha256"])
                self.assertEqual(row["snapshot_bytes"], len(self.original_doc))
                self.assertEqual(row["snapshot_git_blob_sha1"],
                                 identity(self.original_doc)["git_blob_sha1"])
                self.assertEqual(row["actual_sha256"], identity(self.current_doc)["sha256"])
                self.assertEqual(row["bytes"], len(self.current_doc))
                self.assertEqual(row["archive_member"], OLD_DOC)
                self.assertEqual(row["recorded_source_commit"], self.source_commit)
                self.assertEqual(row["migration_base_commit"], self.base_commit)
                self.assertEqual(row["original_manifest_path"], OLD_MANIFEST)
                self.assertEqual(row["current_manifest_path"], NEW_MANIFEST)
                self.assertEqual(row["original_manifest_sha256"],
                                 identity(self.original_manifest)["sha256"])
                self.assertEqual(row["current_manifest_sha256"],
                                 identity(self.current_manifest)["sha256"])
                self.assertNotIn("snapshot_commit", row)
                self.assertFalse(row["compiler_acceptance_claimed"])
                self.assertFalse(row["canonical_acceptance_claimed"])
                self.assertFalse(provenance.report["compiler_acceptance_claimed"])
                self.assertFalse(provenance.report["canonical_acceptance_claimed"])

    def test_public_reader_requires_original_declared_identity(self):
        provenance = self.accepted()
        for change in (
            {"expected_sha256": None},
            {"expected_sha256": "0" * 64},
            {"expected_bytes": len(self.original_doc) + 1},
            {"expected_bytes": True},
            {"expected_git_blob_sha1": "0" * 40},
        ):
            with self.subTest(change=change):
                row = self.row(**change)
                self.assertIsNone(provenance.historical_bytes(
                    row, self.root / NEW_DOC, self.current_doc))
                self.assertEqual(row["status"], "digest-mismatch")
                self.assertNotIn("snapshot_sha256", row)

    def test_public_reader_cannot_use_stale_original_manifest_locator(self):
        provenance = self.accepted()
        self.write(OLD_MANIFEST, self.current_manifest)
        row = self.row(manifest=OLD_MANIFEST)
        self.assertIsNone(provenance.historical_bytes(
            row, self.root / NEW_DOC, self.current_doc))
        self.assertEqual(row["status"], "digest-mismatch")

    def test_public_reader_preserves_document_roles_and_proof_rejections(self):
        provenance = self.accepted()
        eligible = (
            "file", "source", "transported-file", "retained-checkpoint-file",
            "additive-compatibility-map", "historical-checkpoint-document",
        )
        ineligible = (
            "canonical-intake-source", "canonical-positive-source", "intake-source",
            "named-source:proof", "generated-source", "retained-draft-source",
            "frozen-input", "recorded-registry", "retained-local-receipt",
            "historical-local-receipt", "original-negative-generator", "unknown",
        )
        for role in eligible:
            with self.subTest(role=role):
                self.assertEqual(provenance.historical_bytes(
                    self.row(role=role), self.root / NEW_DOC, self.current_doc),
                    self.original_doc)
        for role in ineligible:
            with self.subTest(role=role):
                row = self.row(role=role)
                self.assertIsNone(provenance.historical_bytes(
                    row, self.root / NEW_DOC, self.current_doc))
                self.assertEqual(row["status"], "digest-mismatch")

    def test_public_reader_rechecks_map_and_current_manifest(self):
        provenance = self.accepted()
        manifest = self.root / NEW_MANIFEST
        manifest.write_bytes(self.current_manifest + b"\n")
        row = self.row()
        self.assertIsNone(provenance.historical_bytes(
            row, self.root / NEW_DOC, self.current_doc))
        self.assertEqual(row["status"], "digest-mismatch")
        manifest.write_bytes(self.current_manifest)
        provenance = self.accepted()
        self.mapping["later_change"] = True
        self.save()
        row = self.row()
        self.assertIsNone(provenance.historical_bytes(
            row, self.root / NEW_DOC, self.current_doc))
        self.assertEqual(row["status"], "digest-mismatch")

    def test_baseline_moves_keep_original_context_separate(self):
        provenance = self.accepted()
        self.assertNotEqual(self.source_commit, self.base_commit)
        self.assertEqual(provenance.report["recorded_source_commit"], self.source_commit)
        self.assertEqual(provenance.report["migration_base_commit"], self.base_commit)
        self.assertEqual(provenance.originals[OLD_DOC], self.original_doc)
        self.assertNotEqual(provenance.originals[OLD_DOC], self.current_doc)
        self.assertEqual(provenance.documents[NEW_DOC]["archive_member"], OLD_DOC)
        self.assertNotIn(OLD_DOC, provenance.documents)
        self.assertEqual(provenance._original_manifest_bytes(
            OLD_MANIFEST, identity(self.original_manifest), self.source_commit),
            self.original_manifest)
        self.assertEqual(provenance._migration.read_before(OLD_MANIFEST),
                         self.current_manifest)
        self.assertNotEqual(self.original_manifest, self.current_manifest)

    def test_post_baseline_current_manifest_can_have_separate_reference_edits(self):
        self.configure_added()
        provenance = self.accepted()
        self.assertNotEqual(
            self.manifest_origin["source_blob"],
            identity(self.current_manifest)["git_blob_sha1"])
        self.assertEqual(provenance._validate_current(
            OLD_MANIFEST,
            self.value["documents"][OLD_DOC]["manifests"][OLD_MANIFEST]["current"]),
            self.current_manifest)
        self.assertEqual(provenance._original_manifest_bytes(
            OLD_MANIFEST, identity(self.original_manifest), self.source_commit),
            self.original_manifest)

    def test_later_english_origin_does_not_relabel_recorded_original_context(self):
        self.configure_added()
        english_commit = self.commit(
            {OLD_DOC: self.current_doc, OLD_MANIFEST: self.original_manifest},
            b"Later English reading-copy context\n")
        document_origin = {
            "source_commit": english_commit,
            "source_path": OLD_DOC,
            "source_blob": identity(self.current_doc)["git_blob_sha1"],
            "source_mode": "100644",
        }
        manifest_origin = {
            "source_commit": english_commit,
            "source_path": OLD_MANIFEST,
            "source_blob": identity(self.original_manifest)["git_blob_sha1"],
            "source_mode": "100644",
        }
        self.mapping["new_files"][0]["post_baseline_origin"] = copy.deepcopy(document_origin)
        self.mapping["new_files"][1]["post_baseline_origin"] = copy.deepcopy(manifest_origin)
        document = self.value["documents"][OLD_DOC]
        document["current"]["post_baseline_origin"] = document_origin
        document["manifests"][OLD_MANIFEST]["current"]["post_baseline_origin"] = manifest_origin
        self.save()
        provenance = self.accepted()
        row = self.row()
        returned = provenance.historical_bytes(row, self.root / NEW_DOC, self.current_doc)
        self.assertEqual(returned, self.original_doc)
        self.assertEqual(row["recorded_source_commit"], self.source_commit)
        self.assertNotEqual(row["recorded_source_commit"], english_commit)
        self.assertNotEqual(row["migration_base_commit"], english_commit)
        self.assertNotIn("snapshot_commit", row)
        self.assertEqual(row["snapshot_git_blob_sha1"],
                         identity(self.original_doc)["git_blob_sha1"])
        self.assertNotEqual(row["snapshot_git_blob_sha1"],
                            document_origin["source_blob"])
        self.assertFalse(row["compiler_acceptance_claimed"])
        self.assertFalse(row["canonical_acceptance_claimed"])

    def test_original_manifest_can_retain_schema1_identity_without_optional_size(self):
        pin = self.value["documents"][OLD_DOC]["manifests"][OLD_MANIFEST]["original"]
        del pin["bytes"]
        self.save()
        self.accepted()

    def test_recorded_source_commit_cannot_replace_preservation_base(self):
        self.value["migration"]["base_commit"] = self.source_commit
        self.save()
        self.rejected()

    def test_preservation_base_cannot_replace_original_manifest_context(self):
        self.value["source_commit"] = self.base_commit
        self.save()
        self.rejected()

    def test_original_manifest_identity_cannot_be_relabelled_current(self):
        self.value["documents"][OLD_DOC]["manifests"][OLD_MANIFEST]["original"] = (
            identity(self.current_manifest))
        self.save()
        self.rejected()

    def test_original_manifest_digest_and_size_are_independent(self):
        original = copy.deepcopy(self.value)
        for key, wrong in (
            ("sha256", "0" * 64), ("git_blob_sha1", "0" * 40),
            ("bytes", len(self.original_manifest) + 1),
        ):
            with self.subTest(field=key):
                self.value = copy.deepcopy(original)
                self.value["documents"][OLD_DOC]["manifests"][OLD_MANIFEST]["original"][key] = wrong
                self.save()
                self.rejected()

    def test_current_document_full_identity_is_required(self):
        original = copy.deepcopy(self.value)
        for key, wrong in (
            ("sha256", "0" * 64), ("git_blob_sha1", "0" * 40),
            ("bytes", len(self.current_doc) + 1),
        ):
            with self.subTest(field=key):
                self.value = copy.deepcopy(original)
                self.value["documents"][OLD_DOC]["current"][key] = wrong
                self.save()
                self.rejected()

    def test_current_manifest_full_identity_is_required(self):
        original = copy.deepcopy(self.value)
        for key, wrong in (
            ("sha256", "0" * 64), ("git_blob_sha1", "0" * 40),
            ("bytes", len(self.current_manifest) + 1),
        ):
            with self.subTest(field=key):
                self.value = copy.deepcopy(original)
                self.value["documents"][OLD_DOC]["manifests"][OLD_MANIFEST]["current"][key] = wrong
                self.save()
                self.rejected()

    def test_stale_original_current_locator_is_rejected_even_if_file_exists(self):
        self.write(OLD_DOC, self.current_doc)
        self.value["documents"][OLD_DOC]["current"]["path"] = OLD_DOC
        self.save()
        self.rejected()

    def test_current_locator_cannot_follow_a_second_migration_hop(self):
        final = "reports/dynamics/second-hop.md"
        self.mapping["moves"].append({
            "old_path": NEW_DOC, "new_path": final,
            "old_blob": identity(self.current_doc)["git_blob_sha1"],
            "new_blob": identity(self.current_doc)["git_blob_sha1"],
            "old_mode": "100644", "new_mode": "100644",
            "reason": "Deliberately invalid transitive locator",
        })
        self.write(final, self.current_doc)
        self.value["documents"][OLD_DOC]["current"]["path"] = final
        self.save()
        self.rejected()

    def test_multiple_archived_documents_cannot_claim_one_current_path(self):
        other = "reports/OtherOriginal.md"
        self.archive_originals[other] = self.original_doc
        self.value["documents"][other] = copy.deepcopy(self.value["documents"][OLD_DOC])
        self.value["documents"][other]["archive_member"] = other
        self.write_archive()
        self.save()
        self.rejected()

    def test_multiple_original_manifests_cannot_claim_one_current_path(self):
        manifests = self.value["documents"][OLD_DOC]["manifests"]
        manifests["reproduction/original/other.json"] = copy.deepcopy(manifests[OLD_MANIFEST])
        self.save()
        provenance = self.rejected()
        self.assertIn("Ambiguous", json.dumps(provenance.report))

    def test_missing_or_malformed_current_origin_field_is_rejected(self):
        original = copy.deepcopy(self.value)
        for malformed in ("absent", [], "unbound"):
            with self.subTest(origin=malformed):
                self.value = copy.deepcopy(original)
                current = self.value["documents"][OLD_DOC]["current"]
                if malformed == "absent":
                    del current["post_baseline_origin"]
                else:
                    current["post_baseline_origin"] = malformed
                self.save()
                self.rejected()

    def test_post_baseline_origin_must_equal_whole_authoritative_record(self):
        self.configure_added()
        self.value["documents"][OLD_DOC]["current"]["post_baseline_origin"]["extra"] = "not in map"
        self.save()
        self.rejected()

    def test_added_current_file_cannot_drop_explicit_origin(self):
        self.configure_added()
        self.value["documents"][OLD_DOC]["current"]["post_baseline_origin"] = None
        self.save()
        self.rejected()

    def test_post_baseline_source_tuple_is_checked_in_its_exact_commit(self):
        original_value = None
        original_mapping = None
        self.configure_added()
        original_value, original_mapping = copy.deepcopy(self.value), copy.deepcopy(self.mapping)
        for key, wrong in (
            ("source_commit", self.base_commit),
            ("source_path", "reports/missing.md"),
            ("source_blob", "0" * 40),
            ("source_mode", "100755"),
        ):
            with self.subTest(field=key):
                self.value, self.mapping = copy.deepcopy(original_value), copy.deepcopy(original_mapping)
                self.value["documents"][OLD_DOC]["current"]["post_baseline_origin"][key] = wrong
                self.mapping["new_files"][0]["post_baseline_origin"][key] = wrong
                if key == "source_mode":
                    self.mapping["new_files"][0]["mode"] = wrong
                    (self.root / NEW_DOC).chmod(0o755)
                self.save()
                self.rejected()

    def test_duplicate_post_baseline_source_owner_is_rejected(self):
        self.configure_added()
        row = copy.deepcopy(self.mapping["new_files"][0])
        row["path"] = "reports/dynamics/duplicate-owner.md"
        self.mapping["new_files"].append(row)
        self.save()
        self.rejected()

    def test_baseline_path_cannot_be_relabelled_as_post_baseline(self):
        origin = self.origin(OLD_DOC, self.original_doc)
        self.value["documents"][OLD_DOC]["current"]["post_baseline_origin"] = origin
        self.mapping["new_files"].append({
            "path": NEW_DOC, "blob": identity(self.current_doc)["git_blob_sha1"],
            "mode": "100644", "reason": "Invalid overlap", "post_baseline_origin": origin,
        })
        self.save()
        self.rejected()

    def test_current_path_cannot_escape_repository(self):
        self.value["documents"][OLD_DOC]["current"]["path"] = "../escape.md"
        self.save()
        self.rejected()

    def test_current_document_symlink_is_rejected(self):
        target = self.root / NEW_DOC
        target.unlink()
        self.write("separate-copy.md", self.current_doc)
        target.symlink_to(self.root / "separate-copy.md")
        self.rejected()

    def test_current_manifest_symlink_is_rejected(self):
        target = self.root / NEW_MANIFEST
        target.unlink()
        self.write("separate-manifest.json", self.current_manifest)
        target.symlink_to(self.root / "separate-manifest.json")
        self.rejected()

    def test_physical_map_symlink_is_rejected(self):
        raw = (self.root / MIGRATION).read_bytes()
        (self.root / MIGRATION).unlink()
        separate = self.write("separate-map.json", raw)
        (self.root / MIGRATION).symlink_to(separate)
        self.rejected()

    def test_map_change_after_validation_fails_closed(self):
        # Stat-size admission is tested with a tiny mocked stream. The
        # complete public-provenance fixture below separately checks wiring.
        self.assertEqual(PROVENANCE.MAX_MIGRATION_BYTES, 160 * 1024 ** 2)
        payload = b'{"bounded_map_read_fixture": true}\n'
        for reported_size in (128 * 1024 ** 2 + 1, 143283167,
                              160 * 1024 ** 2):
            with self.subTest(map_reader_reported_size=reported_size):
                reader = PROVENANCE.__new__(PROVENANCE)
                path = mock.Mock()
                path.is_file.return_value = True
                path.stat.return_value.st_size = reported_size
                handle = mock.MagicMock()
                handle.__enter__.return_value = handle
                handle.read.return_value = payload
                path.open.return_value = handle
                with mock.patch.object(reader, "_path", return_value=path) as resolve:
                    self.assertEqual(
                        reader._read(MIGRATION, PROVENANCE.MAX_MIGRATION_BYTES),
                        payload)
                resolve.assert_called_once_with(MIGRATION)
                path.open.assert_called_once_with("rb")
                handle.read.assert_called_once_with(160 * 1024 ** 2 + 1)

        with self.subTest(map_reader_rejects_above_new_boundary=True):
            reader = PROVENANCE.__new__(PROVENANCE)
            path = mock.Mock()
            path.is_file.return_value = True
            path.stat.return_value.st_size = 160 * 1024 ** 2 + 1
            with mock.patch.object(reader, "_path", return_value=path):
                with self.assertRaisesRegex(
                        ValueError, "Missing or oversized documentation provenance file"):
                    reader._read(MIGRATION, PROVENANCE.MAX_MIGRATION_BYTES)
            path.open.assert_not_called()

        observed = []
        original_read = PROVENANCE._read

        def observe(reader, name, limit=16 * 1024 ** 2):
            if name == MIGRATION:
                observed.append(limit)
            return original_read(reader, name, limit)

        with mock.patch.object(PROVENANCE, "_read", autospec=True,
                               side_effect=observe):
            self.accepted()
        self.assertEqual(observed, [160 * 1024 ** 2])

        provenance = self.accepted()
        self.mapping["reason"] = "Later map edit"
        self.save()
        with self.assertRaises((ValueError, OSError)):
            provenance._validate_current(
                OLD_DOC, self.value["documents"][OLD_DOC]["current"])

    def test_document_change_after_validation_fails_closed(self):
        provenance = self.accepted()
        self.write(NEW_DOC, self.current_doc + b"Changed after validation.\n")
        with self.assertRaises((ValueError, OSError)):
            provenance._validate_current(
                OLD_DOC, self.value["documents"][OLD_DOC]["current"])

    def test_current_manifest_change_after_validation_fails_closed(self):
        provenance = self.accepted()
        self.write(NEW_MANIFEST, self.current_manifest + b"\n")
        with self.assertRaises((ValueError, OSError)):
            provenance._validate_current(
                OLD_MANIFEST,
                self.value["documents"][OLD_DOC]["manifests"][OLD_MANIFEST]["current"])

    def test_current_mode_must_match_map_and_original_ownership(self):
        (self.root / NEW_DOC).chmod(0o755)
        self.rejected()

    def test_recorded_source_must_be_a_commit_not_a_blob(self):
        self.value["source_commit"] = identity(self.original_doc)["git_blob_sha1"]
        self.save()
        self.rejected()

    def test_added_companion_has_independent_retained_original_ownership(self):
        for added_original in (False, True):
            with self.subTest(post_baseline_original=added_original):
                self.configure_companion(post_baseline=added_original)
                provenance = self.accepted()
                row = self.row()
                result = provenance.historical_bytes(row, self.root / NEW_DOC, self.current_doc)
                self.assertEqual(result, self.original_doc)
                self.assertEqual((self.root / self.preserved_document).read_bytes(), self.original_doc)
                self.assertEqual(row["preserved_original_path"], self.preserved_document)
                self.assertEqual(row["preserved_original_sha256"],
                                 identity(self.original_doc)["sha256"])
                self.assertEqual(row["preserved_original_git_blob_sha1"],
                                 identity(self.original_doc)["git_blob_sha1"])
                self.assertEqual(row["current_document_kind"], "additional-english-reading-copy")
                self.assertEqual(row["status"], "verified-historical-documentation")
                self.assertEqual(row["recorded_source_commit"], self.source_commit)
                self.assertNotIn("snapshot_commit", row)
                self.assertFalse(row["compiler_acceptance_claimed"])
                self.assertFalse(row["canonical_acceptance_claimed"])

    def test_companion_cannot_relabel_retained_english_bytes_as_original(self):
        self.configure_companion()
        preserved = self.value["documents"][OLD_DOC]["preserved_original"]
        preserved.update(identity(self.current_doc))
        self.write(self.preserved_document, self.current_doc)
        self.save()
        self.rejected()

    def test_companion_requires_retained_original_to_still_exist(self):
        self.configure_companion(post_baseline=True)
        (self.root / self.preserved_document).unlink()
        self.rejected()

    def test_companion_cannot_share_its_preserved_original_path(self):
        self.configure_companion()
        self.value["documents"][OLD_DOC]["current"]["path"] = self.preserved_document
        self.save()
        self.rejected()

    def test_baseline_companion_cannot_omit_explicit_preserved_binding(self):
        self.configure_companion()
        del self.value["documents"][OLD_DOC]["preserved_original"]
        self.save()
        self.rejected()

    def test_companion_requires_a_genuine_new_current_owner(self):
        self.configure_companion()
        self.mapping["new_files"] = [
            row for row in self.mapping["new_files"] if row["path"] != NEW_DOC]
        self.save()
        self.rejected()

    def test_companion_requires_explicit_current_origin(self):
        self.configure_companion()
        self.value["documents"][OLD_DOC]["current"]["post_baseline_origin"] = None
        self.save()
        self.rejected()

    def test_companion_origin_uses_source_key_not_new_reading_copy_path(self):
        self.configure_companion()
        wrong = "reports/OriginalReading.en.md"
        self.value["documents"][OLD_DOC]["current"]["post_baseline_origin"]["source_path"] = wrong
        self.mapping["new_files"][0]["post_baseline_origin"]["source_path"] = wrong
        self.save()
        self.rejected()

    def test_preserved_original_requires_its_exact_one_hop_locator(self):
        self.configure_companion()
        unowned = "reports/dynamics/unowned-original.md"
        self.write(unowned, self.original_doc)
        self.value["documents"][OLD_DOC]["preserved_original"]["path"] = unowned
        self.save()
        self.rejected()

    def test_other_document_current_cannot_reuse_preserved_original(self):
        self.configure_companion()
        other = "reports/OtherOriginal.md"
        self.archive_originals[other] = self.original_doc
        value = copy.deepcopy(self.value["documents"][OLD_DOC])
        value["archive_member"] = other
        value.pop("preserved_original")
        value["current"]["path"] = self.preserved_document
        self.value["documents"][other] = value
        self.write_archive()
        self.save()
        provenance = self.rejected()
        self.assertIn("multiple document bindings", json.dumps(provenance.report))

    def test_other_preserved_original_cannot_reuse_current_or_preserved_path(self):
        self.configure_companion()
        original_value = copy.deepcopy(self.value)
        other = "reports/OtherOriginal.md"
        self.archive_originals[other] = self.original_doc
        for collision in (NEW_DOC, self.preserved_document):
            with self.subTest(collision=collision):
                self.value = copy.deepcopy(original_value)
                value = copy.deepcopy(self.value["documents"][OLD_DOC])
                value["archive_member"] = other
                value["current"]["path"] = "reports/dynamics/another-reading.md"
                value["preserved_original"]["path"] = collision
                self.value["documents"][other] = value
                self.write_archive()
                self.save()
                provenance = self.rejected()
                self.assertIn("multiple document bindings", json.dumps(provenance.report))

    def test_public_reader_rechecks_the_retained_original(self):
        self.configure_companion(post_baseline=True)
        provenance = self.accepted()
        self.write(self.preserved_document, self.original_doc + b"Changed after validation.\n")
        row = self.row()
        self.assertIsNone(provenance.historical_bytes(row, self.root / NEW_DOC, self.current_doc))
        self.assertEqual(row["status"], "digest-mismatch")
        self.assertNotIn("snapshot_sha256", row)

    def test_unknown_schema2_fields_fail_closed(self):
        self.value["unbound_migration_aliases"] = {}
        self.save()
        self.rejected()


if __name__ == "__main__":
    unittest.main()
