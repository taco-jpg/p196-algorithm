"""Exact archive-member navigation contexts remain fail-closed and source-scoped."""
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import warnings
import zipfile

import check_references as references


class ArchiveReferenceContextTests(unittest.TestCase):
    archive = "evidence.zip"
    member = "candidate/page.md"
    context = "docs/page.md"
    registry = "docs/ARCHIVE_REFERENCE_CONTEXTS.json"

    @staticmethod
    def digest(body):
        return hashlib.sha256(body).hexdigest()

    @staticmethod
    def put(root, path, body):
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(body)
        return target

    def zip_bytes(self, entries):
        buffer = io.BytesIO()
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", UserWarning)
            with zipfile.ZipFile(buffer, "w") as archive:
                for name, body in entries:
                    archive.writestr(zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0)), body)
        return buffer.getvalue()

    def build(self, body=None, extra=()):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        body = body or b"# Page\n[Target](target.md#claim)\n[Source](source.lean#L2-L3)\n[Self](#page)\n[Directory](subdir/)\n"
        self.put(root, self.context, body)
        self.put(root, "docs/target.md", b"# Claim\n\nA target.\n")
        self.put(root, "docs/source.lean", b"-- first\n-- second\n-- third\n")
        self.put(root, "docs/subdir/retained.dat", b"target-directory inventory\n")
        archive = self.zip_bytes([(self.member, body), *extra])
        self.put(root, self.archive, archive)
        row = {"id": "fixture-copy", "archive_path": self.archive,
               "archive_sha256": self.digest(archive), "member_path": self.member,
               "member_sha256": self.digest(body), "context_document": self.context,
               "context_sha256": self.digest(body), "reason": "Exact candidate-copy navigation fixture."}
        ledger = {"schema_version": 1, "contexts": [row]}
        self.write_ledger(root, ledger)
        return root, ledger, body

    def write_ledger(self, root, ledger):
        self.put(root, self.registry, (json.dumps(ledger) + "\n").encode())

    def archive_rows(self, report, member=None):
        source = self.archive + "!" + (member or self.member)
        return [row for row in report["references"] if row["source"] == source]

    def test_exact_context_resolves_real_targets_and_preserves_attribution(self):
        root, ledger, _ = self.build()
        original = {p: (root / p).read_bytes() for p in (self.archive, self.context, self.registry)}
        report = references.check(root)
        self.assertEqual(report["active_failure_count"], 0)
        rows = self.archive_rows(report)
        self.assertEqual(len(rows), 4)
        self.assertEqual({r["status"] for r in rows}, {"resolved"})
        self.assertTrue(all(r["kind"] == "archived-markdown-link" for r in rows))
        self.assertTrue(all(r["reference_context"] == ledger["contexts"][0] for r in rows))
        self.assertEqual({r["resolved"] for r in rows},
                         {"docs/page.md", "docs/target.md", "docs/source.lean", "docs/subdir"})
        self.assertEqual(original, {p: (root / p).read_bytes() for p in original})

    def test_absent_registry_retains_archive_relative_failure(self):
        root, _, _ = self.build()
        (root / self.registry).unlink()
        rows = self.archive_rows(references.check(root))
        self.assertEqual(sum(r["status"] == "missing-archive-path" for r in rows), 3)
        self.assertTrue(all("reference_context" not in r for r in rows))

    def test_unlisted_member_keeps_its_own_relative_root(self):
        extra = [("release/README.md", b"[Local](local.md#inside)\n[Missing](missing.md)\n"),
                 ("release/local.md", b"# Inside\n")]
        root, _, _ = self.build(extra=extra)
        report = references.check(root)
        self.assertEqual({r["status"] for r in self.archive_rows(report)}, {"resolved"})
        rows = self.archive_rows(report, "release/README.md")
        self.assertEqual([r["status"] for r in rows], ["archive-resolved", "missing-archive-path"])
        self.assertTrue(all("reference_context" not in r for r in rows))

    def test_nested_archive_is_not_promoted_or_recursively_reinterpreted(self):
        inner = self.zip_bytes([("README.md", b"[Unresolved inner input](absent.md)\n")])
        extra = [("release/README.md", b"[Nested artifact](inner.zip)\n"), ("release/inner.zip", inner)]
        root, _, _ = self.build(extra=extra)
        report = references.check(root)
        self.assertEqual(report["active_failure_count"], 0)
        self.assertEqual(self.archive_rows(report, "release/README.md")[0]["status"], "archive-resolved")
        self.assertFalse(any("inner.zip!" in r["source"] for r in report["references"]))

    def test_missing_context_archive_and_member_fail(self):
        for missing in ("context", "archive", "member"):
            with self.subTest(missing=missing):
                root, ledger, body = self.build()
                if missing == "context":
                    (root / self.context).unlink()
                elif missing == "archive":
                    (root / self.archive).unlink()
                else:
                    archive = self.zip_bytes([("other.md", body)])
                    self.put(root, self.archive, archive)
                    ledger["contexts"][0]["archive_sha256"] = self.digest(archive)
                    self.write_ledger(root, ledger)
                with self.assertRaises(ValueError):
                    references.check(root)

    def test_archive_context_and_member_hash_mismatches_fail(self):
        for field in ("archive_sha256", "member_sha256", "context_sha256"):
            with self.subTest(field=field):
                root, ledger, _ = self.build()
                ledger["contexts"][0][field] = "0" * 64
                self.write_ledger(root, ledger)
                with self.assertRaisesRegex(ValueError, "hash mismatch"):
                    references.check(root)

    def test_changed_archive_even_with_unchanged_member_fails(self):
        root, _, _ = self.build()
        with zipfile.ZipFile(root / self.archive, "a") as archive:
            archive.comment = b"changed archive envelope"
        with self.assertRaisesRegex(ValueError, "archive hash mismatch"):
            references.check(root)

    def test_changed_member_is_checked_independently_of_archive_digest(self):
        root, ledger, body = self.build()
        archive = self.zip_bytes([(self.member, body + b"changed member\n")])
        self.put(root, self.archive, archive)
        ledger["contexts"][0]["archive_sha256"] = self.digest(archive)
        self.write_ledger(root, ledger)
        with self.assertRaisesRegex(ValueError, "member hash mismatch"):
            references.check(root)

    def test_changed_current_document_fails(self):
        root, _, body = self.build()
        self.put(root, self.context, body + b"changed current page\n")
        with self.assertRaisesRegex(ValueError, "context document hash mismatch"):
            references.check(root)

    def test_individually_valid_hashes_still_require_byte_equality(self):
        root, ledger, body = self.build()
        changed = body + b"different current page\n"
        self.put(root, self.context, changed)
        ledger["contexts"][0]["context_sha256"] = self.digest(changed)
        self.write_ledger(root, ledger)
        with self.assertRaisesRegex(ValueError, "bytes differ"):
            references.check(root)

    def test_duplicate_bindings_ids_and_json_keys_fail(self):
        for duplicate in ("binding", "id", "json-key"):
            with self.subTest(duplicate=duplicate):
                root, ledger, _ = self.build()
                if duplicate == "json-key":
                    self.put(root, self.registry, b'{"schema_version":1,"schema_version":1,"contexts":[]}')
                else:
                    second = deepcopy(ledger["contexts"][0])
                    second["id" if duplicate == "binding" else "member_path"] += "-second"
                    ledger["contexts"].append(second)
                    self.write_ledger(root, ledger)
                with self.assertRaisesRegex(ValueError, "duplicate"):
                    references.check(root)

    def test_duplicate_or_case_ambiguous_members_fail(self):
        for second_name in (self.member, self.member.upper()):
            with self.subTest(second_name=second_name):
                root, _, _ = self.build(extra=[(second_name, b"duplicate member\n")])
                with self.assertRaisesRegex(ValueError, "ambiguous"):
                    references.check(root)

    def test_strict_schema_and_sha_format_fail_closed(self):
        mutations = [lambda x: x.update(schema_version=True), lambda x: x.update(unknown=[]),
                     lambda x: x.update(contexts={}), lambda x: x["contexts"][0].update(extra="unlisted"),
                     lambda x: x["contexts"][0].pop("reason"),
                     lambda x: x["contexts"][0].update(member_sha256="BAD")]
        for index, mutate in enumerate(mutations):
            with self.subTest(index=index):
                root, ledger, _ = self.build()
                mutate(ledger)
                self.write_ledger(root, ledger)
                with self.assertRaises(ValueError):
                    references.check(root)

    def test_bound_member_cannot_be_a_symlink_or_directory(self):
        for mode in (0o120777, 0o040755):
            with self.subTest(mode=mode):
                root, ledger, body = self.build()
                buffer = io.BytesIO()
                info = zipfile.ZipInfo(self.member, (1980, 1, 1, 0, 0, 0))
                info.external_attr = mode << 16
                with zipfile.ZipFile(buffer, "w") as archive:
                    archive.writestr(info, body)
                archive = buffer.getvalue()
                self.put(root, self.archive, archive)
                ledger["contexts"][0]["archive_sha256"] = self.digest(archive)
                self.write_ledger(root, ledger)
                with self.assertRaisesRegex(ValueError, "regular Markdown member"):
                    references.check(root)

    def test_binding_paths_reject_traversal_absolute_and_ambiguous_forms(self):
        for field in ("archive_path", "member_path", "context_document"):
            for path in ("../escape.md", "/absolute.md", "a/../b.md", "a//b.md", "a\\b.md", "%2e%2e/b.md", "a!b.md"):
                with self.subTest(field=field, path=path):
                    root, ledger, _ = self.build()
                    ledger["contexts"][0][field] = path
                    self.write_ledger(root, ledger)
                    with self.assertRaisesRegex(ValueError, "relative path"):
                        references.check(root)

    def test_missing_real_target_is_not_waived(self):
        root, _, _ = self.build()
        (root / "docs/target.md").unlink()
        rows = self.archive_rows(references.check(root))
        self.assertEqual([r["status"] for r in rows if r["target"] == "target.md#claim"], ["missing-path"])

    def test_bad_heading_line_and_directory_fragments_fail(self):
        targets = {"target.md#absent": "missing-anchor", "target.md#L99": "missing-line-anchor",
                   "source.lean#L0": "missing-line-anchor", "source.lean#L3-L2": "missing-line-anchor",
                   "source.lean#unknown": "missing-anchor", "subdir/#L1": "missing-anchor"}
        for target, status in targets.items():
            with self.subTest(target=target):
                root, _, _ = self.build(("# Page\n[Target](" + target + ")\n").encode())
                self.assertEqual(self.archive_rows(references.check(root))[0]["status"], status)

    def test_context_relative_escape_is_rejected(self):
        root, _, _ = self.build(b"# Page\n[Escape](../../outside.md)\n")
        self.assertEqual(self.archive_rows(references.check(root))[0]["status"], "outside-repository")

    def test_symlink_escape_target_and_bound_document_are_rejected(self):
        outside = tempfile.TemporaryDirectory()
        self.addCleanup(outside.cleanup)
        external = Path(outside.name) / "outside.md"
        external.write_bytes(b"# Claim\n")
        root, _, body = self.build()
        (root / "docs/target.md").unlink()
        (root / "docs/target.md").symlink_to(external)
        rows = self.archive_rows(references.check(root))
        self.assertEqual([r["status"] for r in rows if r["target"] == "target.md#claim"], ["outside-repository"])
        external.write_bytes(body)
        (root / self.context).unlink()
        (root / self.context).symlink_to(external)
        with self.assertRaisesRegex(ValueError, "unsafe current file"):
            references.check(root)

    def test_disposition_and_archive_member_fallback_cannot_hide_missing_target(self):
        body = b"# Page\n[Missing](missing.md)\n`research/old/source.txt`\n"
        root, _, _ = self.build(body, extra=[("release/research/old/source.txt", b"historical only\n")])
        disposition = {"references": [{"id": "old", "source": self.archive + "!" + self.member,
                       "initial_reference": "missing.md", "disposition": "historical_output_not_committed",
                       "explanation": "This cannot waive a context-relative target."}]}
        self.put(root, "docs/REFERENCE_DISPOSITIONS.json", json.dumps(disposition).encode())
        rows = self.archive_rows(references.check(root))
        self.assertEqual({r["status"] for r in rows}, {"missing-path", "unresolved-literal-path"})
        self.assertTrue(all("resolved" not in r for r in rows))

    def test_invalid_binding_makes_public_cli_fail(self):
        root, ledger, _ = self.build()
        ledger["contexts"][0]["member_sha256"] = "0" * 64
        self.write_ledger(root, ledger)
        result = subprocess.run([sys.executable, references.__file__, "--root", str(root), "--check"],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("member hash mismatch", result.stderr)


if __name__ == "__main__":
    unittest.main()
