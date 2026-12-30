"""Regression tests for the exact frozen r627 checkpoint gate."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import audit_r627_checkpoint as r627


class R627Tests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        original_root = Path(__file__).resolve().parents[1]
        archive = self.root / r627.BASE
        # Copy the retained packet and all prior declared file targets. This
        # tests the genuine archived bytes, not an invented passing manifest.
        packet = r627.locate(original_root, r627.PACKET)
        for source in packet.rglob("*"):
            if source.is_file():
                self.assertFalse(source.is_symlink())
                logical = r627.original_path(source.relative_to(original_root).as_posix())
                target = self.root / logical
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
        original = r627.locate(original_root, r627.ORIGINAL)
        dest = self.root / r627.ORIGINAL
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, dest)
        old = json.loads(original.read_bytes())
        for target in old["files"]:
            source = (original.parent / target).resolve()
            target_path = self.root / r627.original_path(source.relative_to(original_root).as_posix())
            target_path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target_path)

    def audit(self, name):
        rows = []
        value = json.loads((self.root / name).read_bytes())
        result = r627.inspect(name, value, rows, root=self.root)
        return result, rows

    def test_exact_packet_and_relocated_prior(self):
        result, rows = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "inspected", result)
        mapped = [row for row in rows if row["role"] == "historical-r627-relative-base"]
        self.assertEqual(len(mapped), 56)
        self.assertTrue(all(row["status"] == "verified-historical-map" for row in mapped))
        self.assertEqual(sum(not row["declared_path"].startswith("../") for row in mapped), 26)
        result, rows = self.audit(r627.NEW)
        self.assertEqual(result["status"], "inspected", result)
        self.assertTrue(all(row["status"].startswith("verified") for row in rows))

    def test_missing_original_relative_payload_fails(self):
        (self.root / r627.BASE / "evidence/AdaptiveWidth.log").unlink()
        result, rows = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "missing" for row in rows))

    def test_altered_original_relative_payload_fails(self):
        path = self.root / r627.BASE / "evidence/AdaptiveWidth.log"
        path.write_bytes(path.read_bytes() + b"\n")
        result, rows = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "digest-mismatch" for row in rows))

    def test_altered_copied_manifest_fails(self):
        path = self.root / r627.PREVIOUS
        saved = path.read_bytes()
        path.write_bytes(saved + b"\n")
        result, _ = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")
        path.write_bytes(saved)
        original = self.root / (r627.PREVIOUS + ".original")
        self.assertTrue(original.is_file())
        original.write_bytes(original.read_bytes() + b"\n")
        result, _ = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")

    def test_missing_receipt_and_altered_object_fail(self):
        packet = self.root / r627.PACKET
        receipt = packet / "evidence/LowTotals/receipt.json"
        original = receipt.read_bytes()
        receipt.unlink()
        result, rows = self.audit(r627.NEW)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "missing" for row in rows))
        receipt.write_bytes(original)
        obj = packet / "objects/LowTotals.olean.gz.b64"
        obj.write_bytes(obj.read_bytes() + b"\n")
        result, rows = self.audit(r627.NEW)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "digest-mismatch" for row in rows))

    def test_canonical_preserves_all_originals_and_frozen_layout(self):
        if not r627.canonical_mode(self.root):
            self.skipTest("historical pre-PR531 fixture has no canonical custody set")
        result, _ = self.audit(r627.NEW)
        self.assertEqual(result["status"], "inspected", result)
        # Retire the canonical projection only in this isolated fixture. The
        # exact immutable PR527 bytes must remain independently auditable.
        for name in (r627.NEW, r627.PREVIOUS, r627.SUMS):
            path = self.root / name
            original = self.root / (name + ".original")
            path.write_bytes(original.read_bytes())
            original.unlink()
        self.assertFalse(r627.canonical_mode(self.root))
        for name in (r627.NEW, r627.PREVIOUS):
            result, _ = self.audit(name)
            self.assertEqual(result["status"], "inspected", result)

    def test_canonical_original_and_live_checksum_tamper_fail(self):
        if not r627.canonical_mode(self.root):
            self.skipTest("historical pre-PR531 fixture has no canonical custody set")
        original = self.root / (r627.NEW + ".original")
        raw = original.read_bytes()
        original.write_bytes(raw + b"\n")
        result, _ = self.audit(r627.NEW)
        self.assertEqual(result["status"], "needs-schema-review")
        original.write_bytes(raw)
        checks = self.root / r627.SUMS
        checks.write_bytes(checks.read_bytes() + b"\n")
        result, _ = self.audit(r627.NEW)
        self.assertEqual(result["status"], "needs-schema-review")

    def test_endpoint_semantics_reject_wrong_axioms(self):
        with self.assertRaises(ValueError):
            r627.audit_log(b"'Example' depends on axioms: [sorryAx]\n",
                           {"Example": ["propext"]})

    def test_does_not_claim_other_manifest_names(self):
        self.assertIsNone(r627.inspect("other/manifest.json", {}, [], root=self.root))

    def test_context_prefix_inverse_retains_physical_and_original_identities(self):
        for path, binding in r627.README_CONTEXT_BINDINGS.items():
            with self.subTest(path=path):
                current = (self.root / path).read_bytes()
                self.assertEqual((r627.blob(current), r627.sha(current), len(current)), binding["current"])
                rows = []
                original = r627.read(self.root, r627.PREVIOUS, path, rows,
                    digest=binding["original"][1], size=binding["original"][2],
                    git_blob=binding["original"][0], historical=path)
                self.assertEqual((r627.blob(original), r627.sha(original), len(original)), binding["original"])
                self.assertEqual(current[binding["prefix_bytes"]:], original)
                self.assertEqual(len(rows), 1)
                row = rows[0]
                self.assertEqual(row["status"], "verified-historical-map")
                self.assertEqual((row["actual_git_blob_sha1"], row["actual_sha256"], row["bytes"]),
                                 binding["current"])
                self.assertEqual((row["snapshot_git_blob_sha1"], row["snapshot_sha256"], row["snapshot_bytes"]),
                                 binding["original"])
                self.assertTrue(row["historical_document_context"])
                self.assertFalse(row["compiler_acceptance_claimed"])
                self.assertFalse(row["canonical_acceptance_claimed"])

    def test_context_prefix_projection_rejects_changed_or_repeated_bytes(self):
        for path, binding in r627.README_CONTEXT_BINDINGS.items():
            physical = self.root / path
            raw = physical.read_bytes()
            prefix = raw[:binding["prefix_bytes"]]
            variants = (raw + b" ", raw[1:], prefix + raw,
                        raw[:-1] + (b"X" if raw[-1:] != b"X" else b"Y"))
            try:
                for number, changed in enumerate(variants):
                    with self.subTest(path=path, variant=number):
                        physical.write_bytes(changed)
                        rows = []
                        with self.assertRaisesRegex(ValueError, "Altered retained payload"):
                            r627.read(self.root, r627.PREVIOUS, path, rows,
                                digest=binding["original"][1], size=binding["original"][2],
                                git_blob=binding["original"][0])
                        self.assertEqual(rows[-1]["status"], "digest-mismatch")
                        self.assertNotIn("historical_document_context", rows[-1])
            finally:
                physical.write_bytes(raw)

    def test_context_prefix_projection_requires_every_declared_original_pin(self):
        path, binding = next(iter(r627.README_CONTEXT_BINDINGS.items()))
        good = {"digest": binding["original"][1], "size": binding["original"][2],
                "git_blob": binding["original"][0]}
        for field, wrong in (("digest", "0" * 64), ("size", good["size"] + 1),
                             ("git_blob", "0" * 40)):
            with self.subTest(field=field):
                rows, expected = [], dict(good)
                expected[field] = wrong
                with self.assertRaises(ValueError):
                    r627.read(self.root, r627.PREVIOUS, path, rows, **expected)
                self.assertEqual(rows[-1]["status"], "digest-mismatch")
                self.assertNotIn("historical_document_context", rows[-1])

    def test_context_prefix_projection_never_applies_to_unlisted_markdown(self):
        path, binding = next(iter(r627.README_CONTEXT_BINDINGS.items()))
        other = r627.BASE + "/unlisted-reading-copy.md"
        (self.root / other).write_bytes((self.root / path).read_bytes())
        rows = []
        with self.assertRaisesRegex(ValueError, "Altered retained payload"):
            r627.read(self.root, r627.PREVIOUS, other, rows,
                digest=binding["original"][1], size=binding["original"][2])
        self.assertEqual(rows[-1]["status"], "digest-mismatch")
        self.assertNotIn("historical_document_context", rows[-1])

    def test_four_named_import_moves_roundtrip_and_reject_ambiguity(self):
        self.assertEqual(len(r627.CANONICAL_IMPORT_PATHS), 4)
        for original, current in r627.CANONICAL_IMPORT_PATHS.items():
            with self.subTest(path=original), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                actual = root / current
                actual.parent.mkdir(parents=True)
                actual.write_bytes(b"owned path-routing fixture\n")
                self.assertEqual(r627.original_path(current), original)
                self.assertEqual(r627.locate(root, original), actual)
                prior = root / original
                prior.parent.mkdir(parents=True)
                prior.write_bytes(actual.read_bytes())
                with self.assertRaisesRegex(ValueError, "Ambiguous"):
                    r627.locate(root, original)
                prior.unlink()
                old_physical = root / (r627.PHYSICAL_BASE + original[len(r627.BASE):])
                old_physical.parent.mkdir(parents=True)
                old_physical.write_bytes(actual.read_bytes())
                with self.assertRaisesRegex(ValueError, "Ambiguous"):
                    r627.locate(root, original)

    def test_unlisted_import_names_do_not_gain_a_named_current_alias(self):
        original, current = next(iter(r627.CANONICAL_IMPORT_PATHS.items()))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            actual = root / current
            actual.parent.mkdir(parents=True)
            actual.write_bytes(b"owned path-routing fixture\n")
            other = original.removesuffix(".lean.in") + "-unselected.lean.in"
            self.assertFalse(r627.locate(root, other).exists())
            self.assertNotEqual(r627.locate(root, other), actual)
