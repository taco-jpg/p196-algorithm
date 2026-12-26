"""Exercise frozen Serotine11 archive bindings without executing retained sources."""
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile

import audit_checkpoints
from physical_migration import load_migration


class Serotine11ThirteenModuleArchiveTests(unittest.TestCase):
    PREFIX = "research/checkpoints/serotine11-first-hit"
    CURRENT = PREFIX + "/verification/checked-current-manifest.json"
    FROZEN = PREFIX + "/verification/checked-thirteen-module-manifest-1f0a52642d9c.json"
    FIVE = PREFIX + "/verification/checked-five-module-manifest.json"
    UPSTREAM = "research/checkpoints/serotine1-nongrowth"

    @classmethod
    def setUpClass(cls):
        cls.origin = Path(os.environ.get("P196_SEROTINE11_FIXTURE_ROOT", str(audit_checkpoints.ROOT)))
        cls.migration = load_migration(cls.origin)

    @classmethod
    def original_bytes(cls, relative):
        return cls.migration.read_before(relative) if cls.migration.present else (cls.origin / relative).read_bytes()

    def setUp(self):
        origin = self.origin
        self.temp = tempfile.TemporaryDirectory(prefix="p196-serotine11-v2-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.value = json.loads(self.original_bytes(self.FROZEN))
        old = json.loads(self.original_bytes(self.FIVE))
        wanted = set(old["files"]) | {self.CURRENT[len(self.PREFIX) + 1:],
            self.FROZEN[len(self.PREFIX) + 1:], self.FIVE[len(self.PREFIX) + 1:]}

        def references(value):
            if isinstance(value, dict):
                if isinstance(value.get("path"), str) and isinstance(value.get("sha256"), str):
                    if not value["path"].startswith("/"):
                        wanted.add(value["path"])
                for child in value.values():
                    references(child)
            elif isinstance(value, list):
                for child in value:
                    references(child)

        references(self.value)
        wanted.update(row["source"] for row in self.value["modules"])
        self.original_documents = self.read_original_documents(
            origin, {self.PREFIX + "/" + relative for relative in wanted})
        for relative in sorted(wanted):
            self.copy_file(origin, self.PREFIX + "/" + relative)
        for relative in self.value["upstream_reused_triple"]["files"]:
            self.copy_file(origin, self.UPSTREAM + "/" + relative)
        pin_patch = patch.object(audit_checkpoints, "_SX_MANIFEST_BLOBS", dict(audit_checkpoints._SX_MANIFEST_BLOBS))
        pin_patch.start()
        self.addCleanup(pin_patch.stop)

    def read_original_documents(self, origin, wanted):
        """Keep this historical fixture independent of unrelated current docs."""
        if self.migration.present:
            return {}
        sidecar = origin / audit_checkpoints.DocumentationTranslationProvenance.PATH
        if not sidecar.exists():
            return {}
        value = json.loads(sidecar.read_text())
        pin = value["archive"]
        self.assertTrue(audit_checkpoints._safe_relative(pin["path"]))
        packed = (origin / pin["path"]).read_bytes()
        self.assertEqual((self.digest(packed), len(packed)), (pin["sha256"], pin["bytes"]))
        originals = {}
        with tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz") as archive:
            members = archive.getmembers()
            for relative in sorted(wanted & value["documents"].keys()):
                document = value["documents"][relative]
                self.assertTrue(relative.endswith(".md"))
                self.assertEqual(document["archive_member"], relative)
                matching = [member for member in members if member.name == relative]
                self.assertEqual(len(matching), 1)
                self.assertTrue(matching[0].isfile())
                with archive.extractfile(matching[0]) as stream:
                    raw = stream.read()
                original = document["original"]
                self.assertEqual((self.digest(raw), self.blob(raw), len(raw)),
                                 (original["sha256"], original["git_blob_sha1"], original["bytes"]))
                originals[relative] = raw
        return originals

    def copy_file(self, origin, relative):
        target = self.root / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if relative in self.original_documents:
            # These existing packet tests exercise the original immutable
            # receipts; translation provenance has its own focused tests.
            target.write_bytes(self.original_documents[relative])
        else:
            target.write_bytes(self.original_bytes(relative))

    @staticmethod
    def digest(raw):
        return hashlib.sha256(raw).hexdigest()

    @staticmethod
    def blob(raw):
        return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

    def inspect(self, name=None):
        name = name or self.CURRENT
        records = []
        result = audit_checkpoints.inspect_serotine_extra(
            name, json.loads((self.root / name).read_text()), [], records, root=self.root)
        self.assertIsNotNone(result)
        return result, records

    def assert_rejected(self, name=None):
        report, _ = self.inspect(name)
        self.assertEqual(report["status"], "needs-schema-review", report)

    def pin(self, value):
        raw = (json.dumps(value, indent=2) + "\n").encode()
        (self.root / self.CURRENT).write_bytes(raw)
        audit_checkpoints._SX_MANIFEST_BLOBS[self.CURRENT] = self.blob(raw)

    def rebind_zip_transport(self, entries):
        """Test-only transport update leaves all original object identities fixed."""
        value = copy.deepcopy(self.value)
        destination = self.root / self.PREFIX / value["object_recovery"]["archive"]["path"]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", UserWarning)
            with zipfile.ZipFile(destination, "w", compression=zipfile.ZIP_DEFLATED) as packed:
                for name, raw in entries:
                    packed.writestr(name, raw)
        raw = destination.read_bytes()
        object_manifest = self.root / self.PREFIX / value["object_recovery"]["manifest"]["path"]
        index = json.loads(object_manifest.read_text())
        index.update(sha256=self.digest(raw), bytes=len(raw))
        index_raw = (json.dumps(index, indent=2) + "\n").encode()
        object_manifest.write_bytes(index_raw)
        value["object_recovery"]["archive"]["sha256"] = self.digest(raw)
        value["object_recovery"].update(bytes=len(raw), git_blob=self.blob(raw))
        value["object_recovery"]["manifest"]["sha256"] = self.digest(index_raw)
        self.pin(value)

    def test_both_original_aliases_bind_sources_receipts_and_thirteen_archived_objects(self):
        for name in (self.CURRENT, self.FROZEN):
            with self.subTest(name=name):
                original = (self.root / name).read_bytes()
                report, records = self.inspect(name)
                self.assertEqual(report["status"], "inspected-archive-metadata", report)
                self.assertFalse(report["compiler_acceptance_claimed"])
                self.assertFalse(report["canonical_acceptance_claimed"])
                self.assertTrue(records)
                self.assertFalse(any(row["status"] in {"missing", "digest-mismatch", "size-mismatch"}
                                     for row in records))
                self.assertEqual((self.root / name).read_bytes(), original)
        self.assertFalse(list(self.root.rglob("*.olean")))
        self.assertFalse(list(self.root.rglob("*.lean")))

    def test_changed_original_manifest_cannot_fall_through_to_generic_handler(self):
        path = self.root / self.CURRENT
        path.write_bytes(path.read_bytes() + b" ")
        self.assert_rejected()

    def test_missing_or_changed_declared_source_receipt_history_or_upstream_bytes_fail(self):
        module = self.value["modules"][0]
        relative = [self.PREFIX + "/" + module["source"],
            self.PREFIX + "/" + module["evidence"][0]["path"],
            self.PREFIX + "/" + module["per_target_verification"]["path"],
            self.PREFIX + "/" + self.value["historical_pending_records"][0]["path"],
            self.PREFIX + "/README.md", self.UPSTREAM + "/triple_official_replay.json"]
        for name in relative:
            path = self.root / name
            original = path.read_bytes()
            for absent in (True, False):
                with self.subTest(name=name, absent=absent):
                    try:
                        if absent:
                            path.unlink()
                        else:
                            path.write_bytes(original + b" ")
                        self.assert_rejected()
                    finally:
                        path.write_bytes(original)

    def test_old_five_module_readme_uses_exact_alias_or_original_snapshot(self):
        alias = self.root / self.PREFIX / self.value["supersedes"]["contemporaneous_readme_copy"]["path"]
        current = self.root / self.PREFIX / "README.md"
        old_raw = alias.read_bytes()
        report, _ = self.inspect(self.FIVE)
        self.assertEqual(report["status"], "inspected-archive-metadata", report)
        alias.unlink()
        self.assert_rejected(self.FIVE)
        alias.write_bytes(old_raw + b" ")
        self.assert_rejected(self.FIVE)
        alias.unlink()
        current.write_bytes(old_raw)
        report, _ = self.inspect(self.FIVE)
        self.assertEqual(report["status"], "inspected-archive-metadata", report)

    def test_archive_bytes_are_required_and_cannot_be_replaced(self):
        path = self.root / self.PREFIX / self.value["object_recovery"]["archive"]["path"]
        original = path.read_bytes()
        path.unlink()
        self.assert_rejected()
        path.write_bytes(original + b" ")
        self.assert_rejected()

    def test_object_digest_and_exact_zip_coverage_survive_rebound_transport(self):
        archive = self.root / self.PREFIX / self.value["object_recovery"]["archive"]["path"]
        with zipfile.ZipFile(archive) as packed:
            original = [(item.filename, packed.read(item)) for item in packed.infolist()]
        object_name = next(name for name, _ in original if name.endswith(".olean"))
        cases = [
            [(name, raw + b" " if name == object_name else raw) for name, raw in original],
            [(name, raw) for name, raw in original if name != object_name],
            original + [(object_name, b"duplicate")],
            original + [("../escape", b"unsafe")],
            original + [("unlisted.olean", b"undeclared")],
        ]
        for index, entries in enumerate(cases):
            with self.subTest(case=index):
                self.rebind_zip_transport(entries)
                self.assert_rejected()

    def test_module_source_endpoint_and_count_correspondence_are_independently_checked(self):
        variants = []
        changed = copy.deepcopy(self.value)
        changed["modules"][0]["source_sha256"] = "0" * 64
        variants.append(changed)
        changed = copy.deepcopy(self.value)
        changed["modules"][0]["object_sha256"] = "0" * 64
        variants.append(changed)
        changed = copy.deepcopy(self.value)
        changed["modules"][0]["original_compilation_source"] = "P196/Wrong.lean"
        variants.append(changed)
        changed = copy.deepcopy(self.value)
        changed["modules"][0]["status"] = "PENDING"
        variants.append(changed)
        changed = copy.deepcopy(self.value)
        changed["checked_public_endpoint_count"] = 42
        variants.append(changed)
        changed = copy.deepcopy(self.value)
        changed["modules"][1]["endpoint_axioms"] = copy.deepcopy(changed["modules"][0]["endpoint_axioms"])
        variants.append(changed)
        changed = copy.deepcopy(self.value)
        changed["retained_source_copies"][changed["modules"][0]["original_compilation_source"]] = "P196/Wrong.lean.txt"
        variants.append(changed)
        for index, changed in enumerate(variants):
            with self.subTest(case=index):
                self.pin(changed)
                self.assert_rejected()

    def test_upstream_reuse_is_excluded_from_new_count_and_bound_to_original_record(self):
        for field, value in (("included_in_new_target_count", True), ("status", "changed historical status")):
            with self.subTest(field=field):
                changed = copy.deepcopy(self.value)
                changed["upstream_reused_triple"][field] = value
                self.pin(changed)
                self.assert_rejected()
