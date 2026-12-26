"""Focused minimum-width archive integrity tests; no Lean execution."""
import copy
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import audit_checkpoints


class Serotine13MinimumWidthArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-serotine13-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.name = audit_checkpoints.SEROTINE13_MINIMUM_WIDTH_MANIFEST
        self.folder = Path(self.name).parent
        self.archive_name = "P196_NonfullB_SuffixNumeric_Verified.tar.gz"
        self.source = "lean/P196Research13/BNonfullSuffixNumeric.lean.txt"
        self.object = "lean/P196Research13/BNonfullSuffixNumeric.olean"
        self.members = {self.source: b"-- frozen numeric source\n",
            "lean/P196Research13/BNonfullMinimumWidth.lean.txt": b"-- pending consumer\n",
            "research/notes/BNonfullMinimumWidth_generic_probe.lean.txt": b"-- conditional probe\n",
            "verification/original.log": b"original log\n", self.object: b"opaque archived object"}
        for member, raw in self.members.items():
            if member == self.object:
                continue
            path = self.root / self.folder / member
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        self.value = {"p196_status": "unresolved",
            "numeric_theorem": "P196Research13.BNonfullSuffixNumeric.profile_no_suffix",
            "numeric_status": "strict compile, official same-object replay, imported endpoint audit passed",
            "source_sha256": self.digest(self.members[self.source]),
            "object_sha256": self.digest(self.members[self.object]), "allowed_axioms_used": ["propext", "Quot.sound"],
            "archive": {"path": "/workspace/scratch/4b38b451f007/p196_nonfull_b/publication/" + self.archive_name},
            "actual196_minimum_width_status": "source checkpoint only; unconditional consumer gate pending",
            "generic_probe_status": "compiled only, suffix obstruction retained as explicit theorem parameter",
            "dependency_source_commit": "a" * 40}
        for key, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit")):
            mocked = patch.object(audit_checkpoints, key, value)
            mocked.start()
            self.addCleanup(mocked.stop)
        self.pin_patch = patch.object(audit_checkpoints, "SEROTINE13_MINIMUM_WIDTH_MANIFEST_BLOB", "")
        self.pin_patch.start()
        self.addCleanup(self.pin_patch.stop)
        self.repack()

    @staticmethod
    def digest(raw):
        return hashlib.sha256(raw).hexdigest()

    def pin(self, value=None):
        if value is not None:
            self.value = value
        raw = (json.dumps(self.value, indent=2) + "\n").encode()
        (self.root / self.name).write_bytes(raw)
        audit_checkpoints.SEROTINE13_MINIMUM_WIDTH_MANIFEST_BLOB = hashlib.sha1(
            b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

    def repack(self, members=None, extra=None):
        path = self.root / self.folder / self.archive_name
        with tarfile.open(path, "w:gz") as archive:
            for name, raw in (self.members if members is None else members).items():
                member = tarfile.TarInfo(name)
                member.size = len(raw)
                archive.addfile(member, io.BytesIO(raw))
            if extra is not None:
                member, raw = extra
                archive.addfile(member, io.BytesIO(raw) if member.isfile() else None)
        body = path.read_bytes()
        self.value["archive"].update(size=len(body), sha256=self.digest(body))
        self.pin()

    def test_exact_archive_binds_retained_sources_and_object_without_acceptance(self):
        original = (self.root / self.name).read_bytes()
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["verified-archived-object"], 1)
        self.assertFalse(result["manifests"][0]["compiler_acceptance_claimed"])
        self.assertTrue(result["manifests"][0]["pending_sources_remain_unverified"])
        self.assertEqual((self.root / self.name).read_bytes(), original)
        self.assertFalse(list(self.root.rglob("*.lean")))

    def test_changed_original_manifest_is_not_reinterpreted(self):
        path = self.root / self.name
        path.write_bytes(path.read_bytes() + b" ")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_scoped_statuses_and_compatibility_wrappers_cannot_bypass_validation(self):
        original = copy.deepcopy(self.value)
        for field, value in (("p196_status", "resolved"), ("actual196_minimum_width_status", "passed"),
                             ("generic_probe_status", "unconditional theorem"), ("files", {})):
            with self.subTest(field=field):
                changed = copy.deepcopy(original)
                changed[field] = value
                self.pin(changed)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_archive_transport_identity_is_checked_independently(self):
        original = copy.deepcopy(self.value)
        for field, value in (("size", True), ("size", 16 * 1024 ** 2 + 1), ("size", original["archive"]["size"] + 1),
                             ("path", "/different/archive.tar.gz"), ("sha256", "0" * 64)):
            with self.subTest(field=field):
                changed = copy.deepcopy(original)
                changed["archive"][field] = value
                self.pin(changed)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_missing_archive_or_retained_source_cannot_use_a_fallback(self):
        for relative in (self.archive_name, self.source):
            with self.subTest(path=relative):
                path = self.root / self.folder / relative
                raw = path.read_bytes()
                try:
                    path.unlink()
                    self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                finally:
                    path.write_bytes(raw)

    def test_current_retained_source_and_declared_member_hashes_are_checked(self):
        path = self.root / self.folder / self.source
        raw = path.read_bytes()
        path.write_bytes(raw + b"changed\n")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        path.write_bytes(raw)
        original = copy.deepcopy(self.value)
        for field in ("source_sha256", "object_sha256"):
            with self.subTest(field=field):
                changed = copy.deepcopy(original)
                changed[field] = "0" * 64
                self.pin(changed)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_unsafe_duplicate_and_nonregular_archive_members_fail(self):
        for name, kind in (("../escape", tarfile.REGTYPE), (self.source, tarfile.REGTYPE),
                           ("symlink", tarfile.SYMTYPE), ("hardlink", tarfile.LNKTYPE)):
            with self.subTest(name=name, kind=kind):
                member = tarfile.TarInfo(name)
                member.type = kind
                if kind != tarfile.REGTYPE:
                    member.linkname = self.source
                self.repack(extra=(member, b""))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_missing_object_or_extra_compiled_object_fails(self):
        missing = dict(self.members)
        del missing[self.object]
        self.repack(members=missing)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        additional = dict(self.members)
        additional["lean/unexpected.olean"] = b"other object"
        self.repack(members=additional)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)


class Serotine13PhysicalHistoryArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-serotine13-history-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.name = audit_checkpoints.SEROTINE13_PHYSICAL_HISTORY_MANIFEST
        self.folder = Path(self.name).parent
        self.archive_name = "P196_NonfullB_PhysicalAndHistory_Checkpoint.tar.gz"
        self.objects = audit_checkpoints.SEROTINE13_PHYSICAL_HISTORY_ARCHIVED_OBJECTS
        self.members = {"README.md": b"Unresolved and pending historical checkpoint.\n",
                        "verification/original.json": b'{"status":"pending","failed_attempt_preserved":true}\n'}
        for name in sorted(self.objects):
            self.members[name] = ("opaque object " + name).encode()
            self.members[name[:-6] + ".lean.txt"] = ("-- archived source " + name + "\n").encode()
        for i in range(53):
            self.members[f"verification/original-{i:02d}.log"] = (f"original receipt {i}\n").encode()
        self.assertEqual(len(self.members), 61)
        for name, raw in self.members.items():
            if name in self.objects:
                continue
            path = self.root / self.folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        self.value = {"path": "/workspace/scratch/4b38b451f007/p196_nonfull_b/publication/" + self.archive_name,
                      "files": [{"path": name, "bytes": len(raw), "sha256": self.digest(raw)}
                                for name, raw in self.members.items()]}
        for key, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit"),
                           ("SEROTINE13_PHYSICAL_HISTORY_MANIFEST_BLOB", "")):
            mocked = patch.object(audit_checkpoints, key, value)
            mocked.start()
            self.addCleanup(mocked.stop)
        self.repack()

    @staticmethod
    def digest(raw):
        return hashlib.sha256(raw).hexdigest()

    def pin(self, value=None):
        if value is not None:
            self.value = value
        raw = (json.dumps(self.value, indent=2) + "\n").encode()
        (self.root / self.name).write_bytes(raw)
        audit_checkpoints.SEROTINE13_PHYSICAL_HISTORY_MANIFEST_BLOB = hashlib.sha1(
            b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

    def repack(self, members=None, extra=None):
        path = self.root / self.folder / self.archive_name
        with tarfile.open(path, "w:gz") as archive:
            for name, raw in (self.members if members is None else members).items():
                member = tarfile.TarInfo(name)
                member.size = len(raw)
                archive.addfile(member, io.BytesIO(raw))
            if extra is not None:
                member, raw = extra
                archive.addfile(member, io.BytesIO(raw) if member.isfile() else None)
        raw = path.read_bytes()
        self.value.update(size=len(raw), sha256=self.digest(raw))
        self.pin()

    def test_original_archive_members_pass_without_extracting_objects_or_promoting_status(self):
        original = (self.root / self.name).read_bytes()
        receipt = self.root / self.folder / "verification/original.json"
        receipt_raw = receipt.read_bytes()
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["file_record_count"], 62)
        self.assertEqual(result["status_counts"]["verified-archived-object"], 3)
        self.assertEqual(result["manifests"][0]["archive_member_count"], 61)
        self.assertFalse(result["manifests"][0]["compiler_acceptance_claimed"])
        self.assertFalse(result["manifests"][0]["canonical_acceptance_claimed"])
        self.assertEqual((self.root / self.name).read_bytes(), original)
        self.assertEqual(receipt.read_bytes(), receipt_raw)
        self.assertFalse(list(self.root.rglob("*.olean")))
        self.assertFalse(list(self.root.rglob("*.lean")))

    def test_changed_original_manifest_cannot_fall_through_to_generic_files(self):
        path = self.root / self.name
        path.write_bytes(path.read_bytes() + b" ")
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")

    def test_missing_archive_source_or_original_receipt_fails(self):
        source = sorted(self.objects)[0][:-6] + ".lean.txt"
        for relative in (self.archive_name, source, "verification/original.json"):
            with self.subTest(path=relative):
                path = self.root / self.folder / relative
                raw = path.read_bytes()
                try:
                    path.unlink()
                    result = audit_checkpoints.run()
                    self.assertGreater(result["failure_count"], 0)
                    self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")
                    self.assertNotIn("recorded_history_bytes_preserved", result["manifests"][0])
                finally:
                    path.write_bytes(raw)

    def test_changed_retained_history_or_source_fails(self):
        source = sorted(self.objects)[0][:-6] + ".lean.txt"
        for relative, changed in ((source, b"different source\n"),
                                  ("verification/original.json", b'{"status":"passed"}\n')):
            with self.subTest(path=relative):
                path = self.root / self.folder / relative
                raw = path.read_bytes()
                try:
                    path.write_bytes(changed)
                    result = audit_checkpoints.run()
                    self.assertGreater(result["failure_count"], 0)
                    self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")
                    self.assertNotIn("recorded_history_bytes_preserved", result["manifests"][0])
                finally:
                    path.write_bytes(raw)

    def test_declared_member_digest_size_and_object_coverage_are_enforced(self):
        original = copy.deepcopy(self.value)
        changed_values = []
        for key, value in (("bytes", True), ("bytes", 1), ("sha256", "0" * 64), ("path", "../escape")):
            changed = copy.deepcopy(original)
            changed["files"][0][key] = value
            changed_values.append(changed)
        changed = copy.deepcopy(original)
        changed["files"][1] = copy.deepcopy(changed["files"][0])
        changed_values.append(changed)
        changed = copy.deepcopy(original)
        changed["files"] = [entry for entry in changed["files"] if entry["path"] not in self.objects]
        changed_values.append(changed)
        for changed in changed_values:
            with self.subTest(files=changed["files"][0]):
                self.pin(changed)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_archive_transport_identity_and_shape_are_enforced(self):
        original = copy.deepcopy(self.value)
        for key, value in (("size", True), ("size", 16 * 1024 ** 2 + 1), ("size", original["size"] + 1),
                           ("sha256", "0" * 64), ("path", "/different/archive.tar.gz"),
                           ("canonical_status", "accepted")):
            with self.subTest(field=key):
                changed = copy.deepcopy(original)
                changed[key] = value
                self.pin(changed)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_missing_or_corrupt_archived_object_and_unlisted_member_fail(self):
        name = sorted(self.objects)[0]
        changed = dict(self.members)
        del changed[name]
        self.repack(members=changed)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        changed = dict(self.members)
        changed[name] = b"corrupted archived object"
        self.repack(members=changed)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        changed = dict(self.members)
        changed["unlisted.log"] = b"extra"
        self.repack(members=changed)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_unsafe_duplicate_and_nonregular_archive_members_fail(self):
        for name, kind in (("../escape", tarfile.REGTYPE), ("README.md", tarfile.REGTYPE),
                           ("symlink", tarfile.SYMTYPE), ("hardlink", tarfile.LNKTYPE)):
            with self.subTest(name=name, kind=kind):
                member = tarfile.TarInfo(name)
                member.type = kind
                if kind != tarfile.REGTYPE:
                    member.linkname = "README.md"
                self.repack(extra=(member, b""))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
