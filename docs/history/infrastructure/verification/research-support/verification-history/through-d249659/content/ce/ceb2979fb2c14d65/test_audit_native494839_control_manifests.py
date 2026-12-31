"""Regression tests for exact historical 494839 control custody.

These tests do not invoke Lean, restore providers, or download artifacts.
The positive corpus reads only original files already retained in checkout.
"""
import copy
import hashlib
import io
import json
from pathlib import Path
import shutil
import stat
import tempfile
import unittest
from unittest import mock
import zipfile

import audit_native494839_control_manifests as audit

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "research/checkpoints/494839-source-progress-cp440/original57-sixteen-tail/packet/SOURCE_MANIFEST.json"
NATIVE = "research/checkpoints/494839-native311/RESTORE_MANIFEST.json"
PREPARATION = "research/checkpoints/494839-native50-cp451/preparation/MANIFEST_PREPARATION.json"
PUBLICATION = "research/checkpoints/494839-native53-evidence-52729213828/PUBLICATION_MANIFEST.json"


class Native494839ControlTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = audit.inventory(ROOT)

    def raw(self, name):
        return (ROOT / name).read_bytes()

    def value(self, name):
        return audit.parse(self.raw(name))

    def profile(self, name):
        return self.data["profiles"][self.data["bindings"][name]["git_blob"]]

    def run_inspect(self, name, value=None, root=ROOT):
        rows = []
        def check(manifest, path, expected, size, *, role, expected_git_blob):
            self.assertEqual(manifest, name)
            self.assertEqual(role, "transported-file")
            actual = root / path
            self.assertTrue(actual.is_file())
            self.assertFalse(actual.is_symlink())
            raw = actual.read_bytes()
            self.assertEqual(audit.identity(raw), (expected_git_blob, expected, size))
            rows.append({"status": "verified", "role": role})
        result = audit.inspect(name, self.value(name) if value is None else value,
                               rows, check=check, root=root)
        return result, rows

    def miniature_source_checkout(self, destination):
        files = [audit.DATA_PATH, SOURCE]
        for item in self.value(SOURCE)["subjects"]:
            files.append(self.data["retained_sources"][item["source"]["git_blob"]]["path"])
        for name in files:
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)
        return files

    def test_entire_exact_original_corpus(self):
        self.assertEqual(len(self.data["bindings"]), 63)
        self.assertEqual(len(self.data["profiles"]), 25)
        self.assertEqual(len(self.data["retained_sources"]), 69)
        kinds = set()
        for name in sorted(audit.RECOGNIZED):
            with self.subTest(name=name):
                result, rows = self.run_inspect(name)
                self.assertEqual(result["status"], "inspected-archive-metadata", result)
                self.assertFalse(result["proof_promotion"])
                self.assertFalse(result["compiler_acceptance_claimed"])
                self.assertFalse(result["new_provider_acquisition"])
                self.assertEqual(result["native_invocations"], 0)
                self.assertGreaterEqual(len(rows), 1)
                profile = self.profile(name)
                kinds.add(profile["kind"])
                self.assertEqual(result["original_control_status"], self.value(name).get("status"))
                if profile["kind"] == "native":
                    self.assertFalse(result["provider_payloads_rehashed"])
                    self.assertFalse(result["runtime_payloads_rehashed"])
                    self.assertEqual(result["retained_selected_sources_rehashed"] +
                                     result["external_selected_source_fingerprints"],
                                     profile["subject_count"])
                if name == PUBLICATION:
                    self.assertEqual(result["published_files_rehashed"], 239)
                    self.assertEqual(result["original_zip_members_rehashed"], 1112)
                    self.assertEqual(result["archive_only_files_rehashed"], 882)
                    self.assertEqual(result["published_olean_files_rehashed"], 3)
        self.assertEqual(kinds, {"native", "preparation", "source", "publication"})

    def test_supplied_value_cannot_change_status_or_provider_pin(self):
        for mutate in (
                lambda x: x.update(status="ACCEPTED"),
                lambda x: x["providers"][0]["object"].update(sha256="0" * 64),
                lambda x: x["subjects"][0]["source"].update(bytes=1)):
            value = self.value(NATIVE)
            mutate(value)
            result, rows = self.run_inspect(NATIVE, value)
            self.assertEqual(result["status"], "needs-schema-review")
            self.assertIn("supplied manifest differs", result["error"])
            self.assertEqual(rows, [])

    def test_legacy_metadata_checker_is_reused(self):
        ids = self.data["legacy_metadata_profiles"]
        with mock.patch.object(audit.native43, "verify_metadata",
                               wraps=audit.native43.verify_metadata) as reused:
            for blob in ids:
                name = next(p for p, row in self.data["bindings"].items() if row["git_blob"] == blob)
                audit.verify_native(self.value(name), self.profile(name), self.data)
            self.assertEqual(reused.call_count, 3)

    def test_unknown_path_never_gains_schema_or_directory_admission(self):
        check = mock.Mock(side_effect=AssertionError("unexpected retained-file check"))
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name in ("other/RESTORE_MANIFEST.json",
                         "research/checkpoints/494839-unlisted/RESTORE_MANIFEST.json"):
                self.assertIsNone(audit.inspect(name, self.value(NATIVE), [],
                                                check=check, root=root))
        check.assert_not_called()

    def test_control_and_binding_table_changes_fail(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            self.miniature_source_checkout(root)
            original = (root / SOURCE).read_bytes()
            (root / SOURCE).write_bytes(original + b" ")
            result, _ = self.run_inspect(SOURCE, self.value(SOURCE), root)
            self.assertEqual(result["status"], "needs-schema-review")
            (root / SOURCE).write_bytes(original)
            data_path = root / audit.DATA_PATH
            data_path.write_bytes(data_path.read_bytes() + b" ")
            result, _ = self.run_inspect(SOURCE, self.value(SOURCE), root)
            self.assertEqual(result["status"], "needs-schema-review")
            self.assertIn("binding table differs", result["error"])

    def test_missing_or_changed_retained_source_fails(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = self.miniature_source_checkout(root)
            path = root / files[2]
            original = path.read_bytes()
            path.unlink()
            result, _ = self.run_inspect(SOURCE, self.value(SOURCE), root)
            self.assertEqual(result["status"], "needs-schema-review")
            path.write_bytes(original + b"\n")
            result, _ = self.run_inspect(SOURCE, self.value(SOURCE), root)
            self.assertEqual(result["status"], "needs-schema-review")

    def test_alias_and_mode_changes_fail(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = self.miniature_source_checkout(root)
            path = root / files[2]
            original = path.read_bytes()
            target = root / "alias-target.lean.txt"
            target.write_bytes(original)
            path.unlink()
            path.symlink_to(target)
            result, _ = self.run_inspect(SOURCE, self.value(SOURCE), root)
            self.assertEqual(result["status"], "needs-schema-review")
            path.unlink()
            path.write_bytes(original)
            path.chmod(0o755)
            result, _ = self.run_inspect(SOURCE, self.value(SOURCE), root)
            self.assertEqual(result["status"], "needs-schema-review")

    def test_native_semantics_reject_inconsistent_object_and_parts(self):
        value = self.value(NATIVE)
        direct = next(x for x in value["providers"]
                      if x["provider"]["kind"] == "direct_authenticated_git_blob")
        direct["provider"]["object_blob"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "direct provider"):
            audit.verify_native(value, self.profile(NATIVE), self.data)
        value = self.value(NATIVE)
        zipped = next(x for x in value["providers"]
                      if x["provider"]["kind"] == "retained_gzip_carriers")
        zipped["provider"]["parts"][0]["offset"] = 1
        with self.assertRaisesRegex(ValueError, "gzip part"):
            audit.verify_native(value, self.profile(NATIVE), self.data)
        value = self.value(NATIVE)
        value["subjects"][0]["imports"].append("P196.Missing.Original")
        with self.assertRaisesRegex(ValueError, "unresolved project dependency"):
            audit.verify_native(value, self.profile(NATIVE), self.data)

    def test_preparation_references_are_typed_not_acquired(self):
        value = self.value(PREPARATION)
        result = audit.verify_preparation(value, self.profile(PREPARATION))
        self.assertGreater(result["historical_preparation_references"], 400)
        value["historical_input_custody"].append(copy.deepcopy(value["historical_input_custody"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate preparation"):
            audit.verify_preparation(value, self.profile(PREPARATION))

    def test_exact_empty_original_reference_is_preserved(self):
        value = self.value(PREPARATION)
        empty = next(row for row in value["historical_input_custody"] if row["bytes"] == 0)
        self.assertEqual(audit.pin_tuple(empty), audit.identity(b""))
        audit.verify_preparation(value, self.profile(PREPARATION))
        empty["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "noncanonical empty"):
            audit.verify_preparation(value, self.profile(PREPARATION))

    def test_source_audit_endpoint_correspondence(self):
        value = self.value(SOURCE)
        self.assertEqual(len(audit.verify_source(value, self.profile(SOURCE))), 2)
        value["subjects"][0]["qualified_audits"][0] += "_wrong"
        with self.assertRaisesRegex(ValueError, "qualified endpoints"):
            audit.verify_source(value, self.profile(SOURCE))

    def test_publication_partition_and_index_must_match(self):
        value = self.value(PUBLICATION)
        index = self.value(self.data["publication"]["index"]["path"])
        audit.publication_index(value, index, self.data["publication"])
        value["zip_only_files"][0]["path"] = value["published_files"][0]["path"]
        with self.assertRaisesRegex(ValueError, "overlap"):
            audit.publication_index(value, index, self.data["publication"])
        value = self.value(PUBLICATION)
        index["files"][0]["bytes"] += 1
        with self.assertRaisesRegex(ValueError, "correspondence"):
            audit.publication_index(value, index, self.data["publication"])

    def tiny_archive(self, name="originals/example.json", payload=b"{}\n", symlink=False):
        output = io.BytesIO()
        info = zipfile.ZipInfo(name)
        info.create_system = 3
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = ((stat.S_IFLNK | 0o777) if symlink else (stat.S_IFREG | 0o644)) << 16
        with zipfile.ZipFile(output, "w") as archive:
            archive.writestr(info, payload)
        with zipfile.ZipFile(io.BytesIO(output.getvalue())) as archive:
            stored = archive.getinfo(name)
            blob, digest, size = audit.identity(payload)
            row = {"path": "originals/example.json", "git_blob": blob, "sha256": digest, "bytes": size,
                   "zip_member": {"original_zip_name": name, "declared_bytes": size,
                                  "compression": stored.compress_type, "crc32": f"{stored.CRC:08x}",
                                  "original_unix_mode": stored.external_attr >> 16}}
        return output.getvalue(), row

    def test_zip_member_bytes_and_unsafe_metadata_fail_closed(self):
        raw, row = self.tiny_archive()
        self.assertEqual(audit.verify_zip(raw, [row], 3), 1)
        changed = copy.deepcopy(row)
        changed["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "member bytes"):
            audit.verify_zip(raw, [changed], 3)
        raw, row = self.tiny_archive("../escape")
        with self.assertRaisesRegex(ValueError, "unsafe"):
            audit.verify_zip(raw, [row], 3)
        raw, row = self.tiny_archive(symlink=True)
        with self.assertRaisesRegex(ValueError, "symlink"):
            audit.verify_zip(raw, [row], 3)

    def test_duplicate_json_keys_fail(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            audit.parse(b'{"status":"UNINVOKED","status":"ACCEPTED"}')


if __name__ == "__main__":
    unittest.main()
