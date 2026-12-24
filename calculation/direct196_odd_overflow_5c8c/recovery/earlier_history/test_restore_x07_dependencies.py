"""Small synthetic integrity fixtures; no Lean or real acceptance is created.

The protected production verifier/parser/Lake/toolchain files are copied
byte-for-byte. Only temporary plan/archive/key fixtures use patched bindings.
"""
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile

import restore_x07_dependencies as restore

def source_root():
    explicit = os.environ.get("P196_RESTORE_TEST_SOURCE_ROOT")
    return Path(explicit) if explicit else Path(__file__).resolve().parents[4]

def zipped(entries):
    stream = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for name, raw in entries:
                archive.writestr(name, raw)
    return stream.getvalue()

class OriginalDependencyRestoreTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="original125-test-")
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.root = self.base / "repo"
        self.root.mkdir()
        self.binding = copy.deepcopy(restore.BINDING)
        self.binding.update(modules=2, files=6, already_present_sources=1, missing_source_pins=1)
        self.payloads = {}
        for name, wanted in self.binding["protected"].items():
            raw = (source_root() / name).read_bytes()
            self.assertEqual(restore.sha(raw), wanted)
            self.put(name, raw)
        self.modules = ["P196.MetadataBase", "P196.MetadataRoot"]
        for index, module in enumerate(self.modules):
            stem = "lean/" + module.replace(".", "/")
            source = (("-- Synthetic metadata fixture " + str(index) + "; no proof.\n")
                      if index == 0 else "import P196.MetadataBase\n-- Synthetic fixture only.\n").encode()
            self.payloads[stem + ".lean"] = source
            self.payloads[stem + ".olean"] = ("fixture object " + str(index)).encode()
            self.payloads[stem + ".trace"] = ("fixture trace " + str(index)).encode()
            self.put(stem + ".lean", source)
        key_root = self.base / "key-fixture"
        key_root.mkdir()
        for name, raw in self.payloads.items():
            if not name.endswith(".lean"):
                path = key_root / restore.destination_name(name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
        verifier = (self.root / "tools/verify.py").read_bytes()
        with patch.object(restore, "BINDING", self.binding):
            key_of, _ = restore.official_key_function(key_root, verifier)
            keys = {module: key_of(module) for module in self.modules}
        self.ledger = restore.encoded(keys)
        self.put(restore.LEDGER, self.ledger)
        self.ledger_sha = restore.sha(self.ledger)
        files = [{"archive": "base", "path": name, "member": name,
                  "bytes": len(raw), "sha256": restore.sha(raw)}
                 for name, raw in sorted(self.payloads.items())]
        rows = []
        for index, module in enumerate(self.modules):
            stem = "lean/" + module.replace(".", "/")
            rows.append({
                "module": module, "imports": [] if index == 0 else [self.modules[0]],
                "files": [{key: item[key] for key in ("path", "bytes", "sha256")}
                          for item in files if item["path"].startswith(stem + ".")],
                "source_sha256": restore.sha(self.payloads[stem + ".lean"]),
                "olean_sha256": restore.sha(self.payloads[stem + ".olean"]),
                "computed_kernel_key": keys[module],
                "reported_kernel_key": keys[module] if index else None,
                "selected_by_report": bool(index), "source_matches_report": True,
                "verification_status": "synthetic fixture, never accepted",
            })
        selected = next(item for item in files if item["path"].endswith("MetadataRoot.lean"))
        self.plan = {
            "schema": "p196.exact_accepted_dependency_reuse_plan.v1",
            "status": "SYNTHETIC_TEST_ONLY", "root": self.modules[1], "module_count": 2,
            "source_files_already_identical": 1, "missing_active_source_count": 1,
            "missing_active_source_pins": [{
                "module": self.modules[1], "git_blob": "a" * 40,
                **{key: selected[key] for key in ("path", "sha256", "bytes")}}],
            "source_conflicts": [], "original_acceptance": {"status": "SYNTHETIC_TEST_ONLY"},
            "archives": {"base": {}}, "archive_file_counts": {"base": 6},
            "modules": rows, "files": files, "original_native_keys": keys,
        }
        self.archive = self.base / "fixture.zip"
        self.repack()

    def put(self, relative, raw):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def bind_plan(self):
        raw = restore.encoded(self.plan)
        self.binding.update(plan_sha256=restore.sha(raw), plan_bytes=len(raw))
        self.put(self.binding["plan_path"], raw)

    def repack(self, *, replacements=None, omit=(), extra=()):
        payloads = dict(self.payloads)
        payloads.update(replacements or {})
        raw = zipped([(name, value) for name, value in payloads.items()
                      if name not in omit] + list(extra))
        self.archive.write_bytes(raw)
        self.plan["archives"]["base"] = {
            "bytes": len(raw), "sha256": restore.sha(raw),
            "git_blob_sha": hashlib.sha1(
                ("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest(),
            "commit": "fixture", "path": "fixture.zip"}
        self.bind_plan()

    def run_restore(self, report=None):
        with patch.object(restore, "BINDING", self.binding):
            return restore.restore(self.root, self.archive, self.ledger_sha,
                                   report=report, staging_parent=self.base)

    def outputs(self):
        directory = self.root / restore.OBJECT_ROOT
        if not directory.exists():
            return {}
        return {path.relative_to(self.root).as_posix(): restore.sha(path.read_bytes())
                for path in directory.rglob("*") if path.is_file() and not path.is_symlink()}

    def assert_rejected(self, message=None):
        before = self.outputs()
        with self.assertRaises(ValueError) as error:
            self.run_restore()
        if message:
            self.assertIn(message, str(error.exception))
        self.assertEqual(self.outputs(), before)

    def test_exact_restore_and_repeated_recovery_leave_inputs_unchanged(self):
        inputs = {path.relative_to(self.root).as_posix(): restore.sha(path.read_bytes())
                  for path in self.root.rglob("*") if path.is_file()}
        first = self.run_restore()
        self.assertEqual(first["status"], "EXACT_ORIGINAL_DEPENDENCIES_RESTORED")
        self.assertEqual((first["dependency_modules"], first["checked_archive_files"]), (2, 6))
        self.assertEqual((first["restored_count"], first["already_identical_count"]), (4, 0))
        self.assertEqual((first["historical_selected_by_report"],
                          first["historical_unselected_in_report"]), (1, 1))
        self.assertFalse(first["native_ledger_entries_created_or_modified"])
        self.assertFalse(first["new_proof_acceptance_claimed"])
        for name, wanted in inputs.items():
            self.assertEqual(restore.sha((self.root / name).read_bytes()), wanted)
        second = self.run_restore()
        self.assertEqual((second["restored_count"], second["already_identical_count"]), (0, 4))
        self.assertEqual(first["input_snapshot_before"], second["input_snapshot_after"])
        self.assertEqual((self.root / restore.LEDGER).read_bytes(), self.ledger)

    def test_every_selected_source_must_already_exist_and_match(self):
        name = "lean/P196/MetadataRoot.lean"
        path = self.root / name
        original = path.read_bytes()
        path.unlink()
        self.assert_rejected("missing regular")
        path.write_bytes(original + b"changed")
        self.assert_rejected("file")
        path.write_bytes(original)

    def test_original_ledger_key_is_never_created_or_overwritten(self):
        path = self.root / restore.LEDGER
        path.unlink()
        self.assert_rejected("missing regular")
        for keys in ({}, {**self.plan["original_native_keys"], self.modules[0]: "0" * 64}):
            with self.subTest(keys=keys):
                raw = restore.encoded(keys)
                path.write_bytes(raw)
                self.ledger_sha = restore.sha(raw)
                self.assert_rejected("missing/conflicting original ledger key")
                self.assertEqual(path.read_bytes(), raw)

    def test_protected_toolchain_verifier_and_plan_are_pinned(self):
        for name in ("tools/verify.py", "lean/lean-toolchain", self.binding["plan_path"]):
            with self.subTest(name=name):
                path = self.root / name
                raw = path.read_bytes()
                path.write_bytes(raw + b"changed")
                self.assert_rejected()
                path.write_bytes(raw)
        path = self.root / restore.LEDGER
        path.write_bytes(self.ledger + b" ")
        self.assert_rejected("pinned input digest")

    def test_archive_digest_missing_duplicate_and_corrupt_members_fail(self):
        original = self.archive.read_bytes()
        self.archive.write_bytes(original + b"changed")
        self.assert_rejected("oversized original archive")
        self.archive.write_bytes(original)
        trace = "lean/P196/MetadataBase.trace"
        self.repack(omit=[trace])
        self.assert_rejected("missing required archive member")
        self.repack(extra=[(trace, self.payloads[trace])])
        self.assert_rejected("duplicate ZIP member")
        self.repack(replacements={trace: b"changed trace"})
        self.assert_rejected("member")

    def test_repinned_payload_without_original_native_key_fails(self):
        name = "lean/P196/MetadataBase.olean"
        self.payloads[name] = b"new synthetic object, unaccepted"
        for item in self.plan["files"]:
            if item["path"] == name:
                item.update(bytes=len(self.payloads[name]), sha256=restore.sha(self.payloads[name]))
        row = self.plan["modules"][0]
        row["olean_sha256"] = restore.sha(self.payloads[name])
        for item in row["files"]:
            if item["path"] == name:
                item.update(bytes=len(self.payloads[name]), sha256=restore.sha(self.payloads[name]))
        self.repack()
        self.assert_rejected("staged bytes/original/current native key mismatch")

    def test_existing_different_object_fails_before_any_other_write(self):
        name = restore.destination_name("lean/P196/MetadataBase.olean")
        self.put(name, b"unrelated cached object")
        self.assert_rejected()
        self.assertEqual((self.root / name).read_bytes(), b"unrelated cached object")
        self.assertEqual(len(self.outputs()), 1)

    def test_symlink_destination_is_rejected(self):
        external = self.base / "outside"
        external.mkdir()
        parent = self.root / restore.OBJECT_ROOT
        parent.mkdir(parents=True)
        (parent / "P196").symlink_to(external, target_is_directory=True)
        self.assert_rejected("symlink component")
        self.assertEqual(list(external.iterdir()), [])

    def test_source_change_after_staging_blocks_all_installation(self):
        original_stage = restore.stage_archive
        name = "lean/P196/MetadataRoot.lean"
        def staged_then_changed(*args, **kwargs):
            result = original_stage(*args, **kwargs)
            (self.root / name).write_bytes(self.payloads[name] + b"changed")
            return result
        with patch.object(restore, "stage_archive", staged_then_changed):
            self.assert_rejected()
        self.assertEqual(self.outputs(), {})

    def test_raw_blob_download_is_bounded_without_network(self):
        class Response(io.BytesIO):
            headers = {}
        class Opener:
            def __init__(self, raw):
                self.raw = raw
            def open(self, request, timeout):
                return Response(self.raw)
        cache = self.base / "download"
        raw = self.archive.read_bytes() + b"oversized"
        with patch.object(restore, "BINDING", self.binding), patch.object(
                restore.urllib.request, "build_opener", return_value=Opener(raw)):
            with self.assertRaisesRegex(ValueError, "download byte bound exceeded"):
                restore.download_original(self.plan, cache)
        self.assertEqual(list(cache.iterdir()), [])

if __name__ == "__main__":
    unittest.main()
