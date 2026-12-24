#!/usr/bin/env python3
"""Bounded file/provenance fixtures only; no Lean, replay, or production cache writes."""
import copy
import importlib.util
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path.cwd()
spec = importlib.util.spec_from_file_location("ports_intake_under_test",
    Path(__file__).with_name("ports_cache.py"))
ports = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ports)
Error = ports.U["IntakeError"]


def fake_members():
    result = {}
    for module in ports.PINS["original_module_keys"]:
        result[ports.source_path(module)] = ("fixture source " + module).encode()
        for suffix in ports.SUFFIXES:
            name = ports.object_stem(module) + suffix
            result[name] = ("fixture output " + name).encode()
    return result


def archive_manifest(members):
    return {"source_commit": ports.PINS["source_commit"],
            "files": [{"path": name, "bytes": len(raw), "sha256": ports.digest(raw)}
                      for name, raw in members.items()]}


def archive(members, extra=None, symlink=None, include_manifest=True, manifest=None):
    out = io.BytesIO()
    entries = dict(members)
    if include_manifest:
        metadata = archive_manifest(members) if manifest is None else manifest
        entries["manifest.json"] = ports.json_bytes(metadata)
    with tarfile.open(fileobj=out, mode="w:gz") as tf:
        for name, raw in entries.items():
            info = tarfile.TarInfo(name)
            info.size = len(raw)
            if name == symlink:
                info.type = tarfile.SYMTYPE
                info.linkname = "/tmp/not-an-accepted-object"
                info.size = 0
            tf.addfile(info, io.BytesIO(raw) if info.isfile() else None)
        if extra is not None:
            info = tarfile.TarInfo(extra)
            info.size = 1
            tf.addfile(info, io.BytesIO(b"x"))
    return out.getvalue()

def put(root, name, raw):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


class TarFixtures(unittest.TestCase):
    def test_exact_twelve_data_with_manifest(self):
        files = fake_members()
        self.assertEqual(ports.read_archive(archive(files)), files)

    def test_missing_member_rejected(self):
        files = fake_members()
        files.pop(next(iter(files)))
        with self.assertRaises(Error):
            ports.read_archive(archive(files))

    def test_extra_member_rejected(self):
        with self.assertRaises(Error):
            ports.read_archive(archive(fake_members(), extra="unexpected.json"))

    def test_duplicate_member_rejected(self):
        files = fake_members()
        with self.assertRaises(Error):
            ports.read_archive(archive(files, extra=next(iter(files))))

    def test_symbolic_link_rejected(self):
        files = fake_members()
        for name in (next(iter(files)), "manifest.json"):
            with self.subTest(name=name), self.assertRaises(Error):
                ports.read_archive(archive(files, symlink=name))

    def test_missing_manifest_rejected(self):
        with self.assertRaises(Error):
            ports.read_archive(archive(fake_members(), include_manifest=False))

    def test_wrong_manifest_source_rejected(self):
        files = fake_members()
        meta = archive_manifest(files)
        meta["source_commit"] = "0" * 40
        with self.assertRaises(Error):
            ports.read_archive(archive(files, manifest=meta))

    def test_manifest_inventory_rejected(self):
        files = fake_members()
        for fault in ("missing", "duplicate", "unknown", "schema"):
            meta = archive_manifest(files)
            if fault == "missing":
                meta["files"].pop()
            elif fault == "duplicate":
                meta["files"][-1] = copy.deepcopy(meta["files"][0])
            elif fault == "unknown":
                meta["files"][0]["path"] = "unexpected.json"
            else:
                meta["unexpected"] = True
            with self.subTest(fault=fault), self.assertRaises(Error):
                ports.read_archive(archive(files, manifest=meta))

    def test_manifest_member_bytes_rejected(self):
        files = fake_members()
        for fault in ("bytes", "sha256"):
            meta = archive_manifest(files)
            if fault == "bytes":
                meta["files"][0]["bytes"] += 1
            else:
                meta["files"][0]["sha256"] = "0" * 64
            with self.subTest(fault=fault), self.assertRaises(Error):
                ports.read_archive(archive(files, manifest=meta))


class InstallationFixtures(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.old = {"P196.Fixture.UnrelatedAccepted": "a" * 64}
        put(self.repo, ports.LEDGER, ports.json_bytes(self.old))
        self.bundle = {"members": fake_members()}

    def test_selective_six_outputs_and_two_pairs(self):
        plan = ports.installation_plan(self.repo, self.bundle)
        result = ports.install_selected(self.repo, self.bundle, plan)
        current = ports.json_data((self.repo / ports.LEDGER).read_bytes())
        self.assertEqual(current, {**self.old, **ports.PINS["accepted_module_keys"]})
        self.assertEqual(len(result["outputs"]), 6)
        self.assertEqual(result["unrelated_entries_preserved"], 1)
        self.assertFalse(result["archived_ledger_available"])
        for module in ports.PINS["modules"]:
            self.assertFalse((self.repo / ports.source_path(module)).exists())
        unused = "P196.W20ScalarT240.OuterJoint53Bits"
        self.assertFalse((self.repo / (ports.object_stem(unused) + ".olean")).exists())

    def test_second_install_preserves_identical_ledger_bytes(self):
        first = ports.installation_plan(self.repo, self.bundle)
        ports.install_selected(self.repo, self.bundle, first)
        before = (self.repo / ports.LEDGER).read_bytes()
        second = ports.installation_plan(self.repo, self.bundle)
        result = ports.install_selected(self.repo, self.bundle, second)
        self.assertEqual((self.repo / ports.LEDGER).read_bytes(), before)
        self.assertEqual(result["ledger_action"], "unchanged")

    def test_conflicting_key_rejected(self):
        self.old[ports.PINS["modules"][0]] = "b" * 64
        put(self.repo, ports.LEDGER, ports.json_bytes(self.old))
        with self.assertRaises(Error):
            ports.installation_plan(self.repo, self.bundle)

    def test_conflicting_output_rejected(self):
        path = ports.object_stem(ports.PINS["modules"][0]) + ".olean"
        put(self.repo, path, b"wrong")
        with self.assertRaises(Error):
            ports.installation_plan(self.repo, self.bundle)

    def test_ledger_race_rejected_before_writes(self):
        plan = ports.installation_plan(self.repo, self.bundle)
        put(self.repo, ports.LEDGER, ports.json_bytes({**self.old, "P196.Other": "c" * 64}))
        with self.assertRaises(Error):
            ports.install_selected(self.repo, self.bundle, plan)
        self.assertFalse((self.repo / (ports.object_stem(ports.PINS["modules"][0]) + ".olean")).exists())

    def test_output_race_rejected(self):
        plan = ports.installation_plan(self.repo, self.bundle)
        path = ports.object_stem(ports.PINS["modules"][0]) + ".olean"
        put(self.repo, path, b"raced")
        before = (self.repo / ports.LEDGER).read_bytes()
        with self.assertRaises(Error):
            ports.install_selected(self.repo, self.bundle, plan)
        self.assertEqual((self.repo / ports.LEDGER).read_bytes(), before)

    def test_target_symlink_rejected(self):
        path = self.repo / (ports.object_stem(ports.PINS["modules"][0]) + ".olean")
        path.parent.mkdir(parents=True, exist_ok=True)
        other = self.repo / "other"
        other.write_bytes(b"unchanged")
        path.symlink_to(other)
        with self.assertRaises((Error, OSError)):
            ports.installation_plan(self.repo, self.bundle)
        self.assertEqual(other.read_bytes(), b"unchanged")


class MetadataFixtures(unittest.TestCase):
    def records(self):
        run = {"id": ports.PINS["run_id"], "run_attempt": 1,
               "head_sha": ports.PINS["source_commit"],
               "status": "completed", "conclusion": "failure"}
        steps = [{"number": int(n), "name": name, "status": "completed", "conclusion": "success"}
                 for n, name in ports.PINS["original_mathematical_steps"].items()]
        failed = ports.PINS["original_failed_maintenance_step"]
        steps.append({**failed, "status": "completed", "conclusion": "failure"})
        job = {"id": ports.PINS["job_id"], "run_id": ports.PINS["run_id"],
               "run_attempt": 1, "head_sha": ports.PINS["source_commit"],
               "status": "completed", "conclusion": "failure", "steps": steps}
        return run, job

    def invoke(self, run, job):
        with patch.object(ports, "api", side_effect=[run, job]):
            return ports.original_run()

    def test_math_success_later_failure_preserved(self):
        result = self.invoke(*self.records())
        self.assertEqual(result["conclusion"], "failure")
        self.assertEqual(result["mathematical_stages"], "success")
        self.assertEqual(result["later_maintenance"], "failure")

    def test_wrong_source_rejected(self):
        run, job = self.records()
        run["head_sha"] = "0" * 40
        with self.assertRaises(Error):
            self.invoke(run, job)

    def test_failed_mathematics_rejected(self):
        run, job = self.records()
        job["steps"][0]["conclusion"] = "failure"
        with self.assertRaises(Error):
            self.invoke(run, job)

    def test_wrong_job_rejected(self):
        run, job = self.records()
        job["id"] += 1
        with self.assertRaises(Error):
            self.invoke(run, job)


class RetainedEvidenceFixtures(unittest.TestCase):
    def test_original_archive_receipt_and_keys(self):
        reader = ports.U["GitReader"](ROOT)
        # Only the fresh HTTP read is isolated; all immutable original bytes,
        # policy, source, object and trace checks run without modification.
        with patch.object(ports, "original_run", return_value={"fixture": "network-not-called"}):
            bundle = ports.authenticate(reader, ROOT)
        self.assertEqual(len(bundle["members"]), 12)
        for module, key in ports.PINS["accepted_module_keys"].items():
            self.assertEqual(bundle["objects"][module]["accepted_key"], key)

    def test_tampered_original_receipt_rejected(self):
        original = ports.U["GitReader"](ROOT)
        class Reader:
            def read(self, ref, path, optional=False):
                raw = original.read(ref, path, optional=optional)
                if path == ports.PINS["report_root"] + "/verification.json":
                    return raw + b" "
                return raw
        with patch.object(ports, "original_run", side_effect=AssertionError("HTTP must not run")):
            with self.assertRaises(Error):
                ports.authenticate(Reader(), ROOT)

    def test_pinned_log_resource_upper_bounds(self):
        gate_root = str(Path(__file__).resolve().parents[1].relative_to(ROOT.resolve()))
        reader = ports.U["GitReader"](ROOT)
        actual = ports.resource_bounds(ROOT, reader, {"gate_root": gate_root})
        self.assertGreater(actual["canonical_window_seconds"], 0)
        self.assertLess(actual["canonical_window_seconds"], 15)
        self.assertEqual(ports.PINS["resource"]["compile_replay_upper_seconds"],
                         {ports.PINS["modules"][0]: 32, ports.PINS["modules"][1]: 17})


if __name__ == "__main__":
    unittest.main(verbosity=2)
