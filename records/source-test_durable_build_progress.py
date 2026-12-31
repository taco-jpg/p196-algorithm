#!/usr/bin/env python3
"""Owned synthetic transport fixtures; no network, Git, Lean or real Root DATA."""
from __future__ import annotations
import argparse
import copy
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock
import zlib

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("owned_durable_progress", HERE / "durable_build_progress.py")
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)


def fixture(directory, native_status="failed"):
    directory = Path(directory)
    inputs = directory / "inputs"
    inputs.mkdir()
    policy = copy.deepcopy(D.STRONG_POLICY)
    provider = {
        "GITHUB_REPOSITORY": "taco-jpg/p196-algorithm", "GITHUB_RUN_ID": "123456789",
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "3" * 40, "GITHUB_JOB": "native",
        "GITHUB_EVENT_NAME": "push", "GITHUB_WORKFLOW": "Owned transport fixture",
        "P196_CANDIDATE_COMMIT": D.CANDIDATE["commit"], "P196_CANDIDATE_TREE": D.CANDIDATE["tree"],
        "P196_CONTROL_COMMIT": "4" * 40, "P196_CONTROL_TREE": "5" * 40,
        "P196_MAIN_BEFORE_COMMIT": "6" * 40, "P196_MAIN_BEFORE_TREE": "7" * 40,
    }
    controls = {name: D.read_file(HERE / name, 2 * 1024 * 1024) for name in sorted(D.CONTROL_NAMES)}
    control_pins = {name: {k: D.identity(raw)[k] for k in ("bytes", "sha256")}
                    for name, raw in controls.items()}
    execution = {"mode": "fresh-project-cache", "cache_restore_allowed": False,
                 "cache_fallback_allowed": False, "fresh_official_replays_required": 7492,
                 "accepted_unchanged_count_required": 0}
    wire = D.canonical({
        "schema": "p196.full.lossless-complete-binding.v1",
        "binding_metadata": {"candidate_commit": D.CANDIDATE["commit"], "candidate_tree": D.CANDIDATE["tree"],
                             "control_files": control_pins, "runtime_contract": {"compiler_policy": policy},
                             "compiler_policy_execution": execution},
        "source_metadata": {"counts": {"active_modules": 7492}},
        "owned_fixture_only": True,
    })
    binding = D.identity(wire)
    authority = D.canonical({
        "schema": "p196.full-fresh.main-execution-authorization.v1",
        "status": "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT",
        "executor": "879", "binding": binding, "candidate": D.CANDIDATE,
        "compiler_policy": policy, "cache_restore_allowed": False,
        "cache_fallback_allowed": False, "native_acceptance": False,
        "owned_fixture_only": True,
    })
    source = {"binding_sha256": binding["sha256"], "candidate_commit": D.CANDIDATE["commit"],
              "candidate_tree": D.CANDIDATE["tree"], "tracked_fingerprint_sha256": "8" * 64,
              "mathematical_fingerprint_sha256": "9" * 64,
              "cache_epoch": "compiler_j1_stack65536_asyncfalse_warningerror_fresh_v1"}
    runtime_key = {"compiler_policy": policy, "toolchain": "leanprover/lean4:v4.19.0",
                   "owned_fixture_only": True}
    runtime_binding = {"schema_version": 2, "compiler_policy": policy, "owned_fixture_only": True}
    cache = {
        "build/lib/lean/P196/OwnedFixture.olean": b"This is owned test data, not an actual Lean object.\0\n",
        "build/bin/owned-helper": b"Owned inert executable-mode fixture.\n",
        D.RUNTIME: D.canonical(runtime_binding),
        D.LEDGER: D.canonical({"owned_fixture_only": True, "prior_credit": "must never be inherited"}),
    }
    modes = {name: "0o644" for name in cache}
    modes["build/bin/owned-helper"] = "0o755"
    directories = ["build", "build/bin", "build/empty", "build/lib", "build/lib/lean", "build/lib/lean/P196"]
    census = {"files": {name: {**{k: D.identity(raw)[k] for k in ("bytes", "sha256")}, "mode": modes[name]}
                        for name, raw in sorted(cache.items())}, "directories": directories}
    marker = D.canonical({
        "schema_version": 1, "source": source, "runtime": runtime_key, "contents": census,
        "native_acceptance": "not-asserted; inspect original full report and final receipt",
    })
    cache[D.MARKER], modes[D.MARKER] = marker, "0o644"
    native = {"phase": "canonical-verification", "status": native_status,
              "returncode": 0 if native_status == "passed" else 1,
              "finished_at": "2026-01-01T01:00:00+00:00", "timeout_seconds": 18480,
              "run": provider, "owned_fixture_only": True}
    annex = {name: D.canonical({"owned_fixture_only": True}) for name in D.EVIDENCE_REQUIRED}
    annex.update({
        "source-before.json": D.canonical({"cache_source": source, "runtime": runtime_key,
                                           "provider_context": provider, "owned_fixture_only": True}),
        "runtime/runtime-preparation.json": D.canonical({
            "status": "tools-prepared", "compiler_policy": policy,
            "replay_cache": {"expected": runtime_binding}, "owned_fixture_only": True}),
        "canonical-verification.json": D.canonical(native),
        "cache-save-guard.json": D.canonical({
            "status": "source-bound-progress-preserved", "native_acceptance": "not-asserted",
            "marker": {k: D.identity(marker)[k] for k in ("bytes", "sha256")}, "owned_fixture_only": True}),
        "durable-progress-tests.json": D.canonical({
            "schema": D.SCHEMA + ".owned-tests.v1", "status": "PASS", "failed": 0,
            "expected": 32, "run": 32, "exact_case_domain": True,
            "network_requests": 0, "original_artifact_requests": 0, "native_execution": False,
            "cases": [{"name": name, "status": "PASS"} for name in sorted(dir(OwnedTransportCases))
                      if name.startswith("test")],
            "native_acceptance": False, "owned_fixture_only": True}),
        "final-binding.json": wire, "compiler-policy-authorization.json": authority,
    })
    all_raw = {"cache/" + name: raw for name, raw in cache.items()}
    all_raw.update({"evidence/" + name: raw for name, raw in annex.items()})
    all_raw.update({"controls/" + name: raw for name, raw in controls.items()})
    sources, stats, entries = {}, {}, []
    for name, raw in sorted(all_raw.items()):
        path = inputs / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        mode = modes[name[6:]] if name.startswith("cache/") else "0o644"
        path.chmod(int(mode, 8))
        sources[name], stats[name] = path, D.stable(path.lstat())
        entries.append({"path": name, "bytes": len(raw),
                        "sha256": hashlib.sha256(raw).hexdigest(), "mode": mode})
    manifest = {
        "schema": D.SCHEMA + ".manifest.v1", "status": "BUILD_PROGRESS_ONLY",
        "producer": provider, "candidate": D.CANDIDATE, "binding": binding,
        "native_controls": control_pins, "compiler_policy": policy, "runtime_key": runtime_key,
        "cache_source": source, "cache_census": census,
        "directory_modes": {name: "0o755" for name in directories},
        "entries": entries, "limits": D.LIMITS, "fresh_replays_required": 7492,
        "accepted_unchanged_required": 0, "literal_audits_required": 5,
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    return {"directory": directory, "sources": sources, "stats": stats, "manifest": manifest,
            "authority": D.identity(authority), "owned_fixture_only": True}


def admission(f, index, raw_index):
    fake_pin = D.identity(b"owned synthetic observation, no real Root grant\n")
    m = f["manifest"]
    return {
        "schema": D.SCHEMA + ".Root-DATA.v1", "status": "ROOT_ACCEPTED_COMPLETE_BUILD_TRANSPORT_ONLY",
        "executor": "879", "snapshot_index": D.identity(raw_index), "snapshot_manifest": index["manifest"],
        "producer": index["producer"], "candidate": index["candidate"], "binding": index["binding"],
        "complete_archive_and_part_custody": True, "complete_member_census": True,
        "inherited_replay_acceptance": False, "native_acceptance": False,
        "native_input_admission": "SEPARATE_TYPED_CONSUMER_REQUIRED",
        "source_adoption": fake_pin, "actual_custody": fake_pin, "producer_terminal": fake_pin,
        "producer_authority": f["authority"], "native_controls": m["native_controls"],
        "artifact": {"id": 123, "name": "p196-strong-build-progress-" + index["producer"]["GITHUB_RUN_ID"] + "-1",
                     "run_id": int(index["producer"]["GITHUB_RUN_ID"]), "attempt": 1,
                     "archive": {"bytes": 1, "sha256": "a" * 64}, "file_count": len(index["parts"]) + 1},
        "compiler_policy": m["compiler_policy"], "runtime_key": m["runtime_key"],
        "cache_source": m["cache_source"], "owned_fixture_only": True,
    }


def seal(f, name="archive"):
    output = f["directory"] / name
    index, raw = D.archive_write(output, f["manifest"], f["sources"], f["stats"])
    D.write_new(output / "build-progress.index.json", raw)
    data_raw = D.canonical(admission(f, index, raw))
    return output, data_raw, D.identity(data_raw)


def alter_member(f, path, raw):
    p = f["sources"][path]
    p.write_bytes(raw)
    f["stats"][path] = D.stable(p.lstat())
    for entry in f["manifest"]["entries"]:
        if entry["path"] == path:
            entry.update(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())
            return
    raise AssertionError(path)


def replace_stream(f, archive, transform):
    index_path = archive / "build-progress.index.json"
    index = D.parse(index_path.read_bytes())
    old = b"".join((archive / part["name"]).read_bytes() for part in index["parts"])
    raw = transform(old)
    for part in index["parts"]:
        (archive / part["name"]).unlink()
    parts = []
    for i, start in enumerate(range(0, len(raw), D.PART_BYTES)):
        block = raw[start:start+D.PART_BYTES]
        name = "build-progress.part-%04d.bin" % i
        (archive / name).write_bytes(block)
        parts.append({"name": name, **D.identity(block)})
    index["parts"] = parts
    index["compressed"] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    raw_index = D.canonical(index)
    index_path.write_bytes(raw_index)
    data = D.canonical(admission(f, index, raw_index))
    return data, D.identity(data)


class OwnedTransportCases(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-owned-durable-")
        self.base = Path(self.temp.name)
        (self.base / "workspace").mkdir()
        self.env = mock.patch.dict(os.environ, {"RUNNER_TEMP": str(self.base),
                                                "GITHUB_WORKSPACE": str(self.base / "workspace")})
        self.env.start()

    def tearDown(self):
        self.env.stop()
        self.temp.cleanup()

    def source(self, status="failed"):
        return fixture(self.base, status)

    def rejects(self, call):
        with self.assertRaises((ValueError, OSError, zlib.error, EOFError)):
            call()

    def test01_complete_private_roundtrip(self):
        f = self.source()
        archive, raw, expected = seal(f)
        out = self.base / "restored"
        receipt = D.archive_read(archive, raw, expected, out)
        self.assertEqual(receipt["member_count"], len(f["manifest"]["entries"]))
        self.assertFalse(receipt["native_acceptance"])
        self.assertEqual(receipt["native_input_admission"], "SEPARATE_TYPED_CONSUMER_REQUIRED")
        for entry in f["manifest"]["entries"]:
            rel = entry["path"]
            dest = out / "build-progress" / rel[6:] if rel.startswith("cache/build/") else out / "preserved" / rel
            self.assertEqual(dest.read_bytes(), f["sources"][rel].read_bytes())
            self.assertEqual(oct(dest.stat().st_mode & 0o777), entry["mode"])
        self.assertFalse((out / "build-progress" / D.LEDGER).exists())
        self.assertTrue((out / "preserved/cache" / D.LEDGER).is_file())

    def test02_exact_eight_mib_part_boundary(self):
        out = self.base / "parts"
        out.mkdir()
        writer = D.PartWriter(out)
        raw = b"p" * D.PART_BYTES + b"q"
        writer.write(raw)
        result = writer.finish()
        self.assertEqual([x["bytes"] for x in result["parts"]], [8388608, 1])
        self.assertEqual(result["sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(b"".join((out / x["name"]).read_bytes() for x in result["parts"]), raw)

    def test03_corrupt_part_is_rejected(self):
        f = self.source()
        a, raw, expected = seal(f)
        path = a / "build-progress.part-0000.bin"
        data = bytearray(path.read_bytes())
        data[len(data)//2] ^= 1
        path.write_bytes(data)
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test04_missing_part_is_rejected(self):
        f = self.source()
        a, raw, expected = seal(f)
        (a / "build-progress.part-0000.bin").unlink()
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test05_extra_file_is_rejected(self):
        f = self.source()
        a, raw, expected = seal(f)
        (a / "extra.bin").write_bytes(b"owned")
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test06_truncated_single_gzip_is_rejected(self):
        f = self.source()
        a, _, _ = seal(f)
        raw, expected = replace_stream(f, a, lambda data: data[:-7])
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test07_concatenated_empty_member_is_rejected(self):
        f = self.source()
        a, _, _ = seal(f)
        raw, expected = replace_stream(f, a, lambda data: data + gzip.compress(b"", mtime=0))
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test08_crc_corruption_with_rebound_part_is_rejected(self):
        f = self.source()
        a, _, _ = seal(f)
        def change(data):
            out = bytearray(data)
            out[-8] ^= 1
            return bytes(out)
        raw, expected = replace_stream(f, a, change)
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test09_duplicate_json_key_is_rejected(self):
        self.rejects(lambda: D.parse(b'{"bytes":1,"bytes":2}'))

    def test10_path_traversal_is_rejected(self):
        f = self.source()
        f["manifest"]["entries"][0]["path"] = "../owned"
        self.rejects(lambda: D.validate_manifest(f["manifest"]))
        for name in ("/absolute", "a//b", "a/./b", "a\\b", "a\nb"):
            self.rejects(lambda name=name: D.safe_path(name))

    def test11_symlink_source_is_rejected(self):
        f = self.source()
        path = f["sources"]["cache/build/bin/owned-helper"]
        original = self.base / "elsewhere"
        original.write_bytes(path.read_bytes())
        path.unlink()
        path.symlink_to(original)
        self.rejects(lambda: seal(f))

    def test12_symlink_directory_is_rejected(self):
        real = self.base / "real"
        real.mkdir()
        (real / "input").write_bytes(b"owned")
        link = self.base / "link"
        link.symlink_to(real, target_is_directory=True)
        self.rejects(lambda: D.read_file(link / "input", 100))

    def test13_changed_source_is_rejected(self):
        f = self.source()
        f["sources"]["cache/build/bin/owned-helper"].write_bytes(b"changed")
        self.rejects(lambda: seal(f))

    def test14_changed_source_mode_is_rejected(self):
        f = self.source()
        f["sources"]["cache/build/bin/owned-helper"].chmod(0o644)
        self.rejects(lambda: seal(f))

    def test15_wrong_root_data_pin_is_rejected(self):
        f = self.source()
        a, raw, expected = seal(f)
        expected = dict(expected, sha256="0" * 64)
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test16_wrong_root_data_producer_is_rejected(self):
        f = self.source()
        a, raw, _ = seal(f)
        data = D.parse(raw)
        data["producer"] = dict(data["producer"], GITHUB_RUN_ID="123")
        raw = D.canonical(data)
        self.rejects(lambda: D.archive_read(a, raw, D.identity(raw)))

    def test17_wrong_runtime_data_is_rejected(self):
        f = self.source()
        a, raw, _ = seal(f)
        data = D.parse(raw)
        data["runtime_key"] = {"owned_fixture_only": "different"}
        raw = D.canonical(data)
        self.rejects(lambda: D.archive_read(a, raw, D.identity(raw)))

    def test18_missing_root_source_adoption_is_rejected(self):
        f = self.source()
        a, raw, _ = seal(f)
        data = D.parse(raw)
        del data["source_adoption"]
        raw = D.canonical(data)
        self.rejects(lambda: D.archive_read(a, raw, D.identity(raw)))

    def test19_omitted_census_file_is_rejected(self):
        f = self.source()
        del f["manifest"]["cache_census"]["files"][D.LEDGER]
        self.rejects(lambda: D.validate_manifest(f["manifest"]))

    def test20_missing_marker_is_rejected(self):
        f = self.source()
        f["manifest"]["entries"] = [x for x in f["manifest"]["entries"] if x["path"] != "cache/" + D.MARKER]
        self.rejects(lambda: D.validate_manifest(f["manifest"]))

    def test21_changed_control_member_is_rejected(self):
        f = self.source()
        alter_member(f, "controls/prepare_runtime.py", b"changed owned control")
        self.rejects(lambda: seal(f))

    def test22_changed_binding_member_is_rejected(self):
        f = self.source()
        alter_member(f, "evidence/final-binding.json", b"{}")
        self.rejects(lambda: seal(f))

    def test23_weaker_compiler_policy_is_rejected(self):
        f = self.source()
        f["manifest"] = copy.deepcopy(f["manifest"])
        f["manifest"]["compiler_policy"]["compiler_argv_prefix"] = ["-j1"]
        self.rejects(lambda: D.validate_manifest(f["manifest"]))

    def test24_native_acceptance_claim_is_rejected(self):
        f = self.source()
        f["manifest"]["native_acceptance"] = True
        self.rejects(lambda: D.validate_manifest(f["manifest"]))

    def test25_compressed_overflow_is_rejected(self):
        out = self.base / "overflow"
        out.mkdir()
        with mock.patch.object(D, "MAX_COMPRESSED", 15):
            writer = D.PartWriter(out)
            self.rejects(lambda: writer.write(b"0123456789abcdef"))
        self.assertEqual(list(out.iterdir()), [])

    def test26_file_directory_collision_is_rejected(self):
        f = self.source()
        path = "build/bin/owned-helper"
        f["manifest"]["cache_census"]["directories"] = sorted(f["manifest"]["cache_census"]["directories"] + [path])
        f["manifest"]["directory_modes"][path] = "0o755"
        self.rejects(lambda: D.validate_manifest(f["manifest"]))

    def test27_empty_directories_and_modes_survive(self):
        f = self.source()
        f["manifest"]["directory_modes"]["build/empty"] = "0o700"
        a, raw, expected = seal(f)
        out = self.base / "restored"
        D.archive_read(a, raw, expected, out)
        empty = out / "build-progress/build/empty"
        self.assertEqual(list(empty.iterdir()), [])
        self.assertEqual(oct(empty.stat().st_mode & 0o777), "0o700")

    def test28_existing_restore_destination_is_rejected(self):
        f = self.source()
        a, raw, expected = seal(f)
        out = self.base / "occupied"
        out.mkdir()
        sentinel = out / "original"
        sentinel.write_bytes(b"preserve")
        self.rejects(lambda: D.archive_read(a, raw, expected, out))
        self.assertEqual(sentinel.read_bytes(), b"preserve")

    def test29_candidate_workspace_restore_is_rejected(self):
        f = self.source()
        a, raw, expected = seal(f)
        out = self.base / "workspace" / "forbidden"
        self.rejects(lambda: D.archive_read(a, raw, expected, out))
        self.assertFalse(out.exists())

    def test30_wrong_marker_provenance_is_rejected(self):
        f = self.source()
        path = "evidence/cache-save-guard.json"
        value = D.parse(f["sources"][path].read_bytes())
        value["marker"]["sha256"] = "0" * 64
        alter_member(f, path, D.canonical(value))
        a, raw, expected = seal(f)
        self.rejects(lambda: D.archive_read(a, raw, expected))

    def test31_successful_phase_still_grants_no_native_credit(self):
        f = self.source("passed")
        a, raw, expected = seal(f)
        result = D.archive_read(a, raw, expected)
        self.assertEqual(result["fresh_replays_required"], 7492)
        self.assertEqual(result["literal_audits_required"], 5)
        self.assertFalse(result["inherited_replay_acceptance"])
        self.assertFalse(result["native_acceptance"])

    def test32_cache_hit_environment_does_not_replace_typed_data(self):
        f = self.source()
        a, raw, _ = seal(f)
        data = D.parse(raw)
        data["schema"] = "untyped-old-cache-hit"
        raw = D.canonical(data)
        with mock.patch.dict(os.environ, {"P196_RESTORED_CACHE_HIT": "true",
                                         "P196_RESTORED_CACHE_KEY": "owned-fake-key"}):
            self.rejects(lambda: D.archive_read(a, raw, D.identity(raw)))


class RecordingResult(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.records = []

    def addSuccess(self, test):
        super().addSuccess(test)
        self.records.append({"name": test._testMethodName, "status": "PASS"})

    def addFailure(self, test, error):
        super().addFailure(test, error)
        self.records.append({"name": test._testMethodName, "status": "FAIL"})

    def addError(self, test, error):
        super().addError(test, error)
        self.records.append({"name": test._testMethodName, "status": "ERROR"})

    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self.records.append({"name": test._testMethodName, "status": "SKIP"})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    expected = sorted(name for name in dir(OwnedTransportCases) if name.startswith("test"))
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(OwnedTransportCases)
    result = unittest.TextTestRunner(verbosity=2, resultclass=RecordingResult).run(suite)
    names = sorted(x["name"] for x in result.records)
    passed = result.wasSuccessful() and not result.skipped and names == expected and len(expected) == 32
    record = {
        "schema": D.SCHEMA + ".owned-tests.v1", "status": "PASS" if passed else "FAIL",
        "expected": 32, "run": result.testsRun, "failed": len(result.failures) + len(result.errors) + len(result.skipped),
        "cases": result.records, "exact_case_domain": names == expected,
        "network_requests": 0, "original_artifact_requests": 0, "native_execution": False,
        "native_acceptance": False,
    }
    args.evidence.mkdir(parents=True, exist_ok=True)
    D.write_new(args.evidence / "durable-progress-tests.json", D.canonical(record))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
