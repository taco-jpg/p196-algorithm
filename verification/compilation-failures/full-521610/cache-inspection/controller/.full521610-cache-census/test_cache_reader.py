#!/usr/bin/env python3
"""32 finite synthetic tests; no network, cache restore or native program invocation."""
import base64
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import time
import unittest
from unittest import mock
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("cache_reader", HERE / "cache_reader.py")
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
L = A.load_local("cache_census.py")

def clone(value):
    return json.loads(json.dumps(value))

def context():
    env = {"GITHUB_REPOSITORY": A.FIXED["repository"], "GITHUB_ACTIONS": "true",
           "GITHUB_EVENT_NAME": "push", "GITHUB_REF": A.FIXED["ref"],
           "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "999999", "GITHUB_SHA": "a" * 40}
    event = {"ref": env["GITHUB_REF"], "after": env["GITHUB_SHA"],
             "before": A.FIXED["expected_parent"], "created": False, "forced": False, "deleted": False}
    return env, event

def approvals():
    manifest = A.identity(b"synthetic manifest")
    pins = {k: A.identity(k.encode()) for k in ("source", "input", "authority", "lease", "lease_original")}
    subject = A.fixed_subject(manifest, pins["source"])
    docs = {
        "source": {"schema": A.SCHEMA + ".source-approval.v1", "status": "APPROVED_SOURCE_ONLY",
                   "issuer_agent": 301, "actual_complete_source_read": True,
                   "subject": {"source_manifest": manifest, "scope": A.SCOPE}},
        "input": {"schema": A.SCHEMA + ".input-approval.v1", "status": "APPROVED_EXACT_CACHE_CENSUS_INPUT",
                  "issuer_agent": 301, "subject": subject, "github_actor_id": "128518157",
                  "safe_to_publish_selected_cache_metadata": True,
                  "retained_originals": A.FIXED["retained_original_files"]},
        "authority": {"schema": A.SCHEMA + ".authority.v1", "status": "AUTHORIZED_SINGLE_ATTEMPT",
                      "issuer_agent": 301, "transport_fence": 20, "source_approval": pins["source"],
                      "input_approval": pins["input"], "lease": pins["lease"], "original_lease": pins["lease_original"],
                      "subject": subject, "max_runs": 1, "max_attempt": 1, "transport_task": "synthetic",
                      "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T01:00:00Z"},
        "lease": {"schema": "p196.root.transport-lease-evidence.v1", "agent_id": 301, "fence": 20,
                  "task": "synthetic", "observed_at": "2025-12-31T23:59:00Z",
                  "expires_at": "2026-01-01T00:14:00Z", "original_evidence": pins["lease_original"]}
    }
    return docs, pins, manifest

def fixture(root, ledger=False):
    cache, evidence = root / "cache", root / "evidence"
    (cache / "build/lib/lean/P196").mkdir(parents=True)
    evidence.mkdir()
    (cache / "build/lib/lean/P196/Synthetic.olean").write_bytes(b"synthetic olean")
    (cache / "build/lib/lean/P196/Synthetic.trace").write_bytes(b"synthetic trace")
    expected = clone(A.FIXED)
    runtime = A.canonical(expected["runtime_binding"])
    (cache / L.RUNTIME_BINDING).write_bytes(runtime)
    expected["runtime_binding_identity"] = A.identity(runtime)
    if ledger:
        (cache / L.LEDGER).write_bytes(b'{"synthetic-original-ledger":true}\n')
    value = {"schema_version": 1, "source": expected["cache_source"],
             "runtime": expected["runtime_key"], "contents": L.cache_census(cache),
             "native_acceptance": "not-asserted; inspect original full report and final receipt"}
    raw = A.canonical(value)
    (cache / L.CACHE_MARKER).write_bytes(raw)
    expected["marker"] = {k: A.identity(raw)[k] for k in ("bytes", "sha256")}
    return cache, evidence, expected

class CacheReaderTests(unittest.TestCase):
    def setUp(self):
        A.DEADLINE = time.monotonic() + 90
        A.INTERRUPTED = None

    def test_01_known_integrity(self):
        self.assertEqual(A.identity(b"abc"), {"bytes": 3,
            "sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            "git_blob": "f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f"})

    def test_02_duplicate_json(self):
        with self.assertRaises(A.Stop):
            A.parse_json(b'{"a":1,"a":2}')

    def test_03_fixed_target_and_originals(self):
        self.assertEqual(A.identity((HERE / "cache-target.json").read_bytes()), A.TARGET_PIN)
        self.assertEqual(A.validate_target(HERE),
                         {name: item["identity"] for name, item in A.FIXED["retained_original_files"].items()})

    def test_04_expected_ref_transition(self):
        env, event = context()
        self.assertEqual(A.validate_context(env, event)["GITHUB_SHA"], env["GITHUB_SHA"])

    def test_05_sibling_ref_rejected(self):
        env, event = context()
        env["GITHUB_REF"] += "-sibling"
        with self.assertRaises(A.Stop):
            A.validate_context(env, event)

    def test_06_wrong_parent_rejected(self):
        env, event = context()
        event["before"] = "b" * 40
        with self.assertRaises(A.Stop):
            A.validate_context(env, event)

    def test_07_rerun_rejected(self):
        env, event = context()
        env["GITHUB_RUN_ATTEMPT"] = "2"
        with self.assertRaises(A.Stop):
            A.validate_context(env, event)

    def test_08_force_rejected(self):
        env, event = context()
        event["forced"] = True
        with self.assertRaises(A.Stop):
            A.validate_context(env, event)

    def test_09_exact_approval_schema(self):
        docs, pins, manifest = approvals()
        result = A.validate_approvals(docs, pins, manifest, "128518157", A.instant("2026-01-01T00:01:00Z"))
        self.assertEqual(result["authority"], pins["authority"])

    def test_10_plain_pass_is_not_approval(self):
        docs, pins, manifest = approvals()
        docs["input"]["status"] = "PASS"
        with self.assertRaises(A.Stop):
            A.validate_approvals(docs, pins, manifest, "128518157", A.instant("2026-01-01T00:01:00Z"))

    def test_11_expired_authority(self):
        docs, pins, manifest = approvals()
        with self.assertRaises(A.Stop):
            A.validate_approvals(docs, pins, manifest, "128518157", A.instant("2026-01-01T01:00:00Z"))

    def test_12_original_lease_binding(self):
        docs, pins, manifest = approvals()
        docs["lease"]["original_evidence"] = A.identity(b"other")
        with self.assertRaises(A.Stop):
            A.validate_approvals(docs, pins, manifest, "128518157", A.instant("2026-01-01T00:01:00Z"))

    def test_13_exact_census_file_modes(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            (cache / "build/lib/lean/P196/Synthetic.olean").chmod(0o640)
            census = L.cache_census(cache)
            self.assertEqual(census["files"]["build/lib/lean/P196/Synthetic.olean"]["mode"], "0o640")
            self.assertEqual(len(census["files"]), 3)

    def test_14_file_symlink_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            (cache / "build/alias").symlink_to(cache / L.RUNTIME_BINDING)
            with self.assertRaises(ValueError):
                L.cache_census(cache)

    def test_15_directory_symlink_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            (cache / "build/alias").symlink_to(cache / "build/lib", target_is_directory=True)
            with self.assertRaises(ValueError):
                L.cache_census(cache)

    def test_16_untransported_root_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            (cache / "unexpected").write_bytes(b"x")
            with self.assertRaises(ValueError):
                L.cache_census(cache)

    def test_17_runtime_binding_required(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            (cache / L.RUNTIME_BINDING).unlink()
            with self.assertRaises(ValueError):
                L.cache_census(cache)

    def test_18_per_file_bound(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            with mock.patch.object(L, "MAX_CACHE_FILE_BYTES", 2):
                with self.assertRaises(ValueError):
                    L.cache_census(cache)

    def test_19_aggregate_bound(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            with mock.patch.object(L, "MAX_CACHE_TOTAL_BYTES", 2):
                with self.assertRaises(ValueError):
                    L.cache_census(cache)

    def test_20_entry_bound(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, _ = fixture(Path(name))
            with mock.patch.object(L, "MAX_CACHE_FILES", 1):
                with self.assertRaises(ValueError):
                    L.cache_census(cache)

    def test_21_marker_identity_before_parse(self):
        with mock.patch.object(L, "parse", side_effect=AssertionError("must not parse")):
            with self.assertRaises(A.Stop):
                A.validate_marker(b"\xff-not-the-marker", A.FIXED, L)

    def test_22_marker_source_mismatch(self):
        with tempfile.TemporaryDirectory() as name:
            cache, _, expected = fixture(Path(name))
            value = L.parse((cache / L.CACHE_MARKER).read_bytes())
            value["source"]["candidate_commit"] = "b" * 40
            raw = A.canonical(value)
            expected["marker"] = {k: A.identity(raw)[k] for k in ("bytes", "sha256")}
            with self.assertRaises(A.Stop):
                A.validate_marker(raw, expected, L)

    def test_23_changed_file_census_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            cache, evidence, expected = fixture(Path(name))
            (cache / "build/lib/lean/P196/Synthetic.olean").write_bytes(b"changed")
            with self.assertRaises(A.Stop):
                A.inspect_cache(cache, evidence, expected, L)

    def test_24_runtime_identity_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            cache, evidence, expected = fixture(Path(name))
            expected["runtime_binding_identity"] = A.identity(b"other")
            with self.assertRaises(A.Stop):
                A.inspect_cache(cache, evidence, expected, L)

    def test_25_ledger_preserved_without_retirement(self):
        with tempfile.TemporaryDirectory() as name:
            cache, evidence, expected = fixture(Path(name), ledger=True)
            before = {p.relative_to(cache).as_posix(): p.read_bytes() for p in cache.rglob("*") if p.is_file()}
            retained, observed = A.inspect_cache(cache, evidence, expected, L)
            after = {p.relative_to(cache).as_posix(): p.read_bytes() for p in cache.rglob("*") if p.is_file()}
            self.assertEqual(before, after)
            self.assertEqual((evidence / "cache-ledger.json").read_bytes(), before[L.LEDGER])
            self.assertTrue(observed["ledger_present"])
            self.assertFalse(observed["native_acceptance"])

    def test_26_absent_ledger_not_invented(self):
        with tempfile.TemporaryDirectory() as name:
            cache, evidence, expected = fixture(Path(name))
            _, observed = A.inspect_cache(cache, evidence, expected, L)
            self.assertFalse(observed["ledger_present"])
            self.assertFalse((evidence / "cache-ledger.json").exists())
            self.assertIsNone(observed["completed_modules"])

    def test_27_second_census_change_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            cache, evidence, expected = fixture(Path(name))
            before = L.cache_census(cache)
            changed = clone(before)
            changed["files"]["build/lib/lean/P196/Synthetic.trace"]["mode"] = "0o777"
            with mock.patch.object(L, "cache_census", side_effect=[before, changed]):
                with self.assertRaises(A.Stop):
                    A.inspect_cache(cache, evidence, expected, L)

    def test_28_blob_readback_identity(self):
        data = b"synthetic"
        pin = A.identity(data)
        body = {"sha": pin["git_blob"], "size": len(data), "encoding": "base64",
                "content": base64.b64encode(data).decode("ascii")}
        self.assertEqual(A.decode_blob(body, pin, 100), data)
        body["size"] += 1
        with self.assertRaises(A.Stop):
            A.decode_blob(body, pin, 100)

    def test_29_unlisted_network_route(self):
        with tempfile.TemporaryDirectory() as name:
            api = A.API(Path(name), "synthetic-token", lambda: None)
            with self.assertRaises(A.Stop):
                api.request("bad", "GET", "/actions/caches")
            with self.assertRaises(A.Stop):
                api.request("bad", "POST", "/git/refs/heads/main")

    def test_30_redirect_rejected(self):
        self.assertIsNone(A.NoRedirect().redirect_request(None, None, 302, "redirect", {}, "https://example.invalid"))

    def test_31_failed_tests_block_publication(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            with mock.patch.object(A, "tests_passed", side_effect=A.Stop("tests failed")), \
                 mock.patch.object(A, "API", side_effect=AssertionError("network must not start")), \
                 mock.patch.dict(os.environ, {"GITHUB_TOKEN": "synthetic-token"}):
                self.assertEqual(A.publish(root, root, {"binding": {}}), 1)
                self.assertEqual(A.parse_json((root / "publication.json").read_bytes())["status"], "FAILED")

    def test_32_metadata_exact_key_ref(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            entry = {"key": A.FIXED["cache_key"], "ref": A.FIXED["ref"], "id": 1}
            body = A.canonical({"total_count": 1, "actions_caches": [entry]})
            (root / "cache-metadata-response.body").write_bytes(body)
            receipt = {"status": "EXACT_KEY_REF_PRESENT_METADATA_ONLY", "http_status": 200,
                       "response_complete": True, "request_initiations": 1, "response_retained": True,
                       "repository": A.FIXED["repository"], "ref": A.FIXED["ref"], "key": A.FIXED["cache_key"],
                       "response": A.identity(body), "matching_caches": [entry]}
            (root / "cache-metadata-preflight.json").write_bytes(A.canonical(receipt))
            self.assertEqual(A.metadata_admitted(root)["matching_caches"], [entry])
            receipt["key"] += "-wrong"
            (root / "cache-metadata-preflight.json").write_bytes(A.canonical(receipt))
            with self.assertRaises(A.Stop):
                A.metadata_admitted(root)

if __name__ == "__main__":
    A.begin_limits(55)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CacheReaderTests)
    names = [test.id() for test in suite]
    if len(names) != A.TEST_COUNT:
        raise SystemExit("unexpected finite test count")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    summary = {"schema": A.SCHEMA + ".tests.v1", "tests_run": result.testsRun,
               "successful": result.wasSuccessful() and result.testsRun == A.TEST_COUNT,
               "failures": len(result.failures), "errors": len(result.errors), "skipped": len(result.skipped),
               "test_names": names, "compiler_invocations": 0, "network_requests": 0,
               "tested_sources": {name: A.identity((HERE / name).read_bytes()) for name in
                   ("cache_reader.py", "cache_census.py", "cache_metadata_preflight.py", "test_cache_reader.py")}}
    root = Path(os.environ["RUNNER_TEMP"]) / A.OUTPUT_NAME
    A.write_new(root, "tests.json", A.canonical(summary))
    raise SystemExit(0 if summary["successful"] and not result.skipped else 1)
