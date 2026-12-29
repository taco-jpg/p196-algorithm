#!/usr/bin/env python3
"""Twenty-two synthetic wrapper tests; no Lean, checker, or HTTP request."""
import copy
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).absolute().parent
def load_local(name):
    spec = importlib.util.spec_from_file_location(name, HERE/(name+".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module
P = load_local("policy")
S = load_local("supervisor")
R = load_local("runtime")

class WrapperTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="isolated14-wrapper-test-")
        self.root = Path(self.temp.name)
        self.env = P.clean_environment(self.root)
        self.pin = P.bytes_identity(b"synthetic")
        self.now = dt.datetime(2026, 1, 1, 0, 0, tzinfo=dt.timezone.utc)
        self.manifest = {"_identity": self.pin, "subject": {"synthetic": True},
                         "runtime_provenance": self.pin, "bundle": self.pin,
                         "Root_physical_adoption": self.pin}
        self.source = {"schema": "p196.isolated14.Root-SOURCE.v1", "status": "PASS_SOURCE",
            "root_agent": 301, "manifest": self.pin, "subject": self.manifest["subject"],
            "runtime_provenance": self.pin, "independent_review": self.pin, "SOURCE_packet": self.pin}
        self.inputs = {"schema": "p196.isolated14.Root-INPUT.v1", "status": "PASS_INPUT",
            "root_agent": 301, "subject": self.manifest["subject"], "bundle": self.pin,
            "runtime_provenance": self.pin, "Root_physical_adoption": self.pin,
            "official_asset_provenance_policy":
            "exact-official-asset-and-source-plus-three-runtime-pins-before-project"}
        self.authority = {"schema": "p196.isolated14.Root-authority.v1", "enabled": True,
            "root_agent": 301, "source_review": self.pin, "input_review": self.pin,
            "subject": self.manifest["subject"], "branch": P.BRANCH,
            "expected_parent": P.PARENT, "activation": "one-inert-seed-then-one-nonforce-CAS",
            "one_activation": True, "ownership_fences": P.FENCES, "owner_agent": 301,
            "ownership_receipts": {k: self.pin for k in P.FENCES},
            "not_before": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T06:00:00Z",
            "limits": P.LIMITS, "run_attempt": 1, "allow_original_Actions_requests": False,
            "allow_ref_writes": False, "allow_active_7492_execution": False}
    def tearDown(self):
        self.temp.cleanup()
    def admit(self):
        P.validate_controls(self.manifest, self.source, self.inputs, self.authority,
                            self.pin, self.pin, self.now)
    def child(self, code, wall=3, stream=4096):
        return S.run("test", [sys.executable, "-I", "-B", "-c", code],
                     self.root, self.env, self.root/"capture", wall,
                     stream_limit=stream, term_seconds=0.2, reap_seconds=1)
    def test_01_duplicate_and_nonfinite_json_reject(self):
        for raw in (b'{"a":1,"a":2}', b'{"a":NaN}', b'{"a":Infinity}'):
            with self.assertRaises(ValueError):
                P.strict_json(raw)
    def test_02_full_identity_rejects_null_bool_and_wrong_hash(self):
        P.identity_shape(self.pin)
        for key, value in (("bytes", None), ("bytes", True), ("sha256", "0"),
                           ("git_blob", "G"*40)):
            changed = {**self.pin, key: value}
            with self.assertRaises(ValueError):
                P.identity_shape(changed)
    def test_03_paths_reject_escape_and_normalization(self):
        for path in ("../x", "/x", "x//y", "x/./y", "x/../y", "x\\y", "x\n"):
            with self.assertRaises(ValueError):
                P.safe_path(path)
    def test_04_inert_authority_cannot_admit(self):
        self.admit()
        self.authority["enabled"] = False
        with self.assertRaises(ValueError):
            self.admit()
    def test_05_expiry_and_remaining_phase_fail_closed(self):
        self.admit()
        self.now += dt.timedelta(hours=6)
        with self.assertRaises(ValueError):
            self.admit()
        with self.assertRaises(ValueError):
            P.check_phase_time(self.authority, self.now-dt.timedelta(seconds=60), 120)
    def test_06_stale_fence_and_missing_receipt_reject(self):
        self.authority["ownership_fences"] = {"assembly": 30, "transport": 32, "organization": 36}
        with self.assertRaises(ValueError):
            self.admit()
        self.authority["ownership_fences"] = P.FENCES
        self.authority["ownership_receipts"] = {}
        with self.assertRaises(ValueError):
            self.admit()
    def test_07_official_asset_identity_is_exact(self):
        provenance = P.strict_json(P.read_exact(HERE/"runtime-provenance.json", P.MIB))
        expected = provenance["selected_release_asset"]
        metadata = {k: expected[k] for k in ("id", "name", "size", "created_at", "updated_at",
                    "state", "content_type", "url", "browser_download_url")}
        metadata.update(digest=expected["published_digest"], uploader={"id": 41898282})
        P.validate_asset(metadata, expected)
        for key, value in (("id", 1), ("size", expected["size"]-1), ("digest", "sha256:"+"0"*64)):
            with self.assertRaises(ValueError):
                P.validate_asset({**metadata, key: value}, expected)
    def test_08_exact_expected_parent_event(self):
        env = {"GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": P.REPOSITORY,
               "GITHUB_REPOSITORY_ID": P.REPOSITORY_ID, "GITHUB_ACTOR_ID": P.ACTOR_ID,
               "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
               "GITHUB_REF": "refs/heads/"+P.BRANCH, "GITHUB_SHA": "1"*40}
        event = {"created": False, "deleted": False, "forced": False, "before": P.PARENT,
                 "after": "1"*40, "repository": {"id": int(P.REPOSITORY_ID)}}
        P.validate_context(env, event)
        for key, value in (("created", True), ("forced", True), ("before", "0"*40)):
            with self.assertRaises(ValueError):
                P.validate_context(env, {**event, key: value})
    def test_09_subject_whole_body_and_universe(self):
        bundle = P.strict_json(P.read_exact(HERE/"subjects.json", 4*P.MIB))
        manifest = P.strict_json(P.read_exact(HERE/"manifest.json", P.MIB))
        P.validate_bundle(bundle, manifest)
        altered = copy.deepcopy(bundle)
        altered["files"][0]["complete_utf8"] += "\n"
        with self.assertRaises(ValueError):
            P.validate_bundle(altered, manifest)
        with self.assertRaises(ValueError):
            P.validate_bundle({**bundle, "files": bundle["files"][:-1]}, manifest)
    def test_10_symlink_and_hardlink_reads_reject(self):
        source = self.root/"source"
        source.write_bytes(b"abc")
        (self.root/"symlink").symlink_to(source)
        with self.assertRaises(ValueError):
            P.read_exact(self.root/"symlink", 3)
        os.link(source, self.root/"hardlink")
        with self.assertRaises(ValueError):
            P.file_identity(source, 3)
    def test_11_https_and_redirect_bound(self):
        for url in ("http://github.com/x", "https://evil.example/x", "https://x@github.com/x",
                    "https://github.com:444/x"):
            with self.assertRaises(ValueError):
                R.safe_https(url)
        with self.assertRaises(ValueError):
            R.download("https://api.github.com/repos/x/y/actions/jobs/1/logs",
                       self.root/"not-created", P.MIB, 45)
        self.assertFalse((self.root/"not-created").exists())
    def test_12_archive_paths_reject_wrong_prefix_and_escape(self):
        self.assertEqual(R.relative_member("lean-4.19.0-linux/bin/lean"), "bin/lean")
        for name in ("other/bin/lean", "lean-4.19.0-linux/../escape", "/lean-4.19.0-linux/x"):
            with self.assertRaises(ValueError):
                R.relative_member(name)
    def test_13_literal_official_checker_materialization(self):
        bundle = P.strict_json(P.read_exact(HERE/"checker-source.json", P.MIB))
        actual = R.materialize_checker(bundle, self.root/"checker")
        self.assertEqual(len(actual), 21)
        self.assertEqual(actual, {r["path"]: r["identity"] for r in bundle["files"]})
        broken = copy.deepcopy(bundle)
        broken["files"][0]["complete_utf8"] += "x"
        with self.assertRaises(ValueError):
            R.materialize_checker(broken, self.root/"bad-checker")
        import ast
        source = P.read_exact(HERE/"runtime.py", P.MIB).decode("utf-8")
        entry = ast.parse(source).body[-1]
        self.assertIsInstance(entry, ast.If)
        tail = ast.get_source_segment(source, entry)
        self.assertTrue(tail.startswith('if __name__ == "__main__":'))
        cases = (("success", "return 0", 0), ("nonzero", "return 7", 7),
                 ("failure", "raise ValueError('synthetic')", 1))
        for name, statement, expected in cases:
            code = "import sys\n\ndef main():\n    " + statement + "\n\n" + tail + "\n"
            result = S.run("runtime-entry-" + name,
                [sys.executable, "-I", "-B", "-c", code], self.root, self.env,
                self.root/("runtime-entry-" + name), 3,
                stream_limit=4096, term_seconds=0.2, reap_seconds=1)
            self.assertEqual(result["true_returncode"], expected)
            self.assertEqual(result["runner_exit_code"], expected)
            self.assertEqual(result["passed"], expected == 0)
            self.assertTrue(result["cleanup_complete"] and result["complete_streams"])
            self.assertEqual((self.root/("runtime-entry-" + name)/"stdout.txt").read_bytes(), b"")
            expected_error = b"Official runtime preparation failed: ValueError\n" if name == "failure" else b""
            self.assertEqual((self.root/("runtime-entry-" + name)/"stderr.txt").read_bytes(), expected_error)
    def test_14_success_retains_separate_complete_streams(self):
        result = self.child("import sys; print('out'); print('err',file=sys.stderr)")
        self.assertTrue(result["passed"])
        self.assertEqual((self.root/"capture/stdout.txt").read_bytes(), b"out\n")
        self.assertEqual((self.root/"capture/stderr.txt").read_bytes(), b"err\n")
        self.assertTrue(result["cleanup_complete"])
    def test_15_nonzero_true_exit_is_retained(self):
        result = self.child("raise SystemExit(7)")
        self.assertFalse(result["passed"])
        self.assertEqual(result["true_returncode"], 7)
        self.assertEqual(result["runner_exit_code"], 7)
    def test_16_timeout_cleans_all_children(self):
        result = self.child("import time; time.sleep(10)", wall=0.15)
        self.assertTrue(result["timed_out"])
        self.assertFalse(result["passed"])
        self.assertEqual(result["runner_exit_code"], 124)
        self.assertTrue(result["cleanup_complete"])
    def test_17_stream_overflow_is_bounded_failure(self):
        result = self.child("import os; os.write(1,b'x'*8192)", stream=1024)
        self.assertTrue(result["overflow"])
        self.assertFalse(result["passed"])
        self.assertEqual((self.root/"capture/stdout.txt").stat().st_size, 1024)
        self.assertTrue(result["cleanup_complete"])
    def test_18_nested_new_session_cannot_escape_timeout(self):
        code = "import subprocess,sys,time; subprocess.Popen([sys.executable,'-I','-B','-c'," + \
               "'import time; time.sleep(10)'],start_new_session=True); time.sleep(10)"
        result = self.child(code, wall=0.3)
        self.assertTrue(result["timed_out"])
        self.assertTrue(result["cleanup_complete"])
        self.assertGreaterEqual(len(result["tracked_processes"]), 2)
        with patch.dict(S.LIMITS, {"process_limit": 0}):
            bounded = S.run("census-bound-fallback",
                [sys.executable, "-I", "-B", "-c", "import time; time.sleep(10)"],
                self.root, self.env, self.root/"census-bound-fallback", 3,
                stream_limit=4096, term_seconds=0.2, reap_seconds=1)
        self.assertFalse(bounded["passed"] or bounded["cleanup_complete"])
        self.assertIsNotNone(bounded["true_returncode"])
        self.assertIsNotNone(bounded["cleanup_census_error"])
        for row in bounded["tracked_processes"]:
            current = S.process_identity(row["pid"])
            self.assertTrue(current is None or current["start"] != row["start"] or current["state"] == "Z")
    def test_19_residual_new_session_after_parent_exit_is_failure(self):
        code = "import subprocess,sys; subprocess.Popen([sys.executable,'-I','-B','-c'," + \
               "'import time; time.sleep(10)'],start_new_session=True)"
        result = self.child(code, wall=2)
        self.assertFalse(result["passed"])
        self.assertTrue(result["unexpected_descendants"])
        self.assertTrue(result["cleanup_complete"])
    def test_20_incomplete_native_receipt_cannot_pass(self):
        with self.assertRaises(ValueError):
            P.validate_verification({"passed": False}, {}, {}, self.root)
        with self.assertRaises(ValueError):
            P.validate_verification({"passed": True, "status": "COMPLETE_ISOLATED_PROJECT_VERIFICATION",
                "error": None, "source_unchanged": False}, {}, {}, self.root)
        import contextlib
        import io
        D = load_local("driver")
        for label, limited in (("admitted", False), ("blocked", True)):
            work, bootstrap = self.root/label, self.root/(label+"-bootstrap")
            (work/"evidence").mkdir(parents=True)
            bootstrap.mkdir()
            payload = work/"evidence/raw.bin"
            payload.write_bytes(b"abc")
            output = self.root/(label+"-github-output")
            output.write_bytes(b"")
            with patch.dict(os.environ, {"GITHUB_OUTPUT": str(output)}), contextlib.redirect_stdout(io.StringIO()):
                if limited:
                    with patch.dict(D.P.LIMITS, {"evidence_bytes": 2}):
                        code = D.admit_publication(work, bootstrap)
                else:
                    code = D.admit_publication(work, bootstrap)
            self.assertEqual(code, 1 if limited else 0)
            self.assertEqual(output.read_text(), "publish_complete=" + ("false" if limited else "true") + "\n")
            self.assertEqual(payload.read_bytes(), b"abc")
            admission = P.strict_json(P.read_exact(bootstrap/"publication-admission.json", P.MIB))
            self.assertFalse(admission["payload_deleted"] or admission["complete_custody_claim"])
            self.assertEqual(admission["publish_complete"], not limited)
    def test_21_source_review_and_runtime_policy_required(self):
        self.source["independent_review"] = None
        with self.assertRaises(ValueError):
            self.admit()
        self.source["independent_review"] = self.pin
        self.inputs["official_asset_provenance_policy"] = "before-after-only"
        with self.assertRaises(ValueError):
            self.admit()
    def test_22_every_library_member_has_archive_identity(self):
        library = {"Init.olean": self.pin, "Std.olean": self.pin}
        catalog = {"lib/lean/"+k: {"identity": v} for k, v in library.items()}
        self.assertTrue(R.validate_library_catalog(library, catalog))
        with self.assertRaises(ValueError):
            R.validate_library_catalog(library, {"lib/lean/Init.olean": {"identity": self.pin}})
        with self.assertRaises(ValueError):
            R.validate_library_catalog({**library, "P196.olean": self.pin}, catalog)

if __name__ == "__main__":
    unittest.main(verbosity=2)
