#!/usr/bin/env python3
"""Synthetic byte/exit/environment/concurrency checks; never launches Lean."""
import concurrent.futures
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest
from unittest import mock

MODULE = Path(__file__).with_name("archive_k7c003_diagnostic.py")
spec = importlib.util.spec_from_file_location("archive_diagnostic", MODULE)
diagnostic = importlib.util.module_from_spec(spec)
spec.loader.exec_module(diagnostic)

C_PROGRAM = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <unistd.h>
extern char **environ;
static int cmp(const void *a, const void *b) {
 return strcmp(*(char * const *)a, *(char * const *)b);
}
int main(int argc, char **argv) {
 for (int i = 0; i < argc; i++) fwrite(argv[i], 1, strlen(argv[i]) + 1, stdout);
 int n = 0; while (environ[n]) n++;
 char **copy = malloc((n+1) * sizeof(char *));
 for (int i=0; i<n; i++) copy[i] = environ[i];
 qsort(copy, n, sizeof(char *), cmp);
 for (int i=0; i<n; i++) fwrite(copy[i],1,strlen(copy[i])+1,stdout);
 free(copy);
 char cwd[4096]; if (getcwd(cwd, sizeof(cwd))) fwrite(cwd,1,strlen(cwd)+1,stdout);
 fputs("ORIGINAL_EARLY_ERROR\n", stderr);
 for (int i=0; i<24000; i++) {
  fputc((unsigned char)i, stdout); fputc((unsigned char)(255-i), stderr);
 }
 fflush(stdout); fflush(stderr);
 const char *signum=getenv("TEST_SIGNAL");
 if (signum) raise(atoi(signum));
 const char *code=getenv("TEST_CODE");
 return code ? atoi(code) : 0;
}
'''


class ObserverTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix="p196-observer-test-")
        cls.root = Path(cls.temp.name)
        cls.real = cls.root / "real-lake"
        cls.real.mkdir()
        (cls.real / "fake.c").write_text(C_PROGRAM)
        subprocess.run(["cc", "-O0", str(cls.real / "fake.c"),
                        "-o", str(cls.real / "lake")], check=True)
        cls.cwd = cls.root / "working directory with spaces"
        cls.cwd.mkdir()

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def env(self, code=0):
        return {"PATH": str(self.real) + os.pathsep + os.defpath,
                "LANG": "C.UTF-8", "TEST_CODE": str(code),
                "TEST_MARKER": "spaces and non-ASCII: \u03bb",
                "LEAN_PATH": "independent replay override"}

    def compare(self, name, env, args=None):
        args = args or ["build", "a path with spaces", "--literal=$()"]
        baseline = subprocess.run(["lake", *args], executable=str(self.real / "lake"),
                                  cwd=self.cwd, env=env, capture_output=True)
        directory = self.root / name
        instrumented = diagnostic.observer_environment(directory, env)
        observed = subprocess.run(["lake", *args], cwd=self.cwd,
                                  env=instrumented, capture_output=True)
        self.assertEqual(observed.returncode, baseline.returncode)
        self.assertEqual(observed.stdout, baseline.stdout)
        self.assertEqual(observed.stderr, baseline.stderr)
        calls = list((directory / "calls").iterdir())
        self.assertEqual(len(calls), 1)
        record = json.loads((calls[0] / "invocation.json").read_text())
        self.assertEqual(record["argv"], ["lake", *args])
        self.assertEqual(record["return_code"], baseline.returncode)
        self.assertEqual(record["status"], "forwarded")
        for stream in ("stdout", "stderr"):
            expected = getattr(baseline, stream)
            self.assertEqual((calls[0] / (stream + ".bin")).read_bytes(), expected)
            self.assertEqual(record[stream + "_sha256"], hashlib.sha256(expected).hexdigest())
        return baseline, calls[0]

    def test_success_binary_argv_env_cwd(self):
        self.compare("success", self.env())

    def test_failure_retains_early_diagnostic_lost_by_old_tail(self):
        baseline, call = self.compare("failure", self.env(7))
        self.assertEqual(baseline.returncode, 7)
        self.assertNotIn(b"ORIGINAL_EARLY_ERROR", baseline.stderr[-4000:])
        self.assertIn(b"ORIGINAL_EARLY_ERROR", (call / "stderr.bin").read_bytes())

    def test_signal_status_preserved(self):
        env = self.env()
        env["TEST_SIGNAL"] = str(signal.SIGTERM)
        baseline, _ = self.compare("signal", env)
        self.assertEqual(baseline.returncode, -signal.SIGTERM)

    def test_concurrent_calls_do_not_overwrite(self):
        env = self.env(11)
        directory = self.root / "concurrent"
        instrumented = diagnostic.observer_environment(directory, env)
        def run(i):
            args = ["lake", "env", str(i)]
            baseline = subprocess.run(args, executable=str(self.real / "lake"),
                                      cwd=self.cwd, env=env, capture_output=True)
            observed = subprocess.run(args, cwd=self.cwd, env=instrumented, capture_output=True)
            self.assertEqual((observed.returncode, observed.stdout, observed.stderr),
                             (baseline.returncode, baseline.stdout, baseline.stderr))
            return str(i)
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            identifiers = set(pool.map(run, range(16)))
        calls = list((directory / "calls").iterdir())
        self.assertEqual(len(calls), 16)
        self.assertEqual({json.loads((p / "invocation.json").read_text())["argv"][-1] for p in calls},
                         identifiers)
        for call in calls:
            record = json.loads((call / "invocation.json").read_text())
            self.assertEqual(record["status"], "forwarded")
            self.assertEqual(record["return_code"], 11)
            for stream in ("stdout", "stderr"):
                self.assertEqual(diagnostic.digest(call / (stream + ".bin")), record[stream + "_sha256"])

    def test_capture_setup_failure_does_not_run_child(self):
        env = diagnostic.observer_environment(self.root / "setup-failure", self.env())
        path = self.root / "setup-failure" / "calls"
        path.write_text("not a directory")
        result = subprocess.run(["lake", "build"], env=env, capture_output=True)
        self.assertEqual(result.returncode, 125)
        self.assertNotIn(b"ORIGINAL_EARLY_ERROR", result.stderr)

    def test_reserved_environment_rejected(self):
        env = self.env()
        env[diagnostic.DIRECTORY] = "untrusted"
        with self.assertRaises(ValueError):
            diagnostic.observer_environment(self.root / "reserved", env)


class CacheProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-cache-observation-")
        self.root = Path(self.temp.name)
        self.environment = mock.patch.dict(os.environ, {
            "GITHUB_REPOSITORY": diagnostic.REPOSITORY, "GITHUB_REF": diagnostic.CACHE_REF,
            "GITHUB_RUN_ID": "123456", "GITHUB_RUN_ATTEMPT": "1",
            "GITHUB_OUTPUT": str(self.root / "outputs"), "GH_TOKEN": "synthetic-private-token"})
        self.environment.start()

    def tearDown(self):
        self.environment.stop()
        self.temp.cleanup()

    def observe(self, entries, total=None, code=0):
        response = [{"total_count": len(entries) if total is None else total, "actions_caches": entries}]
        result = subprocess.CompletedProcess([], code, json.dumps(response), "synthetic-private-token")
        with mock.patch.object(diagnostic.subprocess, "run", return_value=result) as request:
            with contextlib.redirect_stdout(io.StringIO()):
                observed = diagnostic.observe_cache(self.root)
        command = request.call_args.args[0]
        self.assertEqual(command[:5], ["gh", "api", "--method", "GET", "--paginate"])
        self.assertIn("--slurp", command)
        self.assertIn("ref=" + diagnostic.CACHE_REF, command)
        self.assertNotIn("synthetic-private-token", " ".join(command))
        self.assertNotIn("synthetic-private-token", (self.root / "cache-availability.json").read_text())
        return observed

    def present(self):
        return [{"id": 42, "ref": diagnostic.CACHE_REF, "key": diagnostic.CACHE_KEY,
                 "version": "a" * 64, "size_in_bytes": 42306936}]

    def test_absent_cache_allows_only_explicit_single_cold_diagnostic(self):
        observation = self.observe([])
        self.assertIn("cache-available=false", (self.root / "outputs").read_text())
        with self.assertRaises(ValueError):
            diagnostic.select_cache_mode(observation, "", "", False)
        self.assertEqual(diagnostic.select_cache_mode(observation, "", "", True),
                         "cold-after-confirmed-cache-absence")

    def test_present_cache_requires_exact_successful_restore(self):
        observation = self.observe(self.present())
        self.assertIn("cache-available=true", (self.root / "outputs").read_text())
        self.assertEqual(observation["exact_matches"][0]["version"], "a" * 64)
        self.assertEqual(diagnostic.select_cache_mode(observation, "true", diagnostic.CACHE_KEY, False),
                         "restored-matching-input-cache")
        for hit, key in [("", ""), ("false", diagnostic.CACHE_KEY), ("true", "different-key")]:
            with self.subTest(hit=hit, key=key), self.assertRaises(ValueError):
                diagnostic.select_cache_mode(observation, hit, key, True)

    def test_api_failure_is_unresolved_not_absent(self):
        with self.assertRaises(ValueError):
            self.observe([], code=1)
        observation = json.loads((self.root / "cache-availability.json").read_text())
        self.assertEqual(observation["status"], "query-failed")
        self.assertNotIn("synthetic-private-token", json.dumps(observation))
        with self.assertRaises(ValueError):
            diagnostic.select_cache_mode(observation, "", "", True)

    def test_incomplete_pagination_cannot_authorize_cold_start(self):
        with self.assertRaises(ValueError):
            self.observe([], total=1)
        observation = json.loads((self.root / "cache-availability.json").read_text())
        self.assertEqual(observation["status"], "query-failed")

    def test_stale_or_different_input_observations_are_rejected(self):
        observation = self.observe([])
        for field, value in [("github_run_id", "old-run"), ("github_run_attempt", "0"),
                             ("key", "other-cache"), ("input_fingerprint", "wrong"),
                             ("query_exit_code", 1), ("ref", "refs/heads/other")]:
            changed = dict(observation, **{field: value})
            with self.subTest(field=field), self.assertRaises(ValueError):
                diagnostic.select_cache_mode(changed, "", "", True)

    def test_selected_partial_cache_has_exact_source_provenance(self):
        observation = self.observe(self.present())
        self.assertEqual(diagnostic.CACHE_KEY, "archive-v1-K7C003-" +
                         diagnostic.FINGERPRINT + "-51546968715-1-diagnostic")
        self.assertEqual(observation["cache_source"], diagnostic.CACHE_SOURCE)
        self.assertEqual(observation["cache_source"]["input_fingerprint"], diagnostic.FINGERPRINT)
        self.assertEqual(observation["cache_source"]["contract_commit"], diagnostic.CONTRACT_COMMIT)
        self.assertEqual(observation["cache_source"]["run_id"], 51546968715)
        self.assertEqual(observation["cache_source"]["artifact_id"], 17753337554)
        self.assertEqual(diagnostic.MEMORY_GIB, 16)
        self.assertEqual(diagnostic.BASELINE_MEMORY_GIB, 16)
        self.assertEqual(diagnostic.select_cache_mode(
            observation, "true", diagnostic.CACHE_KEY, False), "restored-matching-input-cache")

    def test_changed_cache_source_provenance_is_rejected(self):
        observation = self.observe(self.present())
        changed = dict(observation, cache_source=dict(diagnostic.CACHE_SOURCE, run_id=1))
        with self.assertRaises(ValueError):
            diagnostic.select_cache_mode(changed, "true", diagnostic.CACHE_KEY, False)

    def test_prefix_match_is_not_exact_cache_identity(self):
        entry = dict(self.present()[0], key=diagnostic.CACHE_KEY + "-other")
        observation = self.observe([entry])
        self.assertEqual(observation["exact_matches"], [])


if __name__ == "__main__":
    unittest.main(verbosity=2)

