#!/usr/bin/env python3
"""Synthetic byte/exit/environment/concurrency checks; never launches Lean."""
import concurrent.futures
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest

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


if __name__ == "__main__":
    unittest.main(verbosity=2)
