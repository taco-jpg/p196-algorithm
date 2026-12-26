#!/usr/bin/env python3
"""Synthetic, local-only boundary tests. No native command or network call."""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import compiler_policy_transition as guard
import prepare_runtime as runtime
import literal_audit_validation as literal

EXPECTED_TESTS = 24
_SYNTHETIC_BASH_RUN = runtime.subprocess.run


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def synthetic_argument_guard(argv):
    """Execute only the Bash argument guard in a synthetic temporary directory."""
    script = (b"set -euo pipefail\n" + runtime.compiler_argument_guard_bytes()
              + b'printf "%s\\0" "$@"\n')
    if b"exec " in script:
        raise AssertionError("Synthetic parser test cannot invoke a native command")
    with tempfile.TemporaryDirectory(prefix="p196-synthetic-argv-") as directory:
        result = _SYNTHETIC_BASH_RUN(
            ["/bin/bash", "--noprofile", "--norc", "-c", script.decode("ascii"),
             "p196-synthetic-argument-guard", *argv],
            cwd=directory, env={"PATH": "/usr/bin:/bin", "LANG": "C", "LC_ALL": "C"},
            stdout=runtime.subprocess.PIPE, stderr=runtime.subprocess.PIPE,
            timeout=2, check=False)
    if len(result.stdout) + len(result.stderr) > 8192:
        raise AssertionError("Synthetic parser output exceeded its finite fixture bound")
    return result


def source_fixture():
    bodies = {
        "lean/P196/Synthetic/First.lean": b"synthetic first source\n",
        "lean/P196/Synthetic/Second.lean": b"synthetic second source\n",
        "lean/registry.d/synthetic/contract.json": b'{"synthetic":true}\n',
        "lean/lean-toolchain": (guard.TOOLCHAIN + "\n").encode(),
        "lean/lakefile.toml": b'name = "synthetic"\n',
        "tools/verify.py": b"# synthetic verifier fixture; never executed\n",
    }
    entries = {name: {"mode": "100644", "blob": hashlib.sha1(
        b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest(),
        "bytes": len(body), "sha256": hashlib.sha256(body).hexdigest()}
        for name, body in bodies.items()}
    inputs = {name: item["blob"] for name, item in entries.items() if name.startswith("lean/")}
    modules = {name[5:-5].replace("/", "."): item["sha256"] for name, item in entries.items()
               if name.endswith(".lean")}
    source = {
        "tracked_inventory": entries, "tracked_fingerprint_sha256": guard.fingerprint(entries),
        "mathematical_inputs": inputs, "mathematical_fingerprint_sha256": guard.fingerprint(inputs),
        "native_inputs": copy.deepcopy(entries), "native_fingerprint_sha256": guard.fingerprint(entries),
        "source_modules_sha256": modules, "registry_sha256": "a" * 64,
        "toolchain": guard.TOOLCHAIN,
        "counts": {"tracked_files": 6, "native_inputs": 6, "mathematical_inputs": 5,
                   "registry_fragments": 1, "active_modules": 2,
                   "registered_projects": 1, "registered_endpoints": 3},
    }
    return {"schema_version": 1, "candidate_commit": "1" * 40, "candidate_tree": "2" * 40,
            "main_updated": False, "source": source}


def replay_fixture(repo, evidence):
    (repo / "lean/.lake").mkdir(parents=True)
    (repo / "tools").mkdir()
    (repo / "tools/verify.py").write_bytes(b"synthetic verifier bytes\n")
    (evidence / "runtime").mkdir(parents=True)
    receipt = {"lean": {"native": {"sha256": "1" * 64}},
               "checker_native": {"sha256": "2" * 64}}
    replay = runtime.bind_replay_cache(repo, evidence / "runtime", receipt)
    receipt["replay_cache"] = replay
    return receipt


class CompilerPolicyBoundaryTests(unittest.TestCase):
    def test_compiler_inserts_only_fixed_j1_and_preserves_limits(self):
        body = runtime.compiler_wrapper_bytes(Path("/synthetic/lean-native"))
        self.assertIn(b'exec /usr/bin/timeout --signal=KILL 1200s /synthetic/lean-native -j1 "$@"\n', body)
        for line in (b"ulimit -v 8388608\n", b"ulimit -s 65536\n", b"ulimit -t 1200\n"):
            self.assertEqual(body.count(line), 1)
        self.assertEqual(body.count(b' -j1 "$@"'), 1)

    def test_checker_recipe_remains_original_and_has_no_thread_option(self):
        expected = (b"#!/usr/bin/env bash\n# P196 job-local wall-bound wrapper v1\n"
                    b"set -euo pipefail\nulimit -v 8388608\nulimit -s 65536\nulimit -t 1200\n"
                    b'exec /usr/bin/timeout --signal=KILL 1200s /synthetic/checker "$@"\n')
        self.assertEqual(runtime.wrapper_bytes(Path("/synthetic/checker")), expected)
        self.assertNotIn(b"-j1", expected)

    def test_competing_thread_option_guard_precedes_native_exec(self):
        body = runtime.compiler_wrapper_bytes(Path("/synthetic/native")).decode()
        self.assertIn('case "$p196_option" in', body)
        self.assertIn('--threads|--threads=*)', body)
        self.assertIn(runtime.compiler_argument_guard_bytes().decode("ascii"), body)
        self.assertLess(body.index('for p196_argument in "$@"'), body.index("exec /usr/bin/timeout"))
        self.assertIn("exit 64", body)
        self.assertNotIn("Elab.async", body)

    def test_argument_guard_rejects_bundled_short_and_abbreviated_long_threads(self):
        for argv in (["-qj2"], ["-Pqj", "2"], ["-j2"], ["-j", "2"],
                     ["--threads=2"], ["--threads", "2"], ["--th=2"],
                     ["--thr", "2"], ["--thread=2"], ["--t=2"]):
            with self.subTest(argv=argv):
                result = synthetic_argument_guard(argv)
                self.assertEqual(result.returncode, 64)
                self.assertEqual(result.stdout, b"")
                self.assertTrue(result.stderr)

    def test_argument_guard_preserves_nonthread_values_and_option_terminator(self):
        cases = (["--version"], ["-e", "input.lean"], ["-qe", "input.lean"], ["-qd", "input.lean"],
                 ["-Dname=--th=2", "-o", "-qj2", "input.lean"],
                 ["--root", "--threads=2", "input.lean"],
                 ["--root=--threads=2"], ["-qR-j2", "input.lean"],
                 ["--", "-qj2", "--th=2"])
        for argv in cases:
            with self.subTest(argv=argv):
                result = synthetic_argument_guard(argv)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, b"".join(x.encode("ascii") + b"\0" for x in argv))
                self.assertEqual(result.stderr, b"")

    def test_policy_binds_complete_preparer_and_compiler_recipe(self):
        policy = runtime.compiler_policy()
        self.assertEqual(policy["runtime_preparer_sha256"],
                         hashlib.sha256(Path(runtime.__file__).read_bytes()).hexdigest())
        self.assertEqual(policy["wrapper_template_sha256"], hashlib.sha256(
            runtime.compiler_wrapper_bytes(Path("/P196_SOURCE_BOUND_NATIVE_LEAN"))).hexdigest())
        self.assertEqual(policy["compiler_argv_prefix"], ["-j1"])
        self.assertEqual(policy["checker_argv_prefix"], [])

    def test_absent_and_empty_project_cache_are_admitted(self):
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
            root = Path(name)
            guard.require_empty_cache(root)
            (root / "lean/.lake").mkdir(parents=True)
            guard.require_empty_cache(root)

    def test_each_existing_cache_kind_rejects_without_deletion(self):
        for leaf in ("build/x.olean", "kernel-replay-ok.json",
                     "p196-runtime-binding.json", "p196-final-source-cache.json"):
            with self.subTest(leaf=leaf), tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
                root = Path(name)
                path = root / "lean/.lake" / leaf
                path.parent.mkdir(parents=True)
                path.write_bytes(b"synthetic original bytes\n")
                with self.assertRaises(ValueError):
                    guard.require_empty_cache(root)
                self.assertEqual(path.read_bytes(), b"synthetic original bytes\n")

    def test_cache_symlink_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
            root = Path(name)
            (root / "lean").mkdir()
            (root / "target").mkdir()
            (root / "lean/.lake").symlink_to(root / "target", target_is_directory=True)
            with self.assertRaises(ValueError):
                guard.require_empty_cache(root)

    def test_old_replay_bytes_are_preserved_before_quarantine(self):
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
            root = Path(name)
            repo, evidence = root / "repository", root / "evidence"
            (repo / "lean/.lake").mkdir(parents=True)
            (repo / "tools").mkdir()
            (repo / "tools/verify.py").write_bytes(b"synthetic verifier\n")
            evidence.mkdir()
            cache = repo / "lean/.lake"
            old_binding = b'{"synthetic":"old runtime"}\n'
            old_ledger = b'{"synthetic":"old acceptance; not reusable"}\n'
            (cache / "p196-runtime-binding.json").write_bytes(old_binding)
            (cache / "kernel-replay-ok.json").write_bytes(old_ledger)
            result = runtime.bind_replay_cache(repo, evidence, {
                "lean": {"native": {"sha256": "1" * 64}},
                "checker_native": {"sha256": "2" * 64}})
            self.assertEqual(result["action"], "quarantined-unbound-ledger")
            self.assertFalse(result["canonical_ledger_entries_rewritten"])
            self.assertFalse((cache / "kernel-replay-ok.json").exists())
            self.assertEqual((evidence / "previous-runtime-binding.json").read_bytes(), old_binding)
            self.assertEqual((evidence / "unbound-kernel-replay-ok.json").read_bytes(), old_ledger)
            self.assertEqual(result["retained_previous_binding"]["sha256"],
                             hashlib.sha256(old_binding).hexdigest())

    def test_fresh_binding_has_policy_and_no_previous_ledger(self):
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
            root = Path(name)
            receipt = replay_fixture(root / "repository", root / "evidence")
            replay = receipt["replay_cache"]
            self.assertEqual(replay["expected"]["schema_version"], 2)
            self.assertEqual(replay["expected"]["compiler_policy"], runtime.compiler_policy())
            self.assertEqual(replay["action"], "fresh-ledger-required")
            self.assertFalse(replay["previous_binding_matches"])
            self.assertIsNone(replay["retained_previous_binding"])

    def test_fresh_start_accepts_exact_new_policy_binding(self):
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
            root = Path(name)
            repo, evidence = root / "repository", root / "evidence"
            receipt = replay_fixture(repo, evidence)
            with mock.patch.object(guard, "VERIFIER_SHA256", runtime.digest(repo / "tools/verify.py")):
                guard.require_fresh_replay_start(repo, evidence, receipt, runtime.compiler_policy())

    def test_fresh_start_rejects_any_preexisting_ledger_or_marker(self):
        for leaf in ("kernel-replay-ok.json", "p196-final-source-cache.json"):
            with self.subTest(leaf=leaf), tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
                root = Path(name)
                repo, evidence = root / "repository", root / "evidence"
                receipt = replay_fixture(repo, evidence)
                (repo / "lean/.lake" / leaf).write_bytes(b"synthetic contamination\n")
                with self.assertRaises(ValueError):
                    guard.require_fresh_replay_start(repo, evidence, receipt, runtime.compiler_policy())

    def test_fresh_start_rejects_prior_binding_or_quarantine(self):
        for key, value in (("previous_binding_matches", True),
                           ("retained_previous_binding", {"synthetic": True}),
                           ("action", "quarantined-unbound-ledger"),
                           ("canonical_ledger_entries_rewritten", True)):
            with self.subTest(key=key), tempfile.TemporaryDirectory(prefix="p196-synthetic-policy-") as name:
                root = Path(name)
                repo, evidence = root / "repository", root / "evidence"
                receipt = replay_fixture(repo, evidence)
                receipt["replay_cache"][key] = value
                with self.assertRaises(ValueError):
                    guard.require_fresh_replay_start(repo, evidence, receipt, runtime.compiler_policy())

    def test_full_replay_requirement_uses_complete_bound_population(self):
        binding = source_fixture()
        result = {"kernel_replay": {"module_count": 2, "requested_replay_count": 2,
                                   "accepted_unchanged_count": 0, "incomplete_count": 0},
                  "coverage": {"active_modules": 2, "mathematical_inputs": 5,
                               "registered_projects": 1, "endpoint_entries": 3}}
        guard.require_complete_fresh_replay(result, binding)
        self.assertEqual(guard.execution_contract(binding["source"])["fresh_official_replays_required"], 2)
        self.assertFalse(guard.execution_contract(binding["source"])["prior_probe_success_required"])

    def test_old_replay_credit_and_partial_coverage_are_rejected(self):
        binding = source_fixture()
        original = {"kernel_replay": {"module_count": 2, "requested_replay_count": 2,
                                     "accepted_unchanged_count": 0, "incomplete_count": 0},
                    "coverage": {"active_modules": 2, "mathematical_inputs": 5,
                                 "registered_projects": 1, "endpoint_entries": 3}}
        for parent, key, value in (
                ("kernel_replay", "accepted_unchanged_count", 1),
                ("kernel_replay", "requested_replay_count", 1),
                ("kernel_replay", "incomplete_count", 1),
                ("kernel_replay", "module_count", True),
                ("coverage", "endpoint_entries", 2)):
            with self.subTest(key=key):
                result = copy.deepcopy(original)
                result[parent][key] = value
                with self.assertRaises(ValueError):
                    guard.require_complete_fresh_replay(result, binding)

    def test_complete_synthetic_source_contract_is_accepted(self):
        binding = source_fixture()
        expected = binding["source"]["native_inputs"]["tools/verify.py"]["sha256"]
        with mock.patch.object(guard, "VERIFIER_SHA256", expected):
            self.assertEqual(guard.source_contract(binding), binding["source"])

    def test_a_missing_bound_module_cannot_lower_the_population(self):
        binding = source_fixture()
        source = binding["source"]
        source["source_modules_sha256"].pop("P196.Synthetic.Second")
        source["counts"]["active_modules"] = 1
        with self.assertRaises(ValueError):
            guard.source_contract(binding)

    def test_unbound_candidate_and_changed_fingerprint_are_rejected(self):
        for kind in ("candidate_commit", "candidate_tree", "fingerprint"):
            with self.subTest(kind=kind):
                binding = source_fixture()
                if kind == "fingerprint":
                    binding["source"]["tracked_fingerprint_sha256"] = "f" * 64
                else:
                    binding[kind] = None
                with self.assertRaises(ValueError):
                    guard.source_contract(binding)

    def test_boolean_or_unbounded_source_count_is_rejected(self):
        for value in (True, 0, 8193, None):
            with self.subTest(value=value):
                binding = source_fixture()
                binding["source"]["counts"]["active_modules"] = value
                with self.assertRaises(ValueError):
                    guard.source_contract(binding)

    def test_missing_root_authorization_stops_before_native_or_file_read(self):
        binding = source_fixture()
        with mock.patch.object(guard, "load_bound_input", return_value=(binding, {"synthetic": True})), \
             mock.patch.dict(os.environ, {}, clear=True), \
             mock.patch.object(guard, "read_file", side_effect=AssertionError("No authorization read expected")):
            with self.assertRaisesRegex(ValueError, "authorization remains unbound"):
                guard.authorize(Path("/synthetic/unbound.json"))

    def test_duplicate_and_nonfinite_json_are_rejected(self):
        for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":Infinity}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                guard.parse(raw)


    def test_literal_axiom_parser_requires_the_complete_endpoint_domain(self):
        raw = (b"'Synthetic.first' does not depend on any axioms\n"
               b"'Synthetic.second' depends on axioms: [propext,\n Classical.choice]\n")
        observed = literal.observed_axioms(raw, ["Synthetic.first", "Synthetic.second"])
        self.assertEqual(observed["Synthetic.first"], [])
        self.assertEqual(set(observed["Synthetic.second"]), {"propext", "Classical.choice"})

    def test_incomplete_duplicate_forbidden_or_warning_literal_output_rejects(self):
        for raw in (
                b"'Synthetic.first' does not depend on any axioms\n",
                b"'Synthetic.first' does not depend on any axioms\n'Synthetic.first' does not depend on any axioms\n",
                b"'Synthetic.first' depends on axioms: [sorryAx]\n'Synthetic.second' does not depend on any axioms\n",
                b"warning: synthetic warning\n'Synthetic.first' does not depend on any axioms\n'Synthetic.second' does not depend on any axioms\n"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                literal.observed_axioms(raw, ["Synthetic.first", "Synthetic.second"])


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    if not evidence.is_relative_to(runner_temp) or not evidence.is_dir():
        raise ValueError("Synthetic test results require the existing external evidence directory")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CompilerPolicyBoundaryTests)
    selected = [case.id() for case in suite]
    if len(selected) != EXPECTED_TESTS or len(set(selected)) != EXPECTED_TESTS:
        raise ValueError("Synthetic test discovery differs from its finite contract")
    with mock.patch.object(runtime.subprocess, "run",
                           side_effect=AssertionError("Synthetic tests cannot invoke subprocesses")):
        result = unittest.TextTestRunner(verbosity=2).run(suite)
    passed = (result.wasSuccessful() and result.testsRun == EXPECTED_TESTS
              and not result.skipped and not result.expectedFailures
              and not result.unexpectedSuccesses)
    value = {"schema": "p196.compiler-policy.synthetic-tests.v1",
             "synthetic_only": True, "network_calls": 0, "native_invocations": 0,
             "selected_tests": selected, "expected_count": EXPECTED_TESTS,
             "actual_count": result.testsRun, "status": "passed" if passed else "failed",
             "failures": [case.id() for case, _ in result.failures],
             "errors": [case.id() for case, _ in result.errors],
             "skips": [case.id() for case, _ in result.skipped],
             "expected_failures": [case.id() for case, _ in result.expectedFailures],
             "unexpected_successes": [case.id() for case in result.unexpectedSuccesses],
             "production_approval": False, "native_acceptance": False}
    with (evidence / "compiler-policy-tests.json").open("xb") as stream:
        stream.write(encoded(value))
        stream.flush()
        os.fsync(stream.fileno())
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
