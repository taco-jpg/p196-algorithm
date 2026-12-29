#!/usr/bin/env python3
"""Synthetic, local-only boundary tests. No native command or network call."""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import os
import selectors
import stat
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

EXPECTED_TESTS = 40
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



def progress_fixture(root, with_ledger=True, padding_bytes=0):
    import compilation_progress as progress
    repo, evidence = root / "repository", root / "evidence"
    cache = repo / "lean/.lake"
    (cache / "build/lib/lean/P196").mkdir(parents=True)
    evidence.mkdir()
    (cache / "build/lib/lean/P196/Synthetic.olean").write_bytes(b"synthetic cached object\n")
    (cache / "build/lib/lean/P196/Synthetic.trace").write_bytes(b"synthetic build trace\n")
    policy = runtime.compiler_policy()
    expected = {
        "schema_version": 2, "compiler_policy": policy, "toolchain": guard.TOOLCHAIN,
        "lean_commit": guard.LEAN_COMMIT, "checker_commit": guard.CHECKER_COMMIT,
        "lean_native_sha256": "1" * 64, "checker_native_sha256": "2" * 64,
        "verifier_sha256": guard.VERIFIER_SHA256,
        "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)",
    }
    runtime_key = {"toolchain": guard.TOOLCHAIN, "lean_commit": guard.LEAN_COMMIT,
                   "checker_commit": guard.CHECKER_COMMIT,
                   "lean_version": "synthetic Lean version; never invoked",
                   "lean_native": {"bytes": 11, "sha256": "1" * 64},
                   "checker_native": {"bytes": 22, "sha256": "2" * 64},
                   "compiler_policy": policy}
    binding_raw = encoded(expected)
    (cache / progress.RUNTIME_BINDING).write_bytes(binding_raw)
    ledger_raw = b'{"synthetic":"original ledger; never accepted"}\n'
    if with_ledger:
        (cache / progress.LEDGER).write_bytes(ledger_raw)
    census = progress.cache_census(cache)
    source = {"synthetic": "exact prior cache-source tuple"}
    if padding_bytes:
        source["synthetic_padding"] = "x" * padding_bytes
    marker = {"schema_version": 1, "source": source, "runtime": runtime_key,
              "contents": census,
              "native_acceptance": "not-asserted; inspect original full report and final receipt"}
    marker_raw = encoded(marker)
    (cache / progress.CACHE_MARKER).write_bytes(marker_raw)
    donor = copy.deepcopy(progress.DONOR)
    donor["runtime_key"] = runtime_key
    donor["marker"] = {"bytes": len(marker_raw), "sha256": hashlib.sha256(marker_raw).hexdigest()}
    values = {"source-before.json": {"cache_source": source},
              "runtime-preparation.json": {"replay_cache": {"expected": expected}}}
    return {"repo": repo, "evidence": evidence, "cache": cache, "donor": donor,
            "values": values, "marker_raw": marker_raw, "binding_raw": binding_raw,
            "ledger_raw": ledger_raw, "census": census, "policy": policy,
            "runtime_key": runtime_key}


def progress_receipt(fixture, staged):
    import compilation_progress as progress
    return {"schema_version": 1, "action": progress.ACTION,
            "native_verification": "not-run", "main_updated": False,
            "compiler_policy": fixture["policy"],
            "previous_marker": staged["preserved_originals"][progress.CACHE_MARKER],
            "policy_binding": {"bytes": 9, "sha256": "a" * 64, "git_blob": "b" * 40},
            "root_policy_authorization": {"bytes": 9, "sha256": "c" * 64, "git_blob": "d" * 40},
            "compilation_progress": {
                **staged, "donor": fixture["donor"],
                "donor_record_pins": {name: item["identity"]
                                     for name, item in fixture["donor"]["files"].items()}}}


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

        # Exercise the actual fresh sealer and binding-mode gate on owned inert DATA.
        # Source enumeration, file writes and control reads are fixture stubs only.
        import final_full_gate as full_gate
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-fresh-full-") as directory:
            base = Path(directory)
            repo, destination = base / "repository", base / "final-binding.json"
            repo.mkdir()
            controls = {"synthetic-control": {"bytes": 1, "sha256": "f" * 64}}
            with mock.patch.object(guard, "VERIFIER_SHA256", expected), \
                 mock.patch.object(full_gate, "source_state", return_value=binding["source"]), \
                 mock.patch.object(full_gate, "control_identity", return_value=controls), \
                 mock.patch.object(full_gate, "write_new") as output, \
                 mock.patch.dict(os.environ, {}, clear=True):
                sealed = full_gate.seal(repo, binding["candidate_commit"],
                                        binding["candidate_tree"], destination, guard.CACHE_EPOCH)
                self.assertEqual(sealed["compiler_policy_execution"],
                                 guard.execution_contract(binding["source"], guard.MODE))
                self.assertFalse(sealed["compiler_policy_execution"]["cache_restore_allowed"])
                self.assertEqual(sealed["compiler_policy_execution"]["fresh_official_replays_required"], 2)
                output.assert_called_once_with(destination, sealed)
                with mock.patch.object(full_gate, "strict_json", return_value=sealed):
                    self.assertEqual(full_gate.load_binding(destination), sealed)
                continued = copy.deepcopy(sealed)
                continued["compiler_policy_execution"] = guard.execution_contract(
                    continued["source"], guard.PROGRESS_MODE)
                with mock.patch.object(full_gate, "strict_json", return_value=continued):
                    self.assertEqual(full_gate.load_binding(destination), continued)
                for field in ("donor", "source_state_sha256", "fresh_official_replays_required"):
                    malformed = copy.deepcopy(continued)
                    malformed["compiler_policy_execution"].pop(field)
                    with self.subTest(missing_progress_field=field), \
                         mock.patch.object(full_gate, "strict_json", return_value=malformed), \
                         self.assertRaisesRegex(ValueError, "Complete current source or explicit compiler policy differs"):
                        full_gate.load_binding(destination)
                for mode in (guard.PROGRESS_MODE, None, "fresh-project-cache-with-fallback"):
                    bad = copy.deepcopy(sealed)
                    bad["compiler_policy_execution"]["mode"] = mode
                    with self.subTest(mode=mode), \
                         mock.patch.object(full_gate, "strict_json", return_value=bad), \
                         self.assertRaisesRegex(ValueError, "Complete current source or explicit compiler policy differs"):
                        full_gate.load_binding(destination)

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

        # Actual complete source-contract boundary; no repository or native command.
        binding = source_fixture()
        source = binding["source"]
        expected_verifier = source["native_inputs"]["tools/verify.py"]["sha256"]
        tracked = source["tracked_inventory"]
        empty = {"mode": "100644", "blob": hashlib.sha1(b"blob 0\0").hexdigest(),
                 "bytes": 0, "sha256": hashlib.sha256(b"").hexdigest()}
        for index in range(65536 - len(tracked)):
            tracked["research/synthetic-capacity/file-" + str(index) + ".txt"] = empty.copy()
        source["counts"]["tracked_files"] = len(tracked)
        source["tracked_fingerprint_sha256"] = guard.fingerprint(tracked)
        self.assertEqual(len(tracked), 65536)
        with mock.patch.object(guard, "VERIFIER_SHA256", expected_verifier):
            self.assertIs(guard.source_contract(binding), source)
            exact_fingerprint = source["tracked_fingerprint_sha256"]
            source["tracked_fingerprint_sha256"] = "f" * 64
            with self.assertRaisesRegex(ValueError, "Complete source-map fingerprints differ"):
                guard.source_contract(binding)
            source["tracked_fingerprint_sha256"] = exact_fingerprint
            boundary_path = "research/synthetic-capacity/file-0.txt"
            tracked[boundary_path]["mode"] = "160000"
            source["tracked_fingerprint_sha256"] = guard.fingerprint(tracked)
            with self.assertRaisesRegex(ValueError, "complete tracked-source tuple"):
                guard.source_contract(binding)
            tracked[boundary_path]["mode"] = "100644"
            tracked["research/synthetic-capacity/one-over.txt"] = empty.copy()
            source["counts"]["tracked_files"] = len(tracked)
            source["tracked_fingerprint_sha256"] = guard.fingerprint(tracked)
            self.assertEqual(len(tracked), 65537)
            with self.assertRaisesRegex(ValueError, "Source population is not bounded"):
                guard.source_contract(binding)


    def test_missing_root_authorization_stops_before_native_or_file_read(self):
        binding = source_fixture()
        with mock.patch.object(guard, "load_bound_input", return_value=(binding, {"synthetic": True})), \
             mock.patch.dict(os.environ, {}, clear=True), \
             mock.patch.object(guard, "read_file", side_effect=AssertionError("No authorization read expected")):
            with self.assertRaisesRegex(ValueError, "authorization remains unbound"):
                guard.authorize(Path("/synthetic/unbound.json"))

        # Exercise the exact assembly and transport predicates using synthetic DATA and
        # mocked file/provider bindings. No real authority, source or native read.
        import compilation_progress as progress
        pin = {"bytes": 1, "sha256": "a" * 64, "git_blob": "b" * 40}
        now = guard.datetime.datetime.now(guard.datetime.timezone.utc)
        branch = "refs/heads/maintenance/subject-migration-final-synthetic-fence"
        for mode in (guard.MODE, guard.PROGRESS_MODE):
            bound = source_fixture()
            bound["runtime_contract"] = {"compiler_policy": runtime.compiler_policy()}
            bound["compiler_policy_execution"] = guard.execution_contract(bound["source"], mode)
            for fence, transport_fence in ((16, 21), (17, 21), (18, 21), (19, 20), (19, 21), (19, 22), (20, 21), (20, 22), (20, 23), (21, 22), (21, 23), (21, 24), (22, 23), (22, 24), (22, 25), (23, 24), (23, 25), (23, 26), (24, 25), (24, 26), (25, 26), (25, 27), (26, 27), (26, 28), (26, 29), (27, 28), (27, 29), (28, 30), (29, 30), (29, 31), (29, 32), (30, 31), (32, 34), (32, 35), (33, 34), (33, 35), (33, 36), (34, 35)):
                with self.subTest(mode=mode, fence=fence, transport_fence=transport_fence):
                    auth = {
                        "schema": "p196.compiler-policy.complete-current-full-authorization.v1",
                        "status": ("ROOT_AUTHORIZED_SINGLE_SAME_POLICY_FULL_CONTINUATION"
                                   if mode == guard.PROGRESS_MODE else
                                   "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT"),
                        "executor": "830",
                        "assembly_task": "p196-final-physical-migration-union-assembly-20261225",
                        "assembly_fence": fence, "mode": mode, "binding": pin,
                        "transport_task": "p196-final-immutable-base-transport-closure-20261225",
                        "transport_fence": transport_fence,
                        "candidate": {"commit": bound["candidate_commit"], "tree": bound["candidate_tree"]},
                        "source_state_sha256": guard.fingerprint(bound["source"]),
                        "expected_counts": bound["source"]["counts"],
                        "compiler_policy": bound["runtime_contract"]["compiler_policy"],
                        "single_run": True, "attempt": 1, "native_acceptance": False,
                        "cache_restore_allowed": mode == guard.PROGRESS_MODE,
                        "prior_probe_success_required": False, "branch": branch,
                        "root_source_approval": pin, "root_input_approval": pin,
                        "not_before_utc": (now - guard.datetime.timedelta(minutes=1)).isoformat(),
                        "execution_expires_at_utc": (now + guard.datetime.timedelta(minutes=5)).isoformat(),
                        "lease_receipts_are_separate": True,
                    }
                    body = encoded(auth)
                    info = {"bytes": len(body), "sha256": hashlib.sha256(body).hexdigest(),
                            "git_blob": hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()}
                    env = {
                        "P196_COMPILER_POLICY_AUTHORIZATION_SHA256": info["sha256"],
                        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": guard.REPOSITORY,
                        "GITHUB_REF": branch, "GITHUB_EVENT_NAME": "push",
                        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "123",
                        "GITHUB_SHA": "3" * 40,
                        "P196_CANDIDATE_COMMIT": bound["candidate_commit"],
                        "P196_CANDIDATE_TREE": bound["candidate_tree"],
                    }
                    with mock.patch.object(guard, "load_bound_input", return_value=(bound, pin)), \
                         mock.patch.object(guard, "read_file", return_value=(info, body)), \
                         mock.patch.dict(os.environ, env, clear=True), \
                         mock.patch.object(progress, "require_authorized") as continuation_gate:
                        if fence == 33 and transport_fence == 35:
                            self.assertEqual(guard.authorize(Path("/synthetic/binding.json")), (bound, pin, info))
                            self.assertEqual(continuation_gate.call_count, int(mode == guard.PROGRESS_MODE))
                            stale_auth = copy.deepcopy(auth)
                            stale_auth["executor"] = "301"
                            stale_body = encoded(stale_auth)
                            stale_info = {"bytes": len(stale_body), "sha256": hashlib.sha256(stale_body).hexdigest(),
                                          "git_blob": hashlib.sha1(b"blob " + str(len(stale_body)).encode() + b"\0" + stale_body).hexdigest()}
                            with mock.patch.object(guard, "read_file", return_value=(stale_info, stale_body)), \
                                 mock.patch.dict(os.environ, {"P196_COMPILER_POLICY_AUTHORIZATION_SHA256": stale_info["sha256"]}):
                                with self.assertRaisesRegex(ValueError, "Root authority does not bind"):
                                    guard.authorize(Path("/synthetic/binding.json"))
                            self.assertEqual(continuation_gate.call_count, int(mode == guard.PROGRESS_MODE))
                        else:
                            with self.assertRaisesRegex(ValueError, "Root authority does not bind"):
                                guard.authorize(Path("/synthetic/binding.json"))
                            continuation_gate.assert_not_called()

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

        # Three real file-backed current literal receipts, with no compiler invocation.
        with tempfile.TemporaryDirectory() as name:
            base = Path(name)
            root, evidence = base / "repository", base / "evidence"
            (root / "lean").mkdir(parents=True); evidence.mkdir()
            candidate = {"commit": "a" * 40, "tree": "b" * 40}
            provider = {"GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "1"}
            rows, saved = [], {}
            for number, label in enumerate(("incoming", "twelve", "fourteen"), 1):
                endpoint = "Synthetic." + label
                command = ["lake", "env", "lean", "-j1", "$ROOT/audits/" + label + ".lean"]
                spec = {"endpoint": endpoint, "command": command}
                rows.append({"source": spec})
                phase_name = "fresh-" + label + "-full-type-audit"
                log_raw = ("'" + endpoint + "' depends on axioms: [propext, Classical.choice, Quot.sound]\n").encode()
                (evidence / (phase_name + ".log")).write_bytes(log_raw)
                phase = {
                    "schema_version": 1, "status": "passed", "phase": phase_name,
                    "argv_exact": True,
                    "argv": ["lake", "env", "lean", str(root / ("audits/" + label + ".lean"))],
                    "cwd": str(root / "lean"), "returncode": 0, "runner_exit_code": 0,
                    "interruption_signal": None, "timeout_seconds": 270, "run": provider,
                    "source": candidate,
                    "started_at": "2026-01-01T00:00:0" + str(number * 2) + "+00:00",
                    "finished_at": "2026-01-01T00:00:0" + str(number * 2 + 1) + "+00:00",
                    "log": {"path": phase_name + ".log", "bytes": len(log_raw),
                            "sha256": hashlib.sha256(log_raw).hexdigest(), "stream_bytes": len(log_raw),
                            "stream_sha256": hashlib.sha256(log_raw).hexdigest(),
                            "file_fsync_succeeded": True, "finalization": "completed"}}
                (evidence / (phase_name + ".json")).write_bytes(encoded(phase))
                saved[label] = phase
            receipt = {"prior_literal_audits": rows}
            def observed():
                return literal.fresh_prior_after(
                    root, evidence, provider, candidate, receipt,
                    "2026-01-01T00:00:00+00:00", "2026-01-01T00:00:08+00:00")
            self.assertEqual(len(observed()), 3)
            self.assertTrue(all(row["fresh_execution"] for row in observed()))
            self.assertTrue(all(row["new_compiler_policy_replay_credit"] == 0 for row in observed()))
            for field, wrong in (("returncode", 1), ("runner_exit_code", False),
                                 ("source", {"commit": "c" * 40, "tree": "b" * 40}),
                                 ("run", {"GITHUB_RUN_ID": "122", "GITHUB_RUN_ATTEMPT": "1"}),
                                 ("argv", ["lake", "env", "lean", "-j1", str(root / "audits/twelve.lean")]),
                                 ("started_at", "2025-12-31T23:59:59+00:00"),
                                 ("timeout_seconds", 271)):
                with self.subTest(literal_field=field):
                    phase = copy.deepcopy(saved["twelve"]); phase[field] = wrong
                    path = evidence / "fresh-twelve-full-type-audit.json"
                    path.write_bytes(encoded(phase))
                    with self.assertRaises(ValueError):
                        observed()
                    path.write_bytes(encoded(saved["twelve"]))
            absent = evidence / "fresh-fourteen-full-type-audit.json"
            absent.unlink()
            with self.assertRaises(FileNotFoundError):
                observed()




        # Full22: exact source tuples and owned file-backed fifth phase; no native execution.
        spec = literal.FULL22_AUDIT
        self.assertEqual((spec["argument_counts"], spec["full_endpoint_count"],
                          spec["anonymous_examples_required"], spec["axiom_queries_required"]),
                         ([22], 1, 1, 1))
        rows = [spec["source"], spec["registry"], *spec["dependencies"], spec]
        tracked = {r["path"]: {"mode": r["mode"], "blob": r["identity"]["git_blob"],
                   "bytes": r["identity"]["bytes"], "sha256": r["identity"]["sha256"]} for r in rows}
        self.assertEqual(literal.full22_source({"tracked_inventory": tracked}), spec)
        for row in rows:
            for field, wrong in (("mode", "100755"), ("blob", "0" * 40),
                                 ("bytes", row["identity"]["bytes"] + 1), ("sha256", "0" * 64)):
                with self.subTest(full22_source=row["path"], field=field):
                    changed = copy.deepcopy(tracked); changed[row["path"]][field] = wrong
                    with self.assertRaises(ValueError):
                        literal.full22_source({"tracked_inventory": changed})
            changed = copy.deepcopy(tracked); del changed[row["path"]]
            with self.assertRaises(ValueError):
                literal.full22_source({"tracked_inventory": changed})
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-full22-") as name:
            base = Path(name); root, evidence = base / "repository", base / "evidence"
            (root / "lean").mkdir(parents=True); evidence.mkdir()
            candidate = {"commit": "a" * 40, "tree": "b" * 40}
            provider = {"GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "1"}
            endpoint = spec["endpoints"][0]
            raw = ("'" + endpoint + "' depends on axioms: [propext, Classical.choice, Quot.sound]\n").encode()
            log_path, phase_path = (evidence / (spec["phase"] + s) for s in (".log", ".json"))
            log_path.write_bytes(raw)
            phase = {"schema_version": 1, "status": "passed", "phase": spec["phase"],
                "argv_exact": True,
                "argv": [t.replace("$ROOT/", str(root) + "/") for t in spec["command"]],
                "cwd": str(root / "lean"), "returncode": 0, "runner_exit_code": 0,
                "interruption_signal": None, "timeout_seconds": 270, "run": provider,
                "source": candidate, "started_at": "2026-01-01T00:00:40+00:00",
                "finished_at": "2026-01-01T00:00:41+00:00",
                "log": {"path": spec["phase"] + ".log", "bytes": len(raw),
                        "sha256": hashlib.sha256(raw).hexdigest(), "stream_bytes": len(raw),
                        "stream_sha256": hashlib.sha256(raw).hexdigest(),
                        "file_fsync_succeeded": True, "finalization": "completed"}}
            def full22_result():
                return literal.full22_after(root, evidence, provider, candidate,
                    "2026-01-01T00:00:08+00:00", "2026-01-01T00:00:02+00:00")
            phase_path.write_bytes(encoded(phase))
            result = full22_result()
            self.assertEqual(result["source"], spec)
            self.assertEqual(result["full_type_argument_count"], 22)
            self.assertTrue(result["fresh_execution"])
            self.assertEqual(result["new_compiler_policy_replay_credit"], 0)
            self.assertEqual(set(result["observed_axioms"][endpoint]), literal.ALLOWED)
            exact_cap = copy.deepcopy(phase); exact_cap["finished_at"] = "2026-01-01T00:05:02+00:00"
            phase_path.write_bytes(encoded(exact_cap))
            self.assertTrue(full22_result()["fresh_execution"])
            for field, wrong in (("returncode", 1), ("runner_exit_code", False),
                                 ("status", "running"), ("phase", "one-low-full-type-audit"),
                                 ("source", {"commit": "c" * 40, "tree": "b" * 40}),
                                 ("run", {"GITHUB_RUN_ID": "122", "GITHUB_RUN_ATTEMPT": "1"}),
                                 ("argv", phase["argv"] + ["-j1"]), ("timeout_seconds", 271),
                                 ("started_at", "2026-01-01T00:00:07+00:00"),
                                 ("finished_at", "2026-01-01T00:00:39+00:00"),
                                 ("finished_at", "2026-01-01T00:05:02.000001+00:00"),
                                 ("interruption_signal", 15)):
                with self.subTest(full22_phase=field, value=wrong):
                    changed = copy.deepcopy(phase); changed[field] = wrong
                    phase_path.write_bytes(encoded(changed))
                    with self.assertRaises(ValueError):
                        full22_result()
            for field, wrong in (("bytes", len(raw) + 1), ("sha256", "0" * 64),
                                 ("stream_bytes", len(raw) - 1), ("stream_sha256", "0" * 64),
                                 ("file_fsync_succeeded", False), ("finalization", "interrupted")):
                with self.subTest(full22_log=field):
                    changed = copy.deepcopy(phase); changed["log"][field] = wrong
                    phase_path.write_bytes(encoded(changed))
                    with self.assertRaises(ValueError):
                        full22_result()
            phase_path.write_bytes(encoded(phase)); log_path.unlink()
            with self.assertRaises(FileNotFoundError):
                full22_result()
            log_path.write_bytes(raw); phase_path.unlink()
            with self.assertRaises(FileNotFoundError):
                full22_result()


    def test_incomplete_duplicate_forbidden_or_warning_literal_output_rejects(self):
        for raw in (
                b"'Synthetic.first' does not depend on any axioms\n",
                b"'Synthetic.first' does not depend on any axioms\n'Synthetic.first' does not depend on any axioms\n",
                b"'Synthetic.first' depends on axioms: [sorryAx]\n'Synthetic.second' does not depend on any axioms\n",
                b"warning: synthetic warning\n'Synthetic.first' does not depend on any axioms\n'Synthetic.second' does not depend on any axioms\n"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                literal.observed_axioms(raw, ["Synthetic.first", "Synthetic.second"])


    def test_progress_contract_preserves_complete_fresh_replay_and_exact_donor(self):
        import compilation_progress as progress
        binding = source_fixture()
        contract = guard.execution_contract(binding["source"], guard.PROGRESS_MODE)
        self.assertEqual(contract["donor"], progress.DONOR)
        self.assertEqual(contract["fresh_official_replays_required"], 2)
        self.assertEqual(contract["accepted_unchanged_count_required"], 0)
        self.assertFalse(contract["inherited_replay_acceptance"])
        self.assertFalse(contract["cache_fallback_allowed"])
        with self.assertRaises(ValueError):
            guard.execution_contract(binding["source"], "arbitrary-cache-reuse")

        # Exercise the actual donor reader on complete owned synthetic records.
        original = source_fixture()
        original.update(
            runtime_contract={"compiler_policy": runtime.compiler_policy()},
            native_command=["synthetic full verifier; never executed"],
            cache_epoch=guard.CACHE_EPOCH,
            compiler_policy_execution=copy.deepcopy(progress.DONOR_BOUND_EXECUTION),
            control_files={name: {"bytes": 1, "sha256": "a" * 64}
                           for name in guard.CONTROL_NAMES})
        expected_donor_execution = copy.deepcopy(original["compiler_policy_execution"])
        expected_donor_execution["source_state_sha256"] = guard.fingerprint(original["source"])
        expected_donor_execution["fresh_official_replays_required"] = original["source"]["counts"]["active_modules"]
        original["compiler_policy_execution"] = copy.deepcopy(expected_donor_execution)
        for name, transition in (("compiler_policy_transition.py", progress.POLICY_FENCE_TRANSITION),
                                 ("final_full_gate.py", progress.GATE_MODE_TRANSITION)):
            original["control_files"][name] = copy.deepcopy(transition["before"])
        continued = copy.deepcopy(original)
        for name, transition in (("compiler_policy_transition.py", progress.POLICY_FENCE_TRANSITION),
                                 ("final_full_gate.py", progress.GATE_MODE_TRANSITION)):
            continued["control_files"][name] = copy.deepcopy(transition["after"])
        config = copy.deepcopy(progress.DONOR)
        config["candidate"] = {"commit": original["candidate_commit"],
                               "tree": original["candidate_tree"]}
        config["source_counts"] = original["source"]["counts"]
        provider = {
            "GITHUB_SHA": config["controller_commit"], "GITHUB_RUN_ID": config["run_id"],
            "GITHUB_RUN_ATTEMPT": str(config["attempt"]),
            "GITHUB_REPOSITORY": guard.REPOSITORY, "GITHUB_JOB": "native",
            "P196_CANDIDATE_COMMIT": original["candidate_commit"],
            "P196_CANDIDATE_TREE": original["candidate_tree"]}
        prepared = {"status": "tools-prepared", "compiler_policy": runtime.compiler_policy(),
                    "replay_cache": {"action": "fresh-ledger-required",
                                     "previous_binding_matches": False},
                    "compiler_policy_transition": {"inherited_replay_acceptance": False}}

        def owned_pin(raw):
            return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                    "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

        values = {
            "final-binding.json": original,
            "cache-source-check.json": {"synthetic": "complete unused donor preflight"},
            "source-before.json": {
                "status": "ready-for-full-verification",
                "source": {key: value for key, value in original["source"].items()
                           if key not in ("tracked_inventory", "native_inputs",
                                          "mathematical_inputs", "source_modules_sha256")},
                "runtime": config["runtime_key"],
                "runtime_receipt": {key: owned_pin(encoded(prepared))[key]
                                    for key in ("bytes", "sha256")},
                "provider_context": provider},
            "runtime-preparation.json": prepared,
            "canonical-verification.json": {
                "run": provider, "status": "timed-out", "returncode": -9,
                "runner_exit_code": 124, "timeout_seconds": 18480, "interruption_signal": None},
            "cache-save-phase.json": {
                "run": provider, "status": "passed", "returncode": 0,
                "runner_exit_code": 0, "interruption_signal": None},
            "final-verification.json": {
                "status": "incomplete", "mode": "full", "source_commit": original["candidate_commit"],
                "source_modules_sha256": original["source"]["source_modules_sha256"],
                "phases": {"rules": {"status": "passed"}}},
            "cache-save-guard.json": {
                "status": "source-bound-progress-preserved", "marker": config["marker"],
                "native_acceptance": "not-asserted"},
            "job-outcomes.json": {"steps": {"cache_save": {"outcome": "success"},
                                            "canonical_gate": {"outcome": "failure"}}},
        }
        verifier = original["source"]["native_inputs"]["tools/verify.py"]["sha256"]
        for mutation in (None, "member-count", "member-status", "report-status",
                         "report-phase", "phase-success", "cache-acceptance", "old-ledger-match"):
            selected = copy.deepcopy(values)
            if mutation == "report-status":
                selected["final-verification.json"]["status"] = "passed"
            elif mutation == "report-phase":
                selected["final-verification.json"]["phases"]["build"] = {"status": "passed"}
            elif mutation == "phase-success":
                selected["canonical-verification.json"]["runner_exit_code"] = 0
            elif mutation == "cache-acceptance":
                selected["cache-save-guard.json"]["native_acceptance"] = True
            elif mutation == "old-ledger-match":
                selected["runtime-preparation.json"]["replay_cache"]["previous_binding_matches"] = True
                selected["source-before.json"]["runtime_receipt"] = {
                    key: owned_pin(encoded(selected["runtime-preparation.json"]))[key]
                    for key in ("bytes", "sha256")}
            members = [
                {"path": item["original_member"], "complete_body": owned_pin(encoded(selected[name])),
                 "member_read_status": "COMPLETE_SIZE_CRC_HASH_READBACK"}
                for name, item in config["files"].items() if item["original_member"] is not None]
            members.extend({"path": "synthetic-unused-" + str(i),
                            "complete_body": owned_pin(b""),
                            "member_read_status": "COMPLETE_SIZE_CRC_HASH_READBACK"}
                           for i in range(58 - len(members)))
            selected["member-inventory.json"] = {
                "status": "COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY",
                "regular_members": 57 if mutation == "member-count" else 58, "members": members}
            if mutation == "member-status":
                members[0]["member_read_status"] = "PARTIAL"
            owned = {name: encoded(value) for name, value in selected.items()}
            expected = copy.deepcopy(config)
            expected["files"] = {
                name: {"identity": owned_pin(owned[name]), "original_member": item["original_member"]}
                for name, item in config["files"].items()}

            def read_owned(path, maximum, keep=False):
                raw = owned[Path(path).name]
                self.assertLessEqual(len(raw), maximum)
                return owned_pin(raw), raw if keep else None

            with self.subTest(donor_mutation=mutation), \
                 mock.patch.object(progress, "DONOR", expected), \
                 mock.patch.object(progress, "DONOR_BOUND_EXECUTION", expected_donor_execution), \
                 mock.patch.object(progress, "read_file", side_effect=read_owned), \
                 mock.patch.object(guard, "VERIFIER_SHA256", verifier):
                if mutation is None:
                    observed, pins = progress.load_donor(continued)
                    self.assertEqual(observed, selected)
                    self.assertEqual(pins, {name: owned_pin(raw) for name, raw in owned.items()})
                else:
                    with self.assertRaises(ValueError):
                        progress.load_donor(continued)

    def test_progress_metadata_selector_is_exact_and_read_only(self):
        import compilation_progress as progress
        import cache_metadata_preflight as metadata
        self.assertEqual(metadata.REF, progress.DONOR["ref"])
        self.assertEqual(metadata.KEY, progress.DONOR["cache_key"])
        self.assertEqual(metadata.MAX_RESPONSE, 1024 * 1024)
        self.assertEqual(metadata.HTTP_SECONDS, 15)
        self.assertEqual(metadata.WORK_SECONDS, 40)
        query = metadata.urllib.parse.parse_qs(metadata.urllib.parse.urlparse(metadata.URL).query)
        self.assertEqual(query, {"key": [metadata.KEY], "ref": [metadata.REF],
                                 "per_page": ["100"], "page": ["1"]})

        workflow = (Path(__file__).resolve().parent / "workflow.yml.in").read_text(encoding="utf-8")
        self.assertIn("P196_COMPILER_EXECUTION_MODE: same-policy-build-progress", workflow)
        self.assertEqual(workflow.count("uses: actions/cache/restore@v4"), 1)
        self.assertIn("          key: " + progress.DONOR["cache_key"] + "\n", workflow)
        self.assertIn("          fail-on-cache-miss: true\n", workflow)
        self.assertNotIn("restore-keys:", workflow)
        self.assertIn("--timeout 45 cache-metadata-phase --", workflow)
        self.assertIn("P196_RESTORED_CACHE_HIT: ${{ steps.cache_restore.outputs.cache-hit }}", workflow)
        self.assertIn("P196_RESTORED_CACHE_KEY: ${{ steps.cache_restore.outputs.cache-matched-key }}", workflow)
        self.assertLess(workflow.index("id: control_integrity"), workflow.index("cache-metadata-phase"))
        self.assertLess(workflow.index("cache-metadata-phase"), workflow.index("id: candidate_checkout"))
        self.assertLess(workflow.index("id: candidate_checkout"), workflow.index("id: cache_restore"))
        self.assertLess(workflow.index("id: cache_restore"), workflow.index("id: cache_guard"))
        self.assertEqual(sum(int(line.split(": ", 1)[1]) for line in workflow.splitlines()
                             if line.startswith("        timeout-minutes: ")), 360)
        self.assertIn("    timeout-minutes: 360\n", workflow)

    def test_progress_stage_preserves_all_original_metadata_before_retirement(self):
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
            fixture = progress_fixture(Path(name))
            with mock.patch.object(progress, "DONOR", fixture["donor"]):
                staged = progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
            self.assertEqual((fixture["evidence"] / "progress-restored-cache-marker.json").read_bytes(),
                             fixture["marker_raw"])
            self.assertEqual((fixture["evidence"] / ("progress-restored-" + progress.RUNTIME_BINDING)).read_bytes(),
                             fixture["binding_raw"])
            self.assertEqual((fixture["evidence"] / ("progress-restored-" + progress.LEDGER)).read_bytes(),
                             fixture["ledger_raw"])
            for leaf in (progress.CACHE_MARKER, progress.RUNTIME_BINDING, progress.LEDGER):
                self.assertFalse((fixture["cache"] / leaf).exists())
            self.assertEqual(progress.cache_census(fixture["cache"], False),
                             progress.build_only(fixture["census"]))
            self.assertFalse(staged["inherited_replay_acceptance"])
            self.assertFalse(staged["native_acceptance"])

    def test_progress_stage_without_old_ledger_retains_exact_absence(self):
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
            fixture = progress_fixture(Path(name), with_ledger=False)
            with mock.patch.object(progress, "DONOR", fixture["donor"]):
                staged = progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
            self.assertEqual(staged["retired_metadata"], [progress.RUNTIME_BINDING, progress.CACHE_MARKER])
            self.assertNotIn(progress.LEDGER, staged["preserved_originals"])
            self.assertFalse((fixture["evidence"] / ("progress-restored-" + progress.LEDGER)).exists())

    def test_progress_wrong_marker_is_retained_but_cannot_retire_metadata(self):
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
            fixture = progress_fixture(Path(name))
            observed = fixture["marker_raw"] + b"\n"
            (fixture["cache"] / progress.CACHE_MARKER).write_bytes(observed)
            with mock.patch.object(progress, "DONOR", fixture["donor"]), self.assertRaises(ValueError):
                progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
            self.assertEqual((fixture["evidence"] / "progress-restored-cache-marker.json").read_bytes(), observed)
            self.assertEqual((fixture["cache"] / progress.RUNTIME_BINDING).read_bytes(), fixture["binding_raw"])
            self.assertEqual((fixture["cache"] / progress.LEDGER).read_bytes(), fixture["ledger_raw"])

    def test_progress_complete_file_mode_and_directory_changes_reject(self):
        import compilation_progress as progress
        for changed in ("bytes", "mode", "directory"):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
                fixture = progress_fixture(Path(name))
                leaf = fixture["cache"] / "build/lib/lean/P196/Synthetic.olean"
                if changed == "bytes":
                    leaf.write_bytes(b"changed synthetic cached bytes\n")
                elif changed == "mode":
                    leaf.chmod(0o755)
                else:
                    (fixture["cache"] / "build/unlisted-empty-directory").mkdir()
                with mock.patch.object(progress, "DONOR", fixture["donor"]), self.assertRaises(ValueError):
                    progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
                self.assertTrue((fixture["cache"] / progress.CACHE_MARKER).exists())
                self.assertTrue((fixture["cache"] / progress.RUNTIME_BINDING).exists())
                self.assertTrue((fixture["cache"] / progress.LEDGER).exists())


    def test_progress_census_rejects_symlinks_and_untransported_root_entries(self):
        import compilation_progress as progress
        for changed in ("symlink", "untransported"):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
                fixture = progress_fixture(Path(name))
                if changed == "symlink":
                    leaf = fixture["cache"] / "build/lib/lean/P196/Synthetic.olean"
                    leaf.unlink()
                    leaf.symlink_to(fixture["cache"] / progress.RUNTIME_BINDING)
                else:
                    (fixture["cache"] / "unexpected.txt").write_bytes(b"untransported synthetic file\n")
                with self.assertRaises(ValueError):
                    progress.cache_census(fixture["cache"])

    def test_progress_census_file_and_byte_bounds_are_enforced(self):
        import compilation_progress as progress
        for field in ("MAX_CACHE_FILES", "MAX_CACHE_FILE_BYTES", "MAX_CACHE_TOTAL_BYTES"):
            with self.subTest(field=field), tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
                fixture = progress_fixture(Path(name))
                with mock.patch.object(progress, field, 1), self.assertRaises(ValueError):
                    progress.cache_census(fixture["cache"])
                self.assertTrue((fixture["cache"] / progress.CACHE_MARKER).exists())

    def test_progress_retention_failure_precedes_any_metadata_removal(self):
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
            fixture = progress_fixture(Path(name))
            original_retain = progress.retain
            def fail_runtime_binding(directory, leaf, raw):
                if leaf == "progress-restored-" + progress.RUNTIME_BINDING:
                    raise OSError("synthetic evidence retention failure")
                return original_retain(directory, leaf, raw)
            with mock.patch.object(progress, "DONOR", fixture["donor"]), \
                 mock.patch.object(progress, "retain", side_effect=fail_runtime_binding), \
                 self.assertRaises(OSError):
                progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
            for leaf in (progress.CACHE_MARKER, progress.RUNTIME_BINDING, progress.LEDGER):
                self.assertTrue((fixture["cache"] / leaf).is_file())

    def test_progress_compact_preflight_does_not_embed_large_original_marker(self):
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
            fixture = progress_fixture(Path(name), padding_bytes=1024 * 1024 + 1)
            self.assertGreater(len(fixture["marker_raw"]), 1024 * 1024)
            with mock.patch.object(progress, "DONOR", fixture["donor"]):
                staged = progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
                receipt = progress_receipt(fixture, staged)
                body = encoded(receipt)
                self.assertLess(len(body), 1024 * 1024)
                self.assertEqual(set(receipt["previous_marker"]), {"bytes", "sha256", "git_blob"})
                expected = progress.retained_progress(fixture["evidence"], receipt, {
                    "runtime_contract": {"compiler_policy": fixture["policy"]}})
                self.assertEqual(expected, progress.build_only(fixture["census"]))

    def test_progress_runtime_preflight_requires_build_only_and_retained_originals(self):
        import compilation_progress as progress
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
            fixture = progress_fixture(Path(name))
            with mock.patch.object(progress, "DONOR", fixture["donor"]):
                staged = progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
                receipt = progress_receipt(fixture, staged)
                (fixture["evidence"] / "cache-source-check.json").write_bytes(encoded(receipt))
                binding = {"runtime_contract": {"compiler_policy": fixture["policy"]}}
                result = progress.runtime_preflight(
                    fixture["repo"], fixture["evidence"], binding,
                    receipt["policy_binding"], receipt["root_policy_authorization"], fixture["policy"])
                self.assertEqual(result["status"], progress.RUNTIME_STATUS)
                self.assertFalse(result["inherited_replay_acceptance"])
                self.assertFalse(result["native_acceptance"])

    def test_progress_runtime_rejects_reintroduced_marker_binding_or_ledger(self):
        import compilation_progress as progress
        for leaf in (progress.CACHE_MARKER, progress.RUNTIME_BINDING, progress.LEDGER):
            with self.subTest(leaf=leaf), tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name:
                fixture = progress_fixture(Path(name))
                with mock.patch.object(progress, "DONOR", fixture["donor"]):
                    staged = progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
                    receipt = progress_receipt(fixture, staged)
                    (fixture["evidence"] / "cache-source-check.json").write_bytes(encoded(receipt))
                    (fixture["cache"] / leaf).write_bytes(b"synthetic old metadata returned\n")
                    with self.assertRaises(ValueError):
                        progress.runtime_preflight(
                            fixture["repo"], fixture["evidence"],
                            {"runtime_contract": {"compiler_policy": fixture["policy"]}},
                            receipt["policy_binding"], receipt["root_policy_authorization"], fixture["policy"])


    def test_progress_relation_rejects_changed_source_runtime_or_unchanged_control(self):
        import compilation_progress as progress
        original = source_fixture()
        original.update(
            runtime_contract={"compiler_policy": runtime.compiler_policy()},
            native_command=["synthetic unchanged full command"],
            cache_epoch=guard.CACHE_EPOCH,
            compiler_policy_execution=copy.deepcopy(progress.DONOR_BOUND_EXECUTION),
            control_files={name: {"bytes": 1, "sha256": "a" * 64} for name in guard.CONTROL_NAMES})
        expected_donor_execution = copy.deepcopy(original["compiler_policy_execution"])
        expected_donor_execution["source_state_sha256"] = guard.fingerprint(original["source"])
        expected_donor_execution["fresh_official_replays_required"] = original["source"]["counts"]["active_modules"]
        original["compiler_policy_execution"] = copy.deepcopy(expected_donor_execution)
        policy_name = "compiler_policy_transition.py"
        original["control_files"][policy_name] = copy.deepcopy(progress.POLICY_FENCE_TRANSITION["before"])
        gate_name = "final_full_gate.py"
        original["control_files"][gate_name] = copy.deepcopy(progress.GATE_MODE_TRANSITION["before"])
        current = copy.deepcopy(original)
        current["compiler_policy_execution"] = guard.execution_contract(current["source"], guard.PROGRESS_MODE)
        current["control_files"][policy_name] = copy.deepcopy(progress.POLICY_FENCE_TRANSITION["after"])
        current["control_files"][gate_name] = copy.deepcopy(progress.GATE_MODE_TRANSITION["after"])
        allowed = {"compilation_progress.py", "cache_metadata_preflight.py",
                   "test_compiler_policy_transition.py", "workflow.yml.in"}
        for name in allowed:
            current["control_files"][name] = {"bytes": 2, "sha256": "b" * 64}
        self.assertEqual(len(original["control_files"]), 12)
        self.assertEqual(set(current["control_files"]), set(original["control_files"]))
        self.assertEqual({name for name in current["control_files"]
                          if current["control_files"][name] != original["control_files"][name]}, allowed | {policy_name})
        config = copy.deepcopy(progress.DONOR)
        config["candidate"] = {"commit": original["candidate_commit"], "tree": original["candidate_tree"]}
        config["source_counts"] = original["source"]["counts"]
        verifier = original["source"]["native_inputs"]["tools/verify.py"]["sha256"]
        with mock.patch.object(progress, "DONOR", config), \
             mock.patch.object(progress, "DONOR_BOUND_EXECUTION", expected_donor_execution), \
             mock.patch.object(guard, "VERIFIER_SHA256", verifier):
            progress.require_donor_relation(current, original)
            for kind in ("candidate", "source", "runtime", "command", "control", "cache-epoch",
                         "control-missing", "control-added", "control-name-substitution",
                         "donor-control-missing", "donor-mode", "donor-restore", "donor-fallback",
                         "donor-progress", "donor-replay", "donor-count", "donor-accepted",
                          "donor-source-fingerprint", "donor-ancestor", "donor-extra-field",
                         "policy-current-bytes", "policy-current-sha", "policy-donor-bytes",
                         "policy-donor-sha", "policy-reversed", "policy-unchanged-old",
                         "policy-unchanged-new", "policy-extra-field",
                          "gate-current-bytes", "gate-current-sha", "gate-donor-bytes",
                          "gate-donor-sha", "gate-reversed", "gate-unchanged-old",
                          "gate-unchanged-new", "gate-extra-field"):
                with self.subTest(kind=kind):
                    changed = copy.deepcopy(current)
                    changed_donor = copy.deepcopy(original)
                    if kind == "candidate":
                        changed["candidate_commit"] = "3" * 40
                    elif kind == "source":
                        changed["source"]["registry_sha256"] = "f" * 64
                    elif kind == "runtime":
                        changed["runtime_contract"]["compiler_policy"]["compiler_argv_prefix"] = ["-j2"]
                    elif kind == "command":
                        changed["native_command"].append("--changed")
                    elif kind == "control":
                        changed["control_files"]["prepare_runtime.py"]["sha256"] = "e" * 64
                    elif kind == "cache-epoch":
                        changed["cache_epoch"] = "synthetic-unapproved-epoch"
                    elif kind == "control-missing":
                        changed["control_files"].pop("compilation_progress.py")
                    elif kind == "control-added":
                        changed["control_files"]["synthetic-extra.py"] = {"bytes": 1, "sha256": "c" * 64}
                    elif kind == "control-name-substitution":
                        changed["control_files"]["synthetic-extra.py"] = changed["control_files"].pop("cache_metadata_preflight.py")
                    elif kind == "donor-control-missing":
                        changed_donor["control_files"].pop("compilation_progress.py")
                    elif kind == "donor-mode":
                        changed_donor["compiler_policy_execution"]["mode"] = guard.MODE
                    elif kind == "donor-restore":
                        changed_donor["compiler_policy_execution"]["cache_restore_allowed"] = False
                    elif kind == "donor-fallback":
                        changed_donor["compiler_policy_execution"]["cache_fallback_allowed"] = True
                    elif kind == "donor-progress":
                        changed_donor["compiler_policy_execution"]["compilation_progress_only"] = False
                    elif kind == "donor-replay":
                        changed_donor["compiler_policy_execution"]["inherited_replay_acceptance"] = True
                    elif kind == "donor-count":
                        changed_donor["compiler_policy_execution"]["fresh_official_replays_required"] = 1
                    elif kind == "donor-source-fingerprint":
                        changed_donor["compiler_policy_execution"]["source_state_sha256"] = "0" * 64
                    elif kind == "donor-ancestor":
                        changed_donor["compiler_policy_execution"]["donor"]["controller_commit"] = "0" * 40
                    elif kind == "donor-extra-field":
                        changed_donor["compiler_policy_execution"]["unbound"] = True
                    elif kind == "gate-current-bytes":
                        changed["control_files"][gate_name]["bytes"] += 1
                    elif kind == "gate-current-sha":
                        changed["control_files"][gate_name]["sha256"] = "c" * 64
                    elif kind == "gate-donor-bytes":
                        changed_donor["control_files"][gate_name]["bytes"] += 1
                    elif kind == "gate-donor-sha":
                        changed_donor["control_files"][gate_name]["sha256"] = "d" * 64
                    elif kind == "gate-reversed":
                        changed["control_files"][gate_name], changed_donor["control_files"][gate_name] = (
                            {"bytes": 31662, "sha256": "52aafc34880c7de13328ab7652e4d4cf00819df13aebba36a8da9ed63945cc17"},
                            copy.deepcopy(current["control_files"][gate_name]))
                    elif kind == "gate-unchanged-old":
                        changed["control_files"][gate_name] = {"bytes": 31662, "sha256": "52aafc34880c7de13328ab7652e4d4cf00819df13aebba36a8da9ed63945cc17"}
                    elif kind == "gate-unchanged-new":
                        changed_donor["control_files"][gate_name] = {"bytes": 31662, "sha256": "52aafc34880c7de13328ab7652e4d4cf00819df13aebba36a8da9ed63945cc17"}
                    elif kind == "gate-extra-field":
                        changed["control_files"][gate_name]["unbound"] = True
                    elif kind == "policy-current-bytes":
                        changed["control_files"][policy_name]["bytes"] += 1
                    elif kind == "policy-current-sha":
                        changed["control_files"][policy_name]["sha256"] = "c" * 64
                    elif kind == "policy-donor-bytes":
                        changed_donor["control_files"][policy_name]["bytes"] += 1
                    elif kind == "policy-donor-sha":
                        changed_donor["control_files"][policy_name]["sha256"] = "d" * 64
                    elif kind == "policy-reversed":
                        changed["control_files"][policy_name], changed_donor["control_files"][policy_name] = (
                            copy.deepcopy(original["control_files"][policy_name]),
                            copy.deepcopy(current["control_files"][policy_name]))
                    elif kind == "policy-unchanged-old":
                        changed["control_files"][policy_name] = copy.deepcopy(original["control_files"][policy_name])
                    elif kind == "policy-unchanged-new":
                        changed_donor["control_files"][policy_name] = copy.deepcopy(current["control_files"][policy_name])
                    elif kind == "policy-extra-field":
                        changed["control_files"][policy_name]["unbound"] = True
                    else:
                        changed_donor["compiler_policy_execution"]["accepted_unchanged_count_required"] = 1
                    with self.assertRaises(ValueError):
                        progress.require_donor_relation(changed, changed_donor)

    def test_progress_authority_cannot_be_inferred_from_an_empty_or_fresh_grant(self):
        import compilation_progress as progress
        binding = source_fixture()
        with mock.patch.object(progress, "load_donor",
                               side_effect=AssertionError("No donor read before a valid continuation grant")):
            for auth in ({}, {"status": "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT",
                              "compilation_progress_only": False}):
                with self.subTest(auth=auth), self.assertRaises(ValueError):
                    progress.require_authorized(binding, auth)

    def test_progress_then_unchanged_runtime_starts_genuinely_fresh_replay(self):
        import compilation_progress as progress
        verifier_bytes = b"# synthetic verifier, never executed\n"
        verifier_sha = hashlib.sha256(verifier_bytes).hexdigest()
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-progress-") as name, \
             mock.patch.object(guard, "VERIFIER_SHA256", verifier_sha), \
             mock.patch.object(progress, "VERIFIER_SHA256", verifier_sha):
            fixture = progress_fixture(Path(name))
            (fixture["repo"] / "tools").mkdir()
            (fixture["repo"] / "tools/verify.py").write_bytes(verifier_bytes)
            (fixture["evidence"] / "runtime").mkdir()
            with mock.patch.object(progress, "DONOR", fixture["donor"]):
                staged = progress.stage_progress(fixture["repo"], fixture["evidence"], fixture["values"])
                receipt = progress_receipt(fixture, staged)
                (fixture["evidence"] / "cache-source-check.json").write_bytes(encoded(receipt))
                binding = {"runtime_contract": {"compiler_policy": fixture["policy"]}}
                setup = progress.runtime_preflight(
                    fixture["repo"], fixture["evidence"], binding,
                    receipt["policy_binding"], receipt["root_policy_authorization"], fixture["policy"])
                actual = {"lean": {"native": {"sha256": "1" * 64}},
                          "checker_native": {"sha256": "2" * 64}}
                actual["replay_cache"] = runtime.bind_replay_cache(
                    fixture["repo"], fixture["evidence"] / "runtime", actual)
                actual["compiler_policy_transition"] = setup
                progress.validate_before(
                    fixture["repo"], fixture["evidence"], binding, fixture["runtime_key"],
                    actual, receipt, receipt["policy_binding"], receipt["root_policy_authorization"])
                guard.require_fresh_replay_start(
                    fixture["repo"], fixture["evidence"], actual, fixture["policy"])
                self.assertFalse(actual["replay_cache"]["previous_binding_matches"])
                self.assertIsNone(actual["replay_cache"]["retained_previous_binding"])
                self.assertEqual(actual["replay_cache"]["action"], "fresh-ledger-required")
                actual["replay_cache"]["previous_binding_matches"] = True
                with self.assertRaises(ValueError):
                    guard.require_fresh_replay_start(
                        fixture["repo"], fixture["evidence"], actual, fixture["policy"])

    def test_complete_native_build_stream_retention_and_fail_closed_bound(self):
        # Only the exact capture declaration is compiled; verifier top-level code is not executed.
        source = Path(__file__).resolve().parent / "inputs/native-verifier.py"
        body = source.read_bytes()
        self.assertEqual(hashlib.sha256(body).hexdigest(), guard.VERIFIER_SHA256)
        parsed = ast.parse(body, filename=str(source))
        chosen = [node for node in parsed.body
                  if (isinstance(node, ast.FunctionDef) and node.name == "capture_native_build")
                  or (isinstance(node, ast.Assign) and any(
                      isinstance(target, ast.Name) and target.id == "MAX_NATIVE_BUILD_STREAM_BYTES"
                      for target in node.targets))]
        self.assertEqual(len(chosen), 2)
        namespace = {"os": os, "stat": stat, "selectors": selectors,
                     "subprocess": runtime.subprocess, "datetime": guard.datetime,
                     "hashlib": hashlib, "json": json}
        exec(compile(ast.Module(body=chosen, type_ignores=[]), str(source), "exec"), namespace)
        self.assertEqual(namespace["MAX_NATIVE_BUILD_STREAM_BYTES"], 16 * 1024 * 1024)
        capture = namespace["capture_native_build"]
        import report_validation as validation
        for label, returncode, stdout, stderr, cap in (
                ("success", 0, b"complete success\n", b"", 16 * 1024 * 1024),
                ("failure", 7, b"A" * 4001, b"B" * 4003, 16 * 1024 * 1024),
                ("overflow", 7, b"C" * 65, b"", 64)):
            with self.subTest(case=label), tempfile.TemporaryDirectory() as name:
                base = Path(name)
                root, evidence = base / "repository", base / "evidence"
                (root / "lean").mkdir(parents=True)
                evidence.mkdir()
                pipes = {}
                for stream_name, data in (("stdout", stdout), ("stderr", stderr)):
                    reader, writer = os.pipe()
                    try:
                        self.assertEqual(os.write(writer, data), len(data))
                    finally:
                        os.close(writer)
                    pipes[stream_name] = os.fdopen(reader, "rb", buffering=0)
                process = mock.Mock(stdout=pipes["stdout"], stderr=pipes["stderr"])
                process.poll.return_value = returncode
                process.wait.return_value = returncode
                with mock.patch.object(runtime.subprocess, "Popen", return_value=process) as launch, \
                     mock.patch.dict(namespace, {"MAX_NATIVE_BUILD_STREAM_BYTES": cap}):
                    result, receipt = capture(["lake", "build"], str(root / "lean"), str(evidence))
                launch.assert_called_once_with(["lake", "build"], cwd=str(root / "lean"),
                                               stdout=runtime.subprocess.PIPE,
                                               stderr=runtime.subprocess.PIPE)
                saved = json.loads((evidence / "native-build-capture.json").read_bytes())
                self.assertEqual(saved, receipt)
                self.assertEqual(result.returncode, returncode)
                for stream_name, data in (("stdout", result.stdout), ("stderr", result.stderr)):
                    actual = (evidence / ("native-build." + stream_name)).read_bytes()
                    self.assertEqual(actual, data)
                    self.assertEqual(receipt["streams"][stream_name],
                                     {"path": "native-build." + stream_name, "bytes": len(data),
                                      "sha256": hashlib.sha256(data).hexdigest(),
                                      "git_blob": hashlib.sha1(
                                          b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()})
                phase = {"started_at": receipt["started_at"], "finished_at": receipt["finished_at"]}
                if label == "success":
                    self.assertTrue(receipt["complete"])
                    checked = validation._validate_build_streams(
                        root, evidence / "final-verification.json", phase, {"complete_streams": receipt})
                    self.assertTrue(checked["complete"])
                elif label == "failure":
                    self.assertTrue(receipt["complete"])
                    self.assertEqual(result.stdout, stdout)
                    self.assertEqual(result.stderr, stderr)
                    self.assertGreater(len(result.stdout), 4000)
                    self.assertGreater(len(result.stderr), 4000)
                    with self.assertRaises(ValueError):
                        validation._validate_build_streams(
                            root, evidence / "final-verification.json", phase, {"complete_streams": receipt})
                else:
                    self.assertFalse(receipt["complete"])
                    self.assertTrue(receipt["overflow"])
                    self.assertTrue(receipt["errors"])
                    self.assertEqual(receipt["retained_bytes"], cap)
                    self.assertEqual(result.stdout, stdout[:cap])
                    with self.assertRaises(ValueError):
                        validation._validate_build_streams(
                            root, evidence / "final-verification.json", phase, {"complete_streams": receipt})
        with tempfile.TemporaryDirectory() as name:
            with mock.patch.object(runtime.subprocess, "Popen", side_effect=OSError("owned launch fixture")):
                result, receipt = capture(["lake", "build"], name, name)
            self.assertFalse(receipt["complete"])
            self.assertFalse(receipt["process_started"])
            self.assertIsNone(result.returncode)
            self.assertEqual(receipt["errors"][0]["type"], "OSError")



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
