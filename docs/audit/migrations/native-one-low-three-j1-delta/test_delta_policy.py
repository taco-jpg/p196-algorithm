#!/usr/bin/env python3
"""Twelve synthetic boundary tests; no native, Git, provider or network command."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import native_delta_gate as gate
import compiler_policy_transition as adapter

PACKAGE = Path(__file__).resolve().parent
EXPECTED_TESTS = 12


class DeltaPolicyBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.plan = json.loads((PACKAGE / "plan.json").read_text())
        self.selected = json.loads((PACKAGE / "selection.json").read_text())
        self.process_guard = mock.patch.object(
            subprocess, "run", side_effect=AssertionError("Synthetic fixtures cannot run commands"))
        self.process_guard.start()
        self.addCleanup(self.process_guard.stop)

    def test_exact_selection_is_source_only(self):
        self.assertIs(gate.validate_plan(self.plan, self.selected), self.plan)
        self.assertIsNone(self.plan["composition"]["baseline"]["acceptance"])
        self.assertEqual(self.plan["composition"]["extension"]["base_modules_accepted_by_this_run"], 0)

    def test_module_population_change_rejects(self):
        self.plan["modules"].append("P196.Synthetic.Unapproved")
        with self.assertRaises(RuntimeError):
            gate.validate_plan(self.plan, self.selected)

    def test_dependency_change_rejects(self):
        self.plan["dependency_graph"]["imports"][self.plan["modules"][0]] = ["Std"]
        with self.assertRaises(RuntimeError):
            gate.validate_plan(self.plan, self.selected)

    def test_literal_endpoint_removal_rejects(self):
        self.plan["full_type_audits"][0]["endpoints"].pop()
        with self.assertRaises(RuntimeError):
            gate.validate_plan(self.plan, self.selected)

    def test_compiler_policy_change_rejects(self):
        self.plan["runtime_contract"]["compiler_policy"]["compiler_argv_prefix"] = []
        with self.assertRaises(RuntimeError):
            gate.validate_plan(self.plan, self.selected)

    def test_resource_budget_change_rejects(self):
        self.plan["budgets"]["canonical_seconds"] += 1
        with self.assertRaises(RuntimeError):
            gate.validate_plan(self.plan, self.selected)

    def test_invented_full_acceptance_rejects(self):
        self.plan["composition"]["baseline"]["acceptance"] = {"synthetic": True}
        with self.assertRaises(RuntimeError):
            gate.validate_plan(self.plan, self.selected)

    def test_unbound_candidate_stops_before_source_reads(self):
        binding = {"schema": "p196.one-low-three-native.binding.v1", "action": gate.ACTION,
                   "owner": gate.OWNER, "base": {"commit": gate.BASE_COMMIT, "tree": gate.BASE_TREE},
                   "candidate": {"commit": None, "tree": None}}
        with mock.patch.object(gate, "bound", side_effect=AssertionError("No input may be read")):
            with self.assertRaises(RuntimeError):
                gate.admission(PACKAGE, binding, b"synthetic unbound input")

    def preflight_fixture(self, *, wrong_policy=False, previous_marker=False, dirty_cache=False):
        policy = copy.deepcopy(gate.RUNTIME_CONTRACT["compiler_policy"])
        binding_pin = {"bytes": 1, "sha256": "a" * 64, "git_blob": "b" * 40}
        authority_pin = {"bytes": 2, "sha256": "c" * 64, "git_blob": "d" * 40}
        info = {"bytes": 3, "sha256": "e" * 64, "git_blob": "f" * 40}
        binding = {"runtime_contract": {"compiler_policy": copy.deepcopy(policy)}}
        if wrong_policy:
            binding["runtime_contract"]["compiler_policy"]["compiler_argv_prefix"] = []
        receipt = {"schema_version": 1, "action": "fresh-empty-project-cache",
                   "previous_marker": {"synthetic": True} if previous_marker else None,
                   "native_verification": "not-run", "main_updated": False,
                   "compiler_policy": policy, "policy_binding": binding_pin,
                   "root_policy_authorization": authority_pin}
        with tempfile.TemporaryDirectory(prefix="p196-synthetic-delta-policy-") as directory:
            base = Path(directory)
            root, evidence = base / "root", base / "evidence"
            root.mkdir()
            evidence.mkdir()
            if dirty_cache:
                cache = root / "lean/.lake"
                cache.mkdir(parents=True)
                (cache / "synthetic-retained-ledger").write_bytes(b"synthetic only")
            with mock.patch.dict(os.environ, {"RUNNER_TEMP": str(base)}), \
                 mock.patch.object(adapter, "authorize",
                                   return_value=(binding, binding_pin, authority_pin)), \
                 mock.patch.object(adapter, "read_file",
                                   return_value=(info, json.dumps(receipt).encode())):
                return adapter.runtime_preflight(root, base / "binding.json", evidence, policy)

    def test_synthetic_preflight_never_claims_native_acceptance(self):
        result = self.preflight_fixture()
        self.assertIs(result["native_acceptance"], False)
        self.assertIs(result["inherited_replay_acceptance"], False)

    def test_preflight_policy_mismatch_rejects(self):
        with self.assertRaises(ValueError):
            self.preflight_fixture(wrong_policy=True)

    def test_previous_marker_rejects(self):
        with self.assertRaises(ValueError):
            self.preflight_fixture(previous_marker=True)

    def test_nonempty_project_cache_rejects(self):
        with self.assertRaises(ValueError):
            self.preflight_fixture(dirty_cache=True)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(DeltaPolicyBoundaryTests)
    names = [test.id() for test in suite]
    if len(names) != EXPECTED_TESTS or len(set(names)) != EXPECTED_TESTS:
        raise SystemExit("Synthetic test population differs")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
