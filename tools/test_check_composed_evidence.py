#!/usr/bin/env python3
"""Synthetic identity/scope regressions; these fixtures do not run Lean."""
import copy
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import check_composed_evidence as checker


def digest(data):
    return hashlib.sha256(data).hexdigest()


class ComposedEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        defaults = patch.object(checker, "DEFAULT_EXTENSIONS", ("reports/research/P8ReturnReachability/verification.json",))
        defaults.start()
        self.addCleanup(defaults.stop)
        self.base, self.head = "1" * 40, "2" * 40
        self.write("lean/P196/Core.lean", "theorem original : True := True.intro\n")
        self.write("lean/P196/Bridge.lean", "import P196.Core\ntheorem bridge : True := original\n")
        self.write("lean/lean-toolchain", "leanprover/lean4:v4.19.0\n")
        self.write("lean/lakefile.toml", "name = 'fixture'\n")
        self.write("lean/lake-manifest.json", '{"packages": []}\n')
        self.write("tools/verify.py", "# synthetic verifier identity\n")
        self.write("tools/lean_source.py", "# synthetic support identity\n")
        self.write_json("lean/registry.json", {
            "allowed_axioms": ["Classical.choice", "Quot.sound", "propext"],
            "projects": {"Core": {"roots": ["P196.Core"], "modules": ["P196.Core"], "endpoints": ["original"]}},
        })
        self.old_bridge = {"roots": ["P196.Bridge"], "modules": ["P196.Bridge"],
                           "endpoints": ["bridge"], "scope": "original contract"}
        self.write_json("lean/registry.d/Bridge.json", {"Bridge": self.old_bridge})
        snap = checker.snapshot(self.root)
        self.baseline_report = self.report(snap, self.base, "full", None,
                                           ["P196.Bridge", "P196.Core"], ["Bridge", "Core"])
        inputs = snap["input_git_blob_sha1"]
        self.baseline_manifest = {
            "baseline_commit": self.base, "verified_ci_commit": self.base, "verified_ci_run": 1,
            "input_count": len(inputs), "input_git_blob_sha1": inputs,
            "inputs_fingerprint_sha256": digest(json.dumps(inputs, sort_keys=True, separators=(",", ":")).encode()),
            "working_copy_matches_verified_inputs": True, "mismatched_paths": [],
        }
        self.baseline_receipt = {
            "status": "passed", "audited_commit": self.base,
            "ci": {"mode": "full", "conclusion": "success", "run_id": 1},
            "report": {"path": "active_ci_report.json", "sha256": digest(self.json_bytes(self.baseline_report))},
            "identity": {"input_manifest": "lean_input_manifest.json"},
        }
        self.save_baseline()
        self.write("lean/P196/Added.lean", "import P196.Core\ntheorem added : True := original\n")
        self.write_json("lean/registry.d/Added.json", {
            "Added": {"roots": ["P196.Added"], "modules": ["P196.Added"], "endpoints": ["added"]},
        })
        self.write_json("lean/registry.d/Bridge.json", {"Bridge": self.old_bridge | {"scope": "updated contract"}})
        self.extension = self.report(checker.snapshot(self.root), self.head, "changed", self.base,
                                     ["P196.Added", "P196.Bridge"], ["Added", "Bridge"])
        self.save_extension()

    @staticmethod
    def json_bytes(value):
        return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

    def write(self, path, value):
        destination = self.root / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(value)

    def write_json(self, path, value):
        self.write(path, self.json_bytes(value).decode())

    def save_baseline(self):
        path = self.root / checker.DEFAULT_BASELINE
        path.parent.mkdir(parents=True, exist_ok=True)
        with tarfile.open(path, "w:gz") as archive:
            for name, obj in [("active_ci_report.json", self.baseline_report),
                              ("lean_ci_verification.json", self.baseline_receipt),
                              ("lean_input_manifest.json", self.baseline_manifest)]:
                body = self.json_bytes(obj)
                entry = tarfile.TarInfo(name)
                entry.size = len(body)
                archive.addfile(entry, io.BytesIO(body))

    def report(self, snap, commit, mode, base, selected, projects):
        registry = snap["registry"]
        audits = {p: {"requested": registry["projects"][p]["endpoints"],
                      "observed_axioms": {e: ["propext"] for e in registry["projects"][p]["endpoints"]}}
                  for p in projects}
        report = {
            "status": "passed", "mode": mode, "base": base, "source_commit": commit,
            "toolchain": snap["toolchain"], "compiler_version": "synthetic pinned compiler",
            "source_modules_sha256": snap["source_modules_sha256"],
            "registry_sha256": digest(json.dumps(registry, sort_keys=True).encode()),
            "allowed_axioms": registry["allowed_axioms"],
            "registered_projects": len(registry["projects"]),
            "registered_endpoint_entries": sum(len(p["endpoints"]) for p in registry["projects"].values()),
            "verification_script_sha256": digest((self.root / "tools/verify.py").read_bytes()),
            "verification_support_sha256": {"lean_source.py": digest((self.root / "tools/lean_source.py").read_bytes())},
            "requested_build_modules": selected, "requested_audit_projects": projects,
            "endpoint_audits": audits, "errors": [],
            "phases": {
                "rules": {"status": "passed", "errors": []},
                "build": {"status": "passed", "returncode": 0, "selected_module_count": len(selected)},
                "kernel_replay": {"status": "passed", "module_count": len(selected),
                    "accepted_unchanged_count": len(selected) - 1, "requested_replay_count": 1,
                    "incomplete_count": 0, "errors": [],
                    "accepted_module_keys": {m: digest(("accepted:" + m).encode()) for m in selected}},
                "axioms": {"status": "passed", "errors": [],
                           "endpoint_entries_checked": sum(len(a["requested"]) for a in audits.values())},
            },
        }
        report["source_tree_sha256"] = checker.source_fingerprint(report)
        return report

    def save_extension(self):
        self.write_json("reports/research/P8ReturnReachability/verification.json", self.extension)

    def add_second_extension(self):
        self.write("lean/P196/Later.lean", "import P196.Added\ntheorem later : True := added\n")
        self.write_json("lean/registry.d/Later.json", {
            "Later": {"roots": ["P196.Later"], "modules": ["P196.Later"], "endpoints": ["later"]},
        })
        self.later = self.report(checker.snapshot(self.root), "3" * 40, "changed", self.head,
                                 ["P196.Later"], ["Later"])
        self.chain_paths = ["reports/research/P8ReturnReachability/verification.json",
                            "reports/research/W20ScalarT240/verification.json"]
        self.save_later()

    def save_later(self):
        self.write_json("reports/research/W20ScalarT240/verification.json", self.later)

    def refresh_extension_snapshot(self):
        snap = checker.snapshot(self.root)
        self.extension.update({
            "source_modules_sha256": snap["source_modules_sha256"], "toolchain": snap["toolchain"],
            "registry_sha256": digest(json.dumps(snap["registry"], sort_keys=True).encode()),
            "registered_projects": len(snap["registry"]["projects"]),
            "registered_endpoint_entries": sum(len(v["endpoints"]) for v in snap["registry"]["projects"].values()),
        })
        self.extension["source_tree_sha256"] = checker.source_fingerprint(self.extension)
        self.save_extension()

    def reject(self, message):
        with self.assertRaisesRegex(checker.EvidenceError, message):
            checker.validate_composition(self.root)

    def test_valid_additive_coverage_counts_overlap_once(self):
        result = checker.validate_composition(self.root, include_inputs=True)
        self.assertEqual(result["mode"], "composed")
        self.assertEqual(result["extension"]["mode"], "changed")
        self.assertEqual(result["coverage"]["active_modules"], 3)
        self.assertEqual(result["coverage"]["endpoint_entries"], 3)
        self.assertEqual(result["coverage"]["new_modules"], ["P196.Added"])
        self.assertEqual(result["coverage"]["extension_overlap_modules"], ["P196.Bridge"])
        self.assertEqual(result["coverage"]["changed_registry_projects"], ["Added", "Bridge"])
        self.assertIn("no single current full run", result["claim"])

    def test_changed_original_proof_rejected_even_with_matching_current_report(self):
        self.write("lean/P196/Core.lean", "theorem original : True := by trivial\n")
        self.refresh_extension_snapshot()
        self.reject("original baseline Lean source changed")

    def test_toolchain_change_rejected(self):
        self.write("lean/lean-toolchain", "leanprover/lean4:v4.20.0\n")
        self.refresh_extension_snapshot()
        self.reject("global/Lake/toolchain/legacy-registry input changed")

    def test_added_lake_override_rejected(self):
        self.write("lean/lakefile.lean", "import Lake\n")
        self.reject("global/Lake/toolchain/legacy-registry input changed")

    def test_added_root_json_rejected(self):
        self.write_json("lean/extra.json", {"unexpected": "global input"})
        self.refresh_extension_snapshot()
        self.reject("global/Lake/toolchain/legacy-registry input changed")

    def test_added_root_lean_rejected_as_global_input(self):
        self.write("lean/Extra.lean", "theorem extra : True := True.intro\n")
        self.refresh_extension_snapshot()
        self.reject("global/Lake/toolchain/legacy-registry input changed")

    def test_added_nested_p196_json_rejected(self):
        self.write_json("lean/P196/auxiliary/extra.json", {"unexpected": "global input"})
        self.refresh_extension_snapshot()
        self.reject("global/Lake/toolchain/legacy-registry input changed")

    def test_added_nested_registry_json_rejected(self):
        self.write_json("lean/registry.d/auxiliary/extra.json", {"unexpected": "global input"})
        with self.assertRaisesRegex(checker.EvidenceError, "Invalid registry fragment"):
            checker.snapshot(self.root)

    def test_new_nested_registry_contract_is_checked_in_its_declared_project_scope(self):
        source = self.root / "lean/registry.d/Added.json"
        target = self.root / "lean/registry.d/dynamics/addition.json"
        target.parent.mkdir()
        source.rename(target)
        self.refresh_extension_snapshot()
        snapshot = checker.snapshot(self.root)
        self.assertEqual(snapshot["origins"]["Added"], "lean/registry.d/dynamics/addition.json")
        self.assertTrue(checker.is_registry_fragment("lean/registry.d/dynamics/addition.json"))
        result = checker.validate_composition(self.root)
        self.assertEqual(result["status"], "passed")
        self.assertIn("Added", result["coverage"]["changed_registry_projects"])

    def test_duplicate_project_in_nested_fragment_cannot_hide_old_contract(self):
        self.write_json("lean/registry.d/dynamics/alternate.json", {"Bridge": self.old_bridge})
        with self.assertRaisesRegex(checker.EvidenceError, "Duplicate project: Bridge"):
            checker.snapshot(self.root)

    def test_lake_cache_subtrees_are_outside_input_universe(self):
        before = checker.snapshot(self.root)
        for prefix in ("lean/.lake", "lean/P196/nested/.lake", "lean/registry.d/.lake"):
            self.write(prefix + "/Extra.lean", "incomplete cached source\n")
            self.write(prefix + "/extra.json", "not a JSON document\n")
            self.write(prefix + "/extra.toml", "not a TOML document\n")
            self.write(prefix + "/lean-toolchain", "unrelated cached toolchain\n")
        self.assertEqual(checker.snapshot(self.root), before)
        self.assertEqual(checker.validate_composition(self.root)["status"], "passed")

    def test_changed_core_verifier_rejected(self):
        self.write("tools/verify.py", "# changed verifier\n")
        self.reject("Core verifier identity changed")

    def test_changed_lexical_helper_rejected(self):
        self.write("tools/lean_source.py", "# changed support\n")
        self.reject("Verification helper identity changed")

    def test_uncovered_new_module_rejected(self):
        self.write("lean/P196/Uncovered.lean", "theorem uncovered : True := True.intro\n")
        self.refresh_extension_snapshot()
        self.reject("new current module is outside")

    def test_unaudited_changed_contract_rejected(self):
        self.extension["requested_audit_projects"].remove("Bridge")
        self.extension["endpoint_audits"].pop("Bridge")
        self.extension["phases"]["axioms"]["endpoint_entries_checked"] = 1
        self.save_extension()
        self.reject("changed/new registry contract is outside")

    def test_exact_endpoint_contract_rejected(self):
        self.write_json("lean/registry.d/Bridge.json", {
            "Bridge": self.old_bridge | {"scope": "updated", "endpoints": ["different_endpoint"]}})
        self.refresh_extension_snapshot()
        self.reject("Exact endpoint contract mismatch")

    def test_incomplete_phase_rejected(self):
        self.extension["phases"]["build"]["status"] = "incomplete"
        self.save_extension()
        self.reject("phase failed or is incomplete")

    def test_forbidden_observed_axiom_rejected(self):
        self.extension["endpoint_audits"]["Added"]["observed_axioms"]["added"] = ["sorryAx"]
        self.save_extension()
        self.reject("forbidden observed axiom")

    def test_missing_accepted_key_rejected(self):
        self.extension["phases"]["kernel_replay"]["accepted_module_keys"].pop("P196.Added")
        self.save_extension()
        self.reject("replay coverage/count mismatch")

    def test_wrong_baseline_rejected(self):
        self.extension["base"] = "3" * 40
        self.save_extension()
        self.reject("exact full baseline")

    def test_nonfull_baseline_rejected(self):
        self.baseline_report["mode"] = "changed"
        self.baseline_receipt["report"]["sha256"] = digest(self.json_bytes(self.baseline_report))
        self.save_baseline()
        self.reject("Baseline must be a full")

    def test_tampered_baseline_report_rejected(self):
        self.baseline_report["source_commit"] = "3" * 40
        self.save_baseline()
        self.reject("does not bind its exact report")

    def test_valid_three_cohort_composition_retains_individual_scopes(self):
        self.add_second_extension()
        result = checker.validate_composition(self.root, extension=self.chain_paths)
        self.assertEqual(result["mode"], "composed")
        self.assertNotIn("extension", result)
        self.assertEqual([r["mode"] for r in result["extensions"]], ["changed", "changed"])
        self.assertEqual([r["selected_modules"] for r in result["extensions"]], [2, 1])
        self.assertEqual([r["endpoint_entries"] for r in result["extensions"]], [2, 1])
        self.assertEqual(result["coverage"]["active_modules"], 4)
        self.assertEqual(result["coverage"]["new_modules"], ["P196.Added", "P196.Later"])
        self.assertEqual(result["coverage"]["endpoint_entries"], 4)
        self.assertEqual(result["coverage"]["baseline_only_endpoint_entries"], 1)
        self.assertEqual(result["coverage"]["extension_audited_endpoint_entries"], 3)
        self.assertIn("no single current full run", result["claim"])

    def test_wrong_intermediate_snapshot_rejected(self):
        self.add_second_extension()
        self.extension["source_modules_sha256"]["P196.Added"] = "f" * 64
        self.extension["source_tree_sha256"] = checker.source_fingerprint(self.extension)
        self.save_extension()
        with self.assertRaisesRegex(checker.EvidenceError, "intermediate source snapshot"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_omitted_later_extension_rejected(self):
        self.add_second_extension()
        self.reject("Final extension source snapshot")

    def test_changed_earlier_extension_source_rejected(self):
        self.add_second_extension()
        self.write("lean/P196/Added.lean", "import P196.Core\ntheorem added : True := by trivial\n")
        self.later["source_modules_sha256"] = checker.snapshot(self.root)["source_modules_sha256"]
        self.later["source_tree_sha256"] = checker.source_fingerprint(self.later)
        self.save_later()
        with self.assertRaisesRegex(checker.EvidenceError, "intermediate source snapshot"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_unaudited_later_contract_rejected(self):
        self.add_second_extension()
        self.later["requested_audit_projects"] = []
        self.later["endpoint_audits"] = {}
        self.later["phases"]["axioms"]["endpoint_entries_checked"] = 0
        self.save_later()
        with self.assertRaisesRegex(checker.EvidenceError, "intermediate registry universe"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_later_incomplete_phase_rejected(self):
        self.add_second_extension()
        self.later["phases"]["kernel_replay"]["status"] = "incomplete"
        self.save_later()
        with self.assertRaisesRegex(checker.EvidenceError, "extension 2: a phase failed"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_unbound_later_base_rejected(self):
        self.add_second_extension()
        self.later["base"] = "4" * 40
        self.save_later()
        with self.assertRaisesRegex(checker.EvidenceError, "checked-source context binding"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_pinned_context_requires_exact_snapshot_and_verifier(self):
        for (source, base), binding in checker.CONTEXT_BINDINGS.items():
            previous = {"source_commit": source, **{field: binding[field] for field in (
                "source_tree_sha256", "registry_sha256", "verification_script_sha256", "verification_support_sha256")}}
            self.assertEqual(checker.context_binding(previous, base)["kind"], "pinned-git-comparison")
            for field in ("source_tree_sha256", "registry_sha256", "verification_script_sha256"):
                with self.subTest(source=source, field=field), self.assertRaisesRegex(checker.EvidenceError, "Pinned context fingerprint"):
                    checker.context_binding(previous | {field: "0" * 64}, base)

    def test_five_cohorts_preserve_each_incremental_scope(self):
        self.add_second_extension()
        paths = list(self.chain_paths)
        previous_commit = self.later["source_commit"]
        for number, name in [(4, "Third"), (5, "Fourth")]:
            self.write(f"lean/P196/{name}.lean", f"import P196.Core\ntheorem {name.lower()} : True := original\n")
            self.write_json(f"lean/registry.d/{name}.json", {
                name: {"roots": [f"P196.{name}"], "modules": [f"P196.{name}"], "endpoints": [name.lower()]},
            })
            report = self.report(checker.snapshot(self.root), str(number) * 40, "changed", previous_commit,
                                 [f"P196.{name}"], [name])
            path = f"reports/research/{name}/verification.json"
            self.write_json(path, report)
            paths.append(path)
            previous_commit = report["source_commit"]
        result = checker.validate_composition(self.root, extension=paths)
        self.assertEqual([r["selected_modules"] for r in result["extensions"]], [2, 1, 1, 1])
        self.assertEqual([r["endpoint_entries"] for r in result["extensions"]], [2, 1, 1, 1])
        self.assertEqual(result["coverage"]["active_modules"], 6)
        self.assertEqual(result["coverage"]["endpoint_entries"], 6)
        self.assertEqual(result["coverage"]["extension_audited_endpoint_entries"], 5)
        self.assertEqual(len(result["coverage"]["new_modules"]), 4)
        self.assertEqual(result["mode"], "composed")
        self.assertNotIn("extension", result)

    def test_repeatable_extension_cli(self):
        self.add_second_extension()
        command = [sys.executable, str(Path(checker.__file__)), "--root", str(self.root)]
        for path in self.chain_paths:
            command.extend(["--extension", path])
        result = json.loads(subprocess.run(command, capture_output=True, text=True, check=True).stdout)
        self.assertEqual(len(result["extensions"]), 2)
        self.assertEqual(result["coverage"]["active_modules"], 4)
        self.assertEqual(result["mode"], "composed")

    def test_cli_is_read_only_and_never_reports_full_run(self):
        before = {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob("*") if p.is_file()}
        command = [sys.executable, str(Path(checker.__file__)), "--root", str(self.root),
                   "--extension", "reports/research/P8ReturnReachability/verification.json"]
        process = subprocess.run(command, capture_output=True, text=True, check=True)
        result = json.loads(process.stdout)
        self.assertEqual(result["mode"], "composed")
        self.assertEqual(result["status"], "passed")
        after = {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob("*") if p.is_file()}
        self.assertEqual(before, after)
        self.write("tools/verify.py", "# changed\n")
        failed = subprocess.run(command, capture_output=True, text=True)
        self.assertNotEqual(failed.returncode, 0)
        self.assertEqual(json.loads(failed.stdout)["status"], "failed")


    def enable_pinned_binder_recovery(self):
        raw = self.json_bytes(self.baseline_report)
        pin = copy.deepcopy(next(iter(checker.PINNED_POSTPROCESSING_RECOVERIES.values())))
        pin.update({
            "source_commit": self.base, "original_run_id": 1, "original_job_id": 11,
            "report_sha256": digest(raw),
            "source_tree_sha256": self.baseline_report["source_tree_sha256"],
            "registry_sha256": self.baseline_report["registry_sha256"],
            "input_fingerprint_sha256": self.baseline_manifest["inputs_fingerprint_sha256"],
            "selected_build_modules": 2, "audited_projects": 2, "audited_endpoint_entries": 2,
            "registry_allowed_axioms": list(reversed(self.baseline_report["allowed_axioms"])),
            "report_allowed_axioms": list(self.baseline_report["allowed_axioms"]),
        })
        self.baseline_receipt["ci"].update({
            "conclusion": "failure", "job_conclusion": "failure", "job_id": 11,
            "verifier_step_conclusion": "success", "binder_step_conclusion": "failure",
        })
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(pin)
        self.recovery_pin = pin
        self.recovery_key = (self.base, 1, digest(raw))
        self.recovery_pins = {self.recovery_key: pin}
        replacement = patch.object(checker, "PINNED_POSTPROCESSING_RECOVERIES", self.recovery_pins)
        replacement.start(); self.addCleanup(replacement.stop)
        self.save_baseline()

    def test_exact_pinned_artifact_recovery_preserves_original_failure(self):
        self.enable_pinned_binder_recovery()
        result = checker.validate_composition(self.root)
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["baseline"]["ci"]["conclusion"], "failure")
        self.assertEqual(result["baseline"]["postprocessing_recovery"]["collector_run_conclusion"], "success")
        self.assertEqual(result["mode"], "composed")

    def test_failed_baseline_without_recovery_is_rejected(self):
        self.baseline_receipt["ci"].update({"conclusion": "failure", "job_conclusion": "failure",
            "verifier_step_conclusion": "success", "binder_step_conclusion": "failure"})
        self.save_baseline()
        self.reject("no pinned postprocessing recovery")

    def test_recovery_rejects_failed_canonical_verifier(self):
        self.enable_pinned_binder_recovery()
        self.baseline_receipt["ci"]["verifier_step_conclusion"] = "failure"
        self.save_baseline(); self.reject("failed wrapper and successful verifier")

    def test_recovery_rejects_unknown_failed_run(self):
        self.enable_pinned_binder_recovery()
        self.baseline_receipt["ci"]["run_id"] = 2
        self.save_baseline(); self.reject("does not match an exact pinned recovery")

    def test_recovery_rejects_wrong_original_failure_reason(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["original_binder_failure"] = "different failure"
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("different failure cause")

    def test_recovery_rejects_failed_collector(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["collector_run_conclusion"] = "failure"
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("artifact-only validation")

    def test_recovery_rejects_collector_lean_execution_claim(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["collector_performed_lean_compilation"] = True
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("artifact-only validation")

    def test_recovery_rejects_wrong_artifact_identity(self):
        self.enable_pinned_binder_recovery()
        self.baseline_receipt["postprocessing_recovery"]["artifact_zip_sha256"] = "0" * 64
        self.save_baseline(); self.reject("exact retained collector evidence")

    def test_recovery_rejects_wrong_completion_marker(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["exact_completion_marker"] = "RULE CHECKS PASSED"
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("full completion evidence")

    def test_recovery_rejects_wrong_input_fingerprint(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["input_fingerprint_sha256"] = "0" * 64
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("input fingerprint mismatch")

    def test_recovery_rejects_incomplete_scope(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["selected_build_modules"] = 1
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("scope is not complete")

    def test_recovery_rejects_duplicate_allowed_axioms(self):
        self.enable_pinned_binder_recovery()
        self.recovery_pin["registry_allowed_axioms"].append("propext")
        self.baseline_receipt["postprocessing_recovery"] = copy.deepcopy(self.recovery_pin)
        self.save_baseline(); self.reject("allowed-axiom policy")



    def restore_full_baseline_fixture(self):
        (self.root / "lean/P196/Added.lean").unlink()
        (self.root / "lean/registry.d/Added.json").unlink()
        self.write_json("lean/registry.d/Bridge.json", {"Bridge": self.old_bridge})

    def test_full_baseline_only_accepts_exact_current_inputs(self):
        self.restore_full_baseline_fixture()
        result = checker.validate_composition(self.root, extension=[])
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["mode"], "full-evidence")
        self.assertEqual(result["extensions"], [])
        self.assertEqual(result["coverage"]["active_modules"], 2)
        self.assertIn("did not run Lean", result["claim"])

    def test_full_baseline_only_rejects_new_source(self):
        with self.assertRaisesRegex(checker.EvidenceError, "every current mathematical input"):
            checker.validate_composition(self.root, extension=[])

    def test_full_baseline_only_rejects_changed_registry(self):
        self.restore_full_baseline_fixture()
        self.write_json("lean/registry.d/Bridge.json", {"Bridge": self.old_bridge | {"scope": "not verified"}})
        with self.assertRaisesRegex(checker.EvidenceError, "every current mathematical input"):
            checker.validate_composition(self.root, extension=[])

    def test_full_baseline_only_cli_is_read_only(self):
        self.restore_full_baseline_fixture()
        before = {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob("*") if p.is_file()}
        command = [sys.executable, str(Path(checker.__file__)), "--root", str(self.root), "--full-baseline-only"]
        result = json.loads(subprocess.run(command, capture_output=True, text=True, check=True).stdout)
        self.assertEqual(result["mode"], "full-evidence")
        self.assertEqual(before, {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob("*") if p.is_file()})

    def test_empty_default_extensions_selects_full_evidence(self):
        self.restore_full_baseline_fixture()
        with patch.object(checker, "DEFAULT_EXTENSIONS", ()):
            result = checker.validate_composition(self.root)
        self.assertEqual(result["mode"], "full-evidence")

    def test_full_baseline_only_and_extension_flags_are_exclusive(self):
        self.restore_full_baseline_fixture()
        command = [sys.executable, str(Path(checker.__file__)), "--root", str(self.root),
                   "--full-baseline-only", "--extension", "reports/research/P8ReturnReachability/verification.json"]
        process = subprocess.run(command, capture_output=True, text=True)
        self.assertNotEqual(process.returncode, 0)
        self.assertIn("not allowed with argument", process.stderr)



    def enable_pinned_scope_context(self, different_base=False):
        self.add_second_extension()
        snap = checker.snapshot(self.root)
        path = "lean/registry.d/Bridge.json"
        current_body = (self.root / path).read_bytes()
        original_body = current_body.replace(b'"updated contract"', b'"original contract"')
        self.scope_edits = {"Bridge": {
            "path": path, "original_blob": checker.git_blob(original_body),
            "current_blob": checker.git_blob(current_body),
            "original_scope": "original contract", "current_scope": "updated contract"}}
        original_registry = copy.deepcopy(snap["registry"])
        original_registry["projects"]["Bridge"]["scope"] = "original contract"
        self.later["registry_sha256"] = digest(json.dumps(original_registry, sort_keys=True).encode())
        self.later["source_tree_sha256"] = checker.source_fingerprint(self.later)
        if different_base:
            self.later["base"] = "4" * 40
        self.save_later()
        raw = self.json_bytes(self.later)
        current_inputs = snap["input_git_blob_sha1"]
        original_inputs = dict(current_inputs, **{path: checker.git_blob(original_body)})
        self.metadata_pin = {
            "report_sha256": digest(raw), "report_base": self.later["base"],
            "reported_registry_sha256": self.later["registry_sha256"],
            "reported_source_tree_sha256": self.later["source_tree_sha256"],
            "current_scoped_registry_sha256": digest(json.dumps(snap["registry"], sort_keys=True).encode()),
            "reported_inputs_fingerprint_sha256": checker.fingerprint(original_inputs),
            "current_scoped_inputs_fingerprint_sha256": checker.fingerprint(current_inputs),
            "lean_tree": "a" * 40, "patches": ["Bridge"],
        }
        self.metadata_base_contexts = {}
        if different_base:
            earlier_inputs = checker.scoped_input_map(snap, self.extension["source_modules_sha256"],
                                                      {"Core", "Bridge", "Added"})
            original_base = dict(earlier_inputs, **{path: checker.git_blob(original_body)})
            self.metadata_base_contexts[(self.head, self.later["base"])] = {
                "kind": "pinned-complete-input-map-prose-only", "source_commit": self.head,
                "base_commit": self.later["base"],
                **{k: self.extension[k] for k in ("source_tree_sha256", "registry_sha256",
                    "verification_script_sha256", "verification_support_sha256")},
                "source_input_count": len(earlier_inputs), "base_input_count": len(original_base),
                "source_inputs_fingerprint_sha256": checker.fingerprint(earlier_inputs),
                "base_inputs_fingerprint_sha256": checker.fingerprint(original_base),
                "changed_inputs": {path: {"source_blob": checker.git_blob(current_body),
                                            "base_blob": checker.git_blob(original_body)}},
            }
        for name, value in [("PINNED_REGISTRY_SCOPE_EDITS", self.scope_edits),
                            ("PINNED_METADATA_REPORTS", {self.later["source_commit"]: self.metadata_pin}),
                            ("PINNED_METADATA_BASE_CONTEXTS", self.metadata_base_contexts)]:
            replacement = patch.object(checker, name, value)
            replacement.start(); self.addCleanup(replacement.stop)

    def test_exact_scope_context_keeps_original_report_fingerprints(self):
        self.enable_pinned_scope_context()
        before = (self.root / self.chain_paths[-1]).read_bytes()
        result = checker.validate_composition(self.root, extension=self.chain_paths)
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["identity"]["reported_registry_sha256"], self.later["registry_sha256"])
        self.assertNotEqual(result["identity"]["registry_sha256"], self.later["registry_sha256"])
        self.assertEqual(result["extensions"][-1]["report_sha256"], digest(before))
        self.assertFalse(result["extensions"][-1]["registry_metadata_context"]["raw_report_modified"])
        self.assertEqual(before, (self.root / self.chain_paths[-1]).read_bytes())
        self.assertEqual(result["mode"], "composed")

    def test_scope_context_rejects_unapproved_current_scope(self):
        self.enable_pinned_scope_context()
        self.write_json("lean/registry.d/Bridge.json", {"Bridge": self.old_bridge | {"scope": "unreviewed scope"}})
        with self.assertRaises(checker.EvidenceError):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_scope_context_rejects_non_scope_contract_field(self):
        self.enable_pinned_scope_context()
        self.write_json("lean/registry.d/Bridge.json", {"Bridge": self.old_bridge |
            {"scope": "updated contract", "title": "unapproved metadata field"}})
        with self.assertRaises(checker.EvidenceError):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_scope_context_rejects_altered_historical_scope_string(self):
        self.enable_pinned_scope_context()
        self.scope_edits["Bridge"]["original_scope"] = "different old scope"
        with self.assertRaisesRegex(checker.EvidenceError, "outside the approved scope string"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_scope_context_rejects_altered_source(self):
        self.enable_pinned_scope_context()
        self.write("lean/P196/Core.lean", "theorem original : False := by sorry\n")
        with self.assertRaisesRegex(checker.EvidenceError, "original baseline Lean source changed"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_scope_context_rejects_rewritten_raw_report(self):
        self.enable_pinned_scope_context()
        self.later["unreviewed_annotation"] = True
        self.save_later()
        with self.assertRaisesRegex(checker.EvidenceError, "report bytes or base changed"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_scope_context_rejects_unapproved_edit_set(self):
        self.enable_pinned_scope_context()
        self.metadata_pin["patches"].append("Core")
        with self.assertRaisesRegex(checker.EvidenceError, "unapproved scope-edit set"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_scope_context_requires_prior_corrected_contract_coverage(self):
        self.enable_pinned_scope_context()
        snap = checker.snapshot(self.root)
        with self.assertRaisesRegex(checker.EvidenceError, "already be covered"):
            checker.registry_metadata_context(self.root, self.later, self.json_bytes(self.later),
                                               snap["registry"], snap, {"Core", "Added"})

    def test_exact_metadata_base_context_uses_complete_input_maps(self):
        self.enable_pinned_scope_context(different_base=True)
        result = checker.validate_composition(self.root, extension=self.chain_paths)
        self.assertEqual(result["extensions"][-1]["base_context"]["kind"],
                         "pinned-complete-input-map-prose-only")
        self.assertEqual(result["status"], "passed")

    def test_metadata_base_context_rejects_wrong_input_fingerprint(self):
        self.enable_pinned_scope_context(different_base=True)
        self.metadata_base_contexts[(self.head, self.later["base"])]["base_inputs_fingerprint_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "base input map mismatch"):
            checker.validate_composition(self.root, extension=self.chain_paths)




    def test_report_accepts_exact_pinned_subset_of_approved_edits(self):
        self.enable_pinned_scope_context()
        self.scope_edits["UnusedApproved"] = dict(self.scope_edits["Bridge"])
        result = checker.validate_composition(self.root, extension=self.chain_paths)
        self.assertEqual(result["extensions"][-1]["registry_metadata_context"]["projects"], ["Bridge"])

    def test_metadata_base_accepts_exact_pinned_subset_of_approved_edits(self):
        self.enable_pinned_scope_context(different_base=True)
        self.scope_edits["UnusedApproved"] = dict(self.scope_edits["Bridge"])
        self.assertEqual(checker.validate_composition(self.root, extension=self.chain_paths)["status"], "passed")

    def normalized_source_context(self):
        self.enable_pinned_scope_context()
        snap = checker.snapshot(self.root)
        current = snap["input_git_blob_sha1"]
        edit = self.scope_edits["Bridge"]
        original = dict(current, **{edit["path"]: edit["original_blob"]})
        base = "e" * 40
        record = {
            "kind": "pinned-complete-input-map-prose-only",
            "source_commit": self.later["source_commit"], "base_commit": base,
            **{k: self.later[k] for k in ("source_tree_sha256", "registry_sha256",
                "verification_script_sha256", "verification_support_sha256")},
            "source_input_scope": "validated-current-scoped-metadata",
            "source_input_count": len(current),
            "source_inputs_fingerprint_sha256": checker.fingerprint(current),
            "reported_source_input_count": len(original),
            "reported_source_inputs_fingerprint_sha256": checker.fingerprint(original),
            "base_input_count": len(original),
            "base_inputs_fingerprint_sha256": checker.fingerprint(original),
            "changed_inputs": {edit["path"]: {"source_blob": edit["current_blob"],
                                             "base_blob": edit["original_blob"]}},
            "reported_source_to_base_changes": {},
        }
        self.metadata_base_contexts[(self.later["source_commit"], base)] = record
        return snap, base, record

    def test_metadata_base_binds_raw_and_corrected_prior_context_separately(self):
        snap, base, record = self.normalized_source_context()
        result = checker.context_binding(self.later, base, snap, set(snap["registry"]["projects"]))
        self.assertEqual(result["reported_source_inputs_fingerprint_sha256"],
                         self.metadata_pin["reported_inputs_fingerprint_sha256"])
        self.assertNotEqual(result["source_inputs_fingerprint_sha256"],
                            result["reported_source_inputs_fingerprint_sha256"])

    def test_metadata_base_rejects_unbound_prior_raw_map(self):
        snap, base, record = self.normalized_source_context()
        record["reported_source_inputs_fingerprint_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "raw report input map"):
            checker.context_binding(self.later, base, snap, set(snap["registry"]["projects"]))

    def test_metadata_base_rejects_wrong_original_to_base_comparison(self):
        snap, base, record = self.normalized_source_context()
        record["reported_source_to_base_changes"] = {"lean/P196/Core.lean": {
            "source_blob": "1" * 40, "base_blob": "2" * 40}}
        with self.assertRaisesRegex(checker.EvidenceError, "Raw reported-source to base"):
            checker.context_binding(self.later, base, snap, set(snap["registry"]["projects"]))

    def test_scope_context_rejects_empty_edit_subset(self):
        self.enable_pinned_scope_context()
        self.metadata_pin["patches"] = []
        with self.assertRaisesRegex(checker.EvidenceError, "unapproved scope-edit set"):
            checker.validate_composition(self.root, extension=self.chain_paths)

    def test_metadata_base_rejects_empty_change_subset(self):
        self.enable_pinned_scope_context(different_base=True)
        self.metadata_base_contexts[(self.head, self.later["base"])]["changed_inputs"] = {}
        with self.assertRaisesRegex(checker.EvidenceError, "unapproved input"):
            checker.validate_composition(self.root, extension=self.chain_paths)



class PinnedC326ConfigurationTests(unittest.TestCase):
    def test_new_report_pins_and_order_match_original_receipts(self):
        self.assertGreaterEqual(len(checker.DEFAULT_EXTENSIONS), 6)
        self.assertEqual(checker.DEFAULT_EXTENSIONS[4:6], (
            "reports/research/Actual196TwentyOneQueryAssignments/verification.json",
            "reports/research/W20ScalarT240FifthDomains/publication-verification.json"))
        expected = {
            "a23f5ff58fbda569e4dc5c62351070636348fee9": (
                "ebecf62e083034c8faae625e69c190530974ed38",
                "aaa25be064f040ec5c86c43590b2fec99849e8cc0566bbab519e36670eb2caac"),
            "631bb87d82940cb2db5496fb870db0f3d8a76182": (
                "120654292790a5aa424a0a1052594cfe6ac83430",
                "1917fcaa57c0f0658d14596bd8e4eebf12294116d8e1ded131199532728cf139"),
        }
        for source, (base, raw_sha) in expected.items():
            pin = checker.PINNED_METADATA_REPORTS[source]
            self.assertEqual((pin["report_base"], pin["report_sha256"]), (base, raw_sha))
            self.assertEqual(pin["patches"], ["PeriodicCapGluing"])
            self.assertNotEqual(pin["reported_inputs_fingerprint_sha256"],
                                pin["current_scoped_inputs_fingerprint_sha256"])

    def context_fixture(self):
        source = "a23f5ff58fbda569e4dc5c62351070636348fee9"
        base = "120654292790a5aa424a0a1052594cfe6ac83430"
        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])
        previous = {"source_commit": source} | {key: binding[key] for key in (
            "source_tree_sha256", "registry_sha256", "verification_script_sha256",
            "verification_support_sha256")}
        return source, base, binding, previous

    def test_new_documentation_context_retains_exact_report_fingerprints(self):
        source, base, binding, previous = self.context_fixture()
        result = checker.context_binding(previous, base)
        self.assertEqual(result["kind"], "pinned-git-comparison")
        self.assertEqual((result["source_commit"], result["base_commit"]), (source, base))
        self.assertEqual(result["registry_sha256"],
                         checker.PINNED_METADATA_REPORTS[source]["reported_registry_sha256"])

    def test_new_documentation_context_rejects_hidden_proof_change(self):
        source, base, binding, previous = self.context_fixture()
        binding["complete_changed_paths"].append("lean/P196/Hidden.lean")
        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):
            with self.assertRaisesRegex(checker.EvidenceError, "mathematical or verification input"):
                checker.context_binding(previous, base)

    def test_new_documentation_context_rejects_wrong_prior_fingerprint(self):
        source, base, binding, previous = self.context_fixture()
        previous["source_tree_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "context fingerprint mismatch"):
            checker.context_binding(previous, base)


class Pinned1eeConfigurationTests(unittest.TestCase):
    def test_new_report_pins_extend_the_preserved_c326_prefix(self):
        self.assertGreaterEqual(len(checker.DEFAULT_EXTENSIONS), 9)
        self.assertEqual(checker.DEFAULT_EXTENSIONS[6:9], (
            "reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json",
            "reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json",
            "reports/research/Actual196NativeSuffixCore/verification.json"))
        expected = {
            "a87e5fff058f93fb39d34d93fd4f369d0d976b4b": (
                "c326b93216cd8674fe71f18b1da9e65af77b9a14",
                "bfc71a2785d0790bb6da3c79afb580e300712d7980f98ba725ffa34214074fa0"),
            "ccd28a633061c7025e2440ad6ce7cc52ffdc84c0": (
                "94b921834d08a668fdba67f352c8781d37457b70",
                "090d536d7a84cf9cb85f67c09b737e54f16f69599baec6dedcac79e0fdc2d537"),
            "49e7e0d2da148c234d6db2b7d519724c59205193": (
                "a7665f7bb60e7aad973a9381e9bfc01f53bebb62",
                "37a4220c761cd842700e60d151648f1346f3258493988f80be1afc118a7bc70a"),
        }
        for source, (base, raw_sha) in expected.items():
            pin = checker.PINNED_METADATA_REPORTS[source]
            self.assertEqual((pin["report_base"], pin["report_sha256"]), (base, raw_sha))
            self.assertEqual(pin["patches"], ["PeriodicCapGluing"])
            self.assertNotEqual(pin["reported_inputs_fingerprint_sha256"],
                                pin["current_scoped_inputs_fingerprint_sha256"])

    def context_fixture(self):
        source = "a87e5fff058f93fb39d34d93fd4f369d0d976b4b"
        base = "94b921834d08a668fdba67f352c8781d37457b70"
        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])
        previous = {"source_commit": source} | {key: binding[key] for key in (
            "source_tree_sha256", "registry_sha256", "verification_script_sha256",
            "verification_support_sha256")}
        return source, base, binding, previous

    def test_new_publication_context_keeps_original_report_identity(self):
        source, base, binding, previous = self.context_fixture()
        result = checker.context_binding(previous, base)
        self.assertEqual(result["kind"], "pinned-git-comparison")
        self.assertEqual((result["source_commit"], result["base_commit"]), (source, base))
        self.assertEqual(result["registry_sha256"],
                         checker.PINNED_METADATA_REPORTS[source]["reported_registry_sha256"])

    def test_new_context_cannot_hide_a_source_or_verifier_edit(self):
        source, base, binding, previous = self.context_fixture()
        binding["complete_changed_paths"].append("tools/verify.py")
        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):
            with self.assertRaisesRegex(checker.EvidenceError, "mathematical or verification input"):
                checker.context_binding(previous, base)

    def test_new_context_rejects_a_wrong_source_fingerprint(self):
        source, base, binding, previous = self.context_fixture()
        previous["source_tree_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "context fingerprint mismatch"):
            checker.context_binding(previous, base)


class Pinned865ConfigurationTests(unittest.TestCase):
    def test_three_pins_append_to_the_preserved_ten_execution_union(self):
        self.assertGreaterEqual(len(checker.HISTORICAL_EXTENSION_DEFAULTS['1f25df2be667bbc9b971016fb356514ea62d5dd8']), 12)
        self.assertEqual(checker.HISTORICAL_EXTENSION_DEFAULTS['1f25df2be667bbc9b971016fb356514ea62d5dd8'][9:12], (
            "reports/research/Actual196AnchorNormalForm/verification.json",
            "reports/research/Actual196AnchorNormalFormN/verification.json",
            "reports/research/NativeEncodingClosureCompleteness/verification.json"))
        expected = {"524d9a5e8aad6e0833e4af99c6529ac6e4119397":["1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86","3ac0b8de5038f3e05bc0657a194b53b2aacb78eacfecd7b4fc2aa1848d5a7dce"],"0af751078dccc6a3f982c18cbfc60e50bb5aaac9":["6cc00339b64099331f0b67f751a08ff6ade0cad3","a95ee74614a68744b46dc43a1376fd4dce5ea1ca771c7bb5f76c16d931900585"],"d356bbcf959b6fa77126988e3ce13a51ec899ff8":["6eb4bbd112b33720132e4c063fcc0eaa5addfddd","7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608"]}
        for source, (base, raw_sha) in expected.items():
            pin = checker.PINNED_METADATA_REPORTS[source]
            self.assertEqual((pin["report_base"], pin["report_sha256"]), (base, raw_sha))
            self.assertEqual(pin["patches"], ["PeriodicCapGluing"])
            self.assertNotEqual(pin["reported_inputs_fingerprint_sha256"],
                                pin["current_scoped_inputs_fingerprint_sha256"])

    def context_fixture(self):
        source = "d356bbcf959b6fa77126988e3ce13a51ec899ff8"
        base = "8653bd568362d4fd2a7a24b14aee5a7453086685"
        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])
        previous = {"source_commit": source} | {key: binding[key] for key in (
            "source_tree_sha256", "registry_sha256", "verification_script_sha256",
            "verification_support_sha256")}
        return source, base, binding, previous

    def test_new_publication_context_preserves_original_report_identity(self):
        source, base, binding, previous = self.context_fixture()
        result = checker.context_binding(previous, base)
        self.assertEqual(result["kind"], "pinned-git-comparison")
        self.assertEqual((result["source_commit"], result["base_commit"]), (source, base))
        self.assertEqual(result["registry_sha256"],
                         checker.PINNED_METADATA_REPORTS[source]["reported_registry_sha256"])

    def test_new_context_cannot_hide_a_source_or_verifier_edit(self):
        source, base, binding, previous = self.context_fixture()
        binding["complete_changed_paths"].append("lean/P196/Hidden.lean")
        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):
            with self.assertRaisesRegex(checker.EvidenceError, "mathematical or verification input"):
                checker.context_binding(previous, base)

    def test_new_context_rejects_a_wrong_report_fingerprint(self):
        source, base, binding, previous = self.context_fixture()
        previous["registry_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "context fingerprint mismatch"):
            checker.context_binding(previous, base)


class Pinned1f25ConfigurationTests(unittest.TestCase):
    def test_safety_pin_appends_to_the_preserved_thirteen_execution_union(self):
        self.assertGreaterEqual(len(checker.HISTORICAL_EXTENSION_DEFAULTS['1f25df2be667bbc9b971016fb356514ea62d5dd8']), 13)
        self.assertEqual(checker.HISTORICAL_EXTENSION_DEFAULTS['1f25df2be667bbc9b971016fb356514ea62d5dd8'][12],
                         "reports/research/NativeEncodingSafetyCompleteness/verification.json")
        pin = checker.PINNED_METADATA_REPORTS["538962eb6e23b6047853d3ecf7e68890fbbbc71a"]
        self.assertEqual(pin["report_base"], "8653bd568362d4fd2a7a24b14aee5a7453086685")
        self.assertEqual(pin["report_sha256"],
                         "e4d746ae84e068b65e2a94f3b1fde92d27b3e21de4db120083ee5af8afa1bdd0")
        self.assertEqual(pin["patches"], ["PeriodicCapGluing"])
        self.assertNotEqual(pin["reported_inputs_fingerprint_sha256"],
                            pin["current_scoped_inputs_fingerprint_sha256"])

    def context_fixture(self):
        source = "538962eb6e23b6047853d3ecf7e68890fbbbc71a"
        base = "1f25df2be667bbc9b971016fb356514ea62d5dd8"
        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])
        previous = {"source_commit": source} | {key: binding[key] for key in (
            "source_tree_sha256", "registry_sha256", "verification_script_sha256",
            "verification_support_sha256")}
        return source, base, binding, previous

    def test_safety_publication_context_preserves_original_report_identity(self):
        source, base, binding, previous = self.context_fixture()
        result = checker.context_binding(previous, base)
        self.assertEqual(result["kind"], "pinned-git-comparison")
        self.assertEqual((result["source_commit"], result["base_commit"]), (source, base))
        self.assertEqual(result["registry_sha256"],
                         checker.PINNED_METADATA_REPORTS[source]["reported_registry_sha256"])

    def test_safety_context_cannot_hide_a_verifier_edit(self):
        source, base, binding, previous = self.context_fixture()
        binding["complete_changed_paths"].append("tools/verify.py")
        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):
            with self.assertRaisesRegex(checker.EvidenceError, "mathematical or verification input"):
                checker.context_binding(previous, base)

    def test_safety_context_rejects_a_wrong_report_fingerprint(self):
        source, base, binding, previous = self.context_fixture()
        previous["source_tree_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "context fingerprint mismatch"):
            checker.context_binding(previous, base)


class Pinned8deConfigurationTests(unittest.TestCase):
    def test_combined_scope_keeps_the_exact_1ee_prefix_and_prior_defaults(self):
        old = checker.HISTORICAL_EXTENSION_DEFAULTS["1f25df2be667bbc9b971016fb356514ea62d5dd8"]
        self.assertEqual(len(old), 13)
        self.assertEqual(checker.DEFAULT_EXTENSIONS[:9], old[:9])
        self.assertEqual(checker.DEFAULT_EXTENSIONS[9:11], (
            "docs/audit/history/structural_cap_696a4dd_report.json",
            "reports/research/NativeVendorClosureCompleteness/verification.json"))

    def test_combined_gate_keeps_its_actual_older_base(self):
        pin = checker.PINNED_METADATA_REPORTS["696a4dd23f2105cf35316b542ea4966293a0efa6"]
        self.assertEqual(pin["report_base"], "1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86")
        self.assertEqual(pin["report_sha256"],
                         "3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b")
        self.assertEqual(pin["patches"], ["PeriodicCapGluing"])

    def test_combined_gate_cannot_be_appended_after_the_1f25_source(self):
        with self.assertRaisesRegex(checker.EvidenceError, "exact checked-source context"):
            checker.context_binding({"source_commit": "538962eb6e23b6047853d3ecf7e68890fbbbc71a"},
                                    "1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86")

    def vendor_context(self):
        source = "94fdb0bb7d964404f78698f1a36d32187fbef5c6"
        base = "8de09b79c55f3ea0921f434b46855cb6280c5e1d"
        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])
        previous = {"source_commit": source} | {key: binding[key] for key in (
            "source_tree_sha256", "registry_sha256", "verification_script_sha256",
            "verification_support_sha256")}
        return source, base, binding, previous

    def test_vendor_publication_retains_exact_source_identity(self):
        source, base, binding, previous = self.vendor_context()
        result = checker.context_binding(previous, base)
        self.assertEqual(result["kind"], "pinned-git-comparison")
        self.assertEqual(checker.PINNED_METADATA_REPORTS[source]["report_base"],
                         "696a4dd23f2105cf35316b542ea4966293a0efa6")

    def test_vendor_publication_cannot_hide_a_source_change(self):
        source, base, binding, previous = self.vendor_context()
        binding["complete_changed_paths"].append("lean/P196/Old.lean")
        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):
            with self.assertRaisesRegex(checker.EvidenceError, "mathematical or verification input"):
                checker.context_binding(previous, base)

    def test_vendor_publication_rejects_wrong_report_fingerprint(self):
        source, base, binding, previous = self.vendor_context()
        previous["registry_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "context fingerprint mismatch"):
            checker.context_binding(previous, base)


class Pinned7b16ConfigurationTests(unittest.TestCase):
    def test_cnf_pin_appends_to_the_preserved_twelve_execution_union(self):
        self.assertGreaterEqual(len(checker.DEFAULT_EXTENSIONS), 12)
        self.assertEqual(checker.DEFAULT_EXTENSIONS[11],
                         "reports/research/NativeCNFClauseCompleteness/verification.json")
        pin = checker.PINNED_METADATA_REPORTS["ce36d081720e92d389cb1f49121bef011ff8c33f"]
        self.assertEqual(pin["report_base"], "8de09b79c55f3ea0921f434b46855cb6280c5e1d")
        self.assertEqual(pin["report_sha256"],
                         "aad841492d05af6cf808da083747b47817dc320197325bb3b17a531d620a3e11")
        self.assertEqual(pin["patches"], ["PeriodicCapGluing"])

    def context_fixture(self):
        source = "ce36d081720e92d389cb1f49121bef011ff8c33f"
        base = "7b16b676a887cc04a4eef76baf61eee4e063b07e"
        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])
        previous = {"source_commit": source} | {key: binding[key] for key in (
            "source_tree_sha256", "registry_sha256", "verification_script_sha256",
            "verification_support_sha256")}
        return source, base, binding, previous

    def test_cnf_publication_context_preserves_original_report_identity(self):
        source, base, binding, previous = self.context_fixture()
        result = checker.context_binding(previous, base)
        self.assertEqual(result["kind"], "pinned-git-comparison")
        self.assertEqual(result["registry_sha256"],
                         checker.PINNED_METADATA_REPORTS[source]["reported_registry_sha256"])

    def test_cnf_context_cannot_hide_a_verifier_edit(self):
        source, base, binding, previous = self.context_fixture()
        binding["complete_changed_paths"].append("tools/verify.py")
        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):
            with self.assertRaisesRegex(checker.EvidenceError, "mathematical or verification input"):
                checker.context_binding(previous, base)

    def test_cnf_context_rejects_a_wrong_report_fingerprint(self):
        source, base, binding, previous = self.context_fixture()
        previous["source_tree_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.EvidenceError, "context fingerprint mismatch"):
            checker.context_binding(previous, base)


class Pinned8fConfigurationTests(unittest.TestCase):
    def test_right_gate_is_one_new_complete_twenty_five_module_scope(self):
        self.assertGreaterEqual(len(checker.DEFAULT_EXTENSIONS), 13)
        self.assertEqual(checker.RETAINED_8F_DEFAULT_EXTENSIONS[12],
                         "reports/research/PeriodicCapRightExterior/verification.json")
        pin=checker.PINNED_METADATA_REPORTS["8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7"]
        self.assertEqual(pin["report_base"], "0917dc08877b51075682104beba7dcd12ceeb643")
        self.assertEqual(pin["report_sha256"],
                         "928732837e3ca9753e876aed8df9b3c3d9d3c8855d000b0bf2aaa97f43a2937e")
        self.assertEqual(pin["patches"], ["PeriodicCapGluing"])

    def test_organization_context_preserves_exact_prior_raw_inputs(self):
        source="ce36d081720e92d389cb1f49121bef011ff8c33f"
        base="0917dc08877b51075682104beba7dcd12ceeb643"
        binding=checker.PINNED_METADATA_BASE_CONTEXTS[(source,base)]
        pin=checker.PINNED_METADATA_REPORTS[source]
        self.assertEqual(binding["source_input_count"],7126)
        self.assertEqual(binding["base_input_count"],7126)
        self.assertEqual(binding["reported_source_to_base_changes"],{})
        self.assertEqual(binding["base_inputs_fingerprint_sha256"],
                         pin["reported_inputs_fingerprint_sha256"])
        self.assertEqual(binding["source_inputs_fingerprint_sha256"],
                         pin["current_scoped_inputs_fingerprint_sha256"])
        self.assertEqual(set(binding["changed_inputs"]),
                         {"lean/registry.d/PeriodicCapGluing.json"})
        self.assertEqual(binding["verification_script_sha256"],
                         "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9")


class Pinned9ffConfigurationTests(unittest.TestCase):
    def test_combined_original_gate_replaces_only_the_previous_same_base_scope(self):
        retained=checker.RETAINED_8F_DEFAULT_EXTENSIONS
        self.assertEqual(len(retained),13)
        self.assertEqual(retained[-1],"reports/research/PeriodicCapRightExterior/verification.json")
        self.assertEqual(checker.DEFAULT_EXTENSIONS[:12],retained[:12])
        self.assertEqual(checker.RETAINED_9FF_DEFAULT_EXTENSIONS[12],
                         "reports/research/PeriodicCapRightRootEight/verification.json")
        self.assertIn("8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",checker.PINNED_METADATA_REPORTS)

    def test_repaired_gate_keeps_its_actual_changed0917_identity(self):
        pin=checker.PINNED_METADATA_REPORTS["9ff57c54751da220f1d2b1bac9e7774ccca7d0e6"]
        self.assertEqual(pin["report_base"],"0917dc08877b51075682104beba7dcd12ceeb643")
        self.assertEqual(pin["report_sha256"],
                         "674c8e03ae0a3ede6a00875e81141b6c23baeb92614e62768f4f9e9092f00549")
        self.assertEqual(pin["patches"],["PeriodicCapGluing"])
        self.assertNotEqual(pin["reported_inputs_fingerprint_sha256"],
                            pin["current_scoped_inputs_fingerprint_sha256"])


class PinnedF53ConfigurationTests(unittest.TestCase):
    def test_exact_previous_union_is_retained_before_two_original_scopes(self):
        retained=checker.RETAINED_9FF_DEFAULT_EXTENSIONS
        self.assertEqual(len(retained),13)
        self.assertEqual(retained[-1],"reports/research/PeriodicCapRightRootEight/verification.json")
        self.assertEqual(checker.DEFAULT_EXTENSIONS[:12],retained[:12])
        self.assertEqual(checker.RETAINED_F53_DEFAULT_EXTENSIONS[12:],(
            "reports/research/PeriodicCapRightRootSixteen/verification.json",
            "reports/research/Actual196DFAStatePadding/verification.json"))

    def test_sixteen_retains_its_actual_changed0917_scope(self):
        pin=checker.PINNED_METADATA_REPORTS["2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df"]
        self.assertEqual(pin["report_base"],"0917dc08877b51075682104beba7dcd12ceeb643")
        self.assertEqual(pin["report_sha256"],"c3f15fdfcf56f9ce097116e68b424bc4ebff0800fdb842a59e119e774395026f")
        self.assertEqual(pin["patches"],["PeriodicCapGluing"])

    def test_padding_extends_the_exact_final_sixteen_source(self):
        pin=checker.PINNED_METADATA_REPORTS["5edea033ad98afa524aae8eb06ec28d995153e7c"]
        self.assertEqual(pin["report_base"],"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df")
        self.assertEqual(pin["report_sha256"],"6b22459d44ca710e226218823c89e209e04431bebb00b16cfeb98e954ee1b082")
        self.assertEqual(pin["patches"],["PeriodicCapGluing"])
        self.assertEqual(pin["current_scoped_inputs_fingerprint_sha256"],
                         "e150e2026cef485069ba723bbcaca9e3ed049c8fbd4af62b353a834af6c46a3f")

    def test_prior_successful_9ff_scope_pin_is_not_discarded(self):
        pin=checker.PINNED_METADATA_REPORTS["9ff57c54751da220f1d2b1bac9e7774ccca7d0e6"]
        self.assertEqual(pin["report_base"],"0917dc08877b51075682104beba7dcd12ceeb643")
        self.assertEqual(pin["report_sha256"],"674c8e03ae0a3ede6a00875e81141b6c23baeb92614e62768f4f9e9092f00549")


class PinnedE879ConfigurationTests(unittest.TestCase):
    def test_combined_original_gate_replaces_only_the_two_previous_tail_scopes(self):
        retained=checker.RETAINED_F53_DEFAULT_EXTENSIONS
        self.assertEqual(len(retained),14)
        self.assertEqual(retained[-2:],(
            "reports/research/PeriodicCapRightRootSixteen/verification.json",
            "reports/research/Actual196DFAStatePadding/verification.json"))
        self.assertEqual(checker.DEFAULT_EXTENSIONS[:12],retained[:12])
        self.assertEqual(checker.DEFAULT_EXTENSIONS[12:],
                         ("reports/research/PeriodicLeftFiveExclusion/verification.json",))

    def test_final_left_gate_keeps_its_actual_changed0917_identity(self):
        pin=checker.PINNED_METADATA_REPORTS["e879d8e8ca113534f8f0ad56649d1719d42c3b74"]
        self.assertEqual(pin["report_base"],"0917dc08877b51075682104beba7dcd12ceeb643")
        self.assertEqual(pin["report_sha256"],"e832a440e5f60689edb8e68bba712089e6321a76749f47416e39cf7f838ca873")
        self.assertEqual(pin["patches"],["PeriodicCapGluing"])
        self.assertEqual(pin["current_scoped_inputs_fingerprint_sha256"],
                         "b33ecd0a748fdc5e279e934ec5b2a56c2971f0a89d7e4553ef7b70aa5118acf3")

    def test_both_superseded_original_report_pins_remain_exact(self):
        self.assertEqual(checker.PINNED_METADATA_REPORTS["2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df"]["report_sha256"],
                         "c3f15fdfcf56f9ce097116e68b424bc4ebff0800fdb842a59e119e774395026f")
        self.assertEqual(checker.PINNED_METADATA_REPORTS["5edea033ad98afa524aae8eb06ec28d995153e7c"]["report_sha256"],
                         "6b22459d44ca710e226218823c89e209e04431bebb00b16cfeb98e954ee1b082")

if __name__ == "__main__":
    unittest.main()
