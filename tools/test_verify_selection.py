#!/usr/bin/env python3
"""Regression tests for verification scope, without rebuilding the research library.

Each case runs the real verifier in a tiny isolated Git repository. A recording
Lake executable deliberately fails the first build, so the tests assert which
proofs would be checked and never claim a simulated build verifies mathematics.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


VERIFY = Path(__file__).with_name("verify.py")


class VerificationSelectionTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix="p196-verify-selection-")
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / "tools").mkdir()
        (self.root / "lean/P196").mkdir(parents=True)
        (self.root / "bin").mkdir()
        shutil.copyfile(VERIFY, self.root / "tools/verify.py")
        shutil.copyfile(VERIFY.with_name("lean_source.py"), self.root / "tools/lean_source.py")
        shutil.copyfile(VERIFY.with_name("registry_fragments.py"), self.root / "tools/registry_fragments.py")
        self.write("lean/P196/A.lean", "def fixtureA : Nat := 1\n")
        self.write("lean/P196/B.lean", "import P196.A\ndef fixtureB := fixtureA + 1\n")
        self.write("lean/P196/C.lean", "import P196.B\ndef fixtureC := fixtureB + 1\n")
        self.registry = {
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "projects": {
                name: {"modules": ["P196." + name], "roots": ["P196." + name], "endpoints": []}
                for name in ("A", "B", "C")
            },
        }
        self.fragment = {"C": self.registry["projects"].pop("C")}
        self.fragment["C"]["title"] = "Unicode fixture \u00e9"
        self.save_registry()
        self.write("lean/lean-toolchain", "leanprover/lean4:v4.19.0\n")
        self.write("lean/lakefile.toml", 'name = "fixture"\n')
        self.write("lean/lake-manifest.json", '{"packages": []}\n')
        self.write("README.md", "Verification fixture.\n")
        self.write("bin/lake", "#!/usr/bin/env python3\n"
                   "import json, os, sys\n"
                   "with open(os.environ['P196_SELECTION_LOG'], 'a') as output:\n"
                   "    output.write(json.dumps(sys.argv[1:]) + '\\n')\n"
                   "print('recording Lake: build intentionally stopped')\n"
                   "sys.exit(17)\n")
        (self.root / "bin/lake").chmod(0o755)
        self.git("init", "-q")
        self.git("config", "user.name", "Verification fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.git("add", ".")
        self.git("commit", "-qm", "verification selection baseline")
        self.base = self.git("rev-parse", "HEAD").strip()

    def write(self, path, contents):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(contents, encoding="utf-8")

    def save_registry(self):
        self.write("lean/registry.json", json.dumps(self.registry))
        self.write("lean/registry.d/C.json", json.dumps(self.fragment, ensure_ascii=False))

    def git(self, *args):
        return subprocess.run(["git", "-C", str(self.root), *args], check=True,
                              capture_output=True, text=True).stdout

    def run_verifier(self, arguments=None):
        log = self.root / "lake-calls.jsonl"
        env = dict(os.environ, PATH=str(self.root / "bin") + os.pathsep + os.environ["PATH"],
                   P196_SELECTION_LOG=str(log), LEAN_NUM_THREADS="1")
        if arguments is None:
            arguments = ["--changed", self.base]
        result = subprocess.run([sys.executable, str(self.root / "tools/verify.py"),
                                 *arguments], capture_output=True, text=True,
                                env=env, timeout=30)
        calls = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        return result, calls

    def assert_build(self, expected):
        result, calls = self.run_verifier()
        self.assertEqual(calls, [expected], result.stdout + result.stderr)
        self.assertNotEqual(result.returncode, 0, "The recording Lake must never count as proof verification")
        self.assertNotIn("ALL CHECKS PASSED", result.stdout)
        return result

    def test_documentation_only_has_empty_proof_closure(self):
        self.write("README.md", "Updated documentation.\n")
        result, calls = self.run_verifier()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(calls, [])
        self.assertIn("ALL CHECKS PASSED (changed files only", result.stdout)

    def test_rules_only_never_starts_or_claims_a_build(self):
        self.write("lean/P196/A.lean", "def fixtureA : Nat := 2\n")
        report = self.root / "rules-report.json"
        result, calls = self.run_verifier(["--rules-only", "--report-json", str(report)])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(calls, [])
        self.assertIn("SOURCE RULES PASSED", result.stdout)
        self.assertIn("compilation, kernel replay and endpoint audit not run", result.stdout)
        self.assertNotIn("ALL CHECKS PASSED", result.stdout)
        recorded = json.loads(report.read_text())
        self.assertEqual(recorded["mode"], "rules-only")
        for phase in ("build", "kernel_replay", "axioms"):
            self.assertEqual(recorded["phases"][phase]["status"], "not-run")

    def test_changed_source_includes_transitive_importers(self):
        self.write("lean/P196/A.lean", "def fixtureA : Nat := 2\n")
        self.assert_build(["build", "P196.A", "P196.B", "P196.C"])

    def test_deleted_source_still_checks_transitive_importers(self):
        (self.root / "lean/P196/A.lean").unlink()
        del self.registry["projects"]["A"]
        self.save_registry()
        self.assert_build(["build", "P196.B", "P196.C"])

    def test_renamed_source_still_checks_old_importers(self):
        (self.root / "lean/P196/A.lean").rename(self.root / "lean/P196/Renamed.lean")
        self.registry["projects"]["A"]["modules"] = ["P196.Renamed"]
        self.registry["projects"]["A"]["roots"] = ["P196.Renamed"]
        self.save_registry()
        self.assert_build(["build", "P196.B", "P196.C", "P196.Renamed"])

    def test_toolchain_change_requires_full_verification(self):
        self.write("lean/lean-toolchain", "leanprover/lean4:v4.20.0\n")
        self.assert_build(["build"])

    def test_lake_configuration_change_requires_full_verification(self):
        self.write("lean/lakefile.toml", 'name = "changed_fixture"\n')
        self.assert_build(["build"])

    def test_new_lean_lake_configuration_requires_full_verification(self):
        self.write("lean/lakefile.lean", "import Lake\nopen Lake DSL\npackage fixture\n")
        self.assert_build(["build"])

    def test_dependency_manifest_change_requires_full_verification(self):
        self.write("lean/lake-manifest.json", '{"packages": [], "version": "1.1.0"}\n')
        self.assert_build(["build"])

    def test_verifier_change_requires_full_verification(self):
        target = self.root / "tools/verify.py"
        target.write_text(target.read_text() + "\n# verifier changed\n")
        self.assert_build(["build"])

    def test_shared_source_checker_change_requires_full_verification(self):
        target = self.root / "tools/lean_source.py"
        target.write_text(target.read_text() + "\n# source checker changed\n")
        self.assert_build(["build"])

    def test_registry_helper_change_requires_full_verification(self):
        target = self.root / "tools/registry_fragments.py"
        target.write_text(target.read_text() + "\n# registry helper changed\n")
        self.assert_build(["build"])

    def test_nested_fragment_has_complete_registration_and_audit_selection(self):
        source = self.root / "lean/registry.d/C.json"
        target = self.root / "lean/registry.d/dynamics/C.json"
        target.parent.mkdir()
        source.rename(target)
        self.fragment["C"]["endpoints"] = ["fixtureC"]
        target.write_text(json.dumps(self.fragment))
        self.assert_build(["build", "P196.C"])

    def test_descriptive_fragment_filename_preserves_project_audit_identity(self):
        source = self.root / "lean/registry.d/C.json"
        target = self.root / "lean/registry.d/dynamics/carry-transition.json"
        target.parent.mkdir()
        source.rename(target)
        self.fragment["C"]["endpoints"] = ["fixtureC"]
        target.write_text(json.dumps(self.fragment))
        self.assert_build(["build", "P196.C"])

    def test_unchanged_nested_fragment_baseline_is_read_recursively(self):
        source = self.root / "lean/registry.d/C.json"
        target = self.root / "lean/registry.d/dynamics/C.json"
        target.parent.mkdir()
        source.rename(target)
        self.git("add", ".")
        self.git("commit", "-qm", "subject registry")
        self.base = self.git("rev-parse", "HEAD").strip()
        self.write("README.md", "Documentation-only update.\n")
        result, calls = self.run_verifier()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(calls, [])

    def test_duplicate_nested_fragment_stops_before_build(self):
        self.write("lean/registry.d/dynamics/C.json", json.dumps(self.fragment))
        result, calls = self.run_verifier()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Duplicate registry fragment basename", result.stdout)
        self.assertEqual(calls, [])

    def test_duplicate_project_in_different_named_fragments_stops_before_build(self):
        self.write("lean/registry.d/dynamics/other-name.json", json.dumps(self.fragment))
        result, calls = self.run_verifier()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Duplicate registered project: C", result.stdout)
        self.assertEqual(calls, [])

    def test_full_fallback_is_labeled_full_in_the_json_report(self):
        self.write("lean/lean-toolchain", "leanprover/lean4:v4.20.0\n")
        report = self.root / "full-report.json"
        result, calls = self.run_verifier(["--changed", self.base, "--report-json", str(report)])
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(calls[-1], ["build"])
        recorded = json.loads(report.read_text())
        self.assertEqual(recorded["mode"], "full")
        self.assertEqual(recorded["full_check_reasons"], ["lean/lean-toolchain"])
        self.assertEqual(recorded["requested_build_modules"], ["P196.A", "P196.B", "P196.C"])
        self.assertEqual(recorded["phases"]["build"]["status"], "failed")

    def test_axiom_policy_change_requires_full_verification(self):
        self.registry["allowed_axioms"] = ["propext"]
        self.save_registry()
        self.assert_build(["build"])

    def test_changed_fragment_audits_its_unchanged_root(self):
        self.fragment["C"]["endpoints"] = ["fixtureC"]
        self.save_registry()
        self.assert_build(["build", "P196.C"])

    def test_source_rule_failure_stops_before_build(self):
        self.write("lean/P196/A.lean", "theorem fixtureA : False := by sorry\n")
        report = self.root / "failure-report.json"
        result, calls = self.run_verifier(["--changed", self.base, "--report-json", str(report)])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("forbidden 'sorry'", result.stdout)
        self.assertEqual(calls, [], "A known source-rule failure must not start an expensive build")
        recorded = json.loads(report.read_text())
        self.assertEqual(recorded["status"], "failed")
        self.assertEqual(recorded["phases"]["rules"]["status"], "failed")
        for phase in ("build", "kernel_replay", "axioms"):
            self.assertEqual(recorded["phases"][phase]["status"], "not-run")


if __name__ == "__main__":
    unittest.main()
