"""Integrity tests use synthetic metadata fixtures, never mathematical acceptance."""
from __future__ import annotations
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import stat
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import warnings
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import intake as I
import download
import driver as A

CORE_PATH = HERE.parent / "x07_finite_validation/driver.py"
spec = importlib.util.spec_from_file_location("test_original_finite_gate", CORE_PATH)
CORE = importlib.util.module_from_spec(spec)
spec.loader.exec_module(CORE)
PLAN_PATH = CORE_PATH.with_name("plan.json")
PLAN = I.strict_json(PLAN_PATH)
LIMITS = {k: PLAN["limits"][k] for k in ("address_space_bytes", "cpu_seconds", "wall_seconds")}

def dump(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True) + "\n")

def put(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(value)

class Fixture:
    def __init__(self, root):
        self.root = Path(root)
        self.prepare = self.root / "prepare"
        self.package = self.root / "module"
        self.finite = {"source_commit": "73399d4df9baa37f933f2bf4f3289ab1ee5103aa",
                       "run_id": "51574127050", "run_attempt": "1",
                       "plan_sha256": I.digest(PLAN_PATH),
                       "driver_sha256": I.digest(CORE_PATH)}
        self.cwd = "/home/runner/work/p196-algorithm/p196-algorithm/lean"
        executable = self.cwd + "/.lake/lean4checker/.lake/build/bin/lean4checker"
        self.checker = {**PLAN["official_checker"], "executable": executable,
                        "executable_sha256": "a"*64, "invocation": ["lake", "env", executable],
                        "fresh_process_per_selected_module": True,
                        "ledger_used_or_written": False}
        self.source = "import P196.Dependency\ntheorem Fixture.ok : True := by trivial\n"
        self.entry = {"module": "P196.Fixture", "path": "lean/P196/Fixture.lean",
                      "source_sha256": hashlib.sha256(self.source.encode()).hexdigest(),
                      "endpoints": ["Fixture.ok"], "origin_commit": "b"*40,
                      "origin_path": "original/Fixture.lean", "git_blob": "c"*40}
        commands = {
            "compiler": (["lake", "env", "lean", "--version"], "Lean (version 4.19.0, test fixture)\n"),
            "commit": (["git", "rev-parse", "HEAD"], self.finite["source_commit"] + "\n"),
            "checker/revision": (["git", "rev-parse", "HEAD"], PLAN["official_checker"]["commit"]+"\n"),
            "checker/source_status": (["git", "status", "--porcelain", "--untracked-files=no"], ""),
            "checker/build_library": (["lake", "build", "Lean4Checker"], ""),
            "checker/build_executable": (["lake", "build", "lean4checker"], ""),
            "checker/standard_smoke": (self.checker["invocation"]+["Init.Prelude"], "")}
        for phase, (command, output) in commands.items():
            self.process(self.prepare / phase, command, output)
        dump(self.prepare / "rules.json", {"status": "passed", "mode": "rules-only",
                                           "phases": {"rules": {"status": "passed"}}})
        self.preparation = {
            "schema": 1, "status": "ready", "shard": 0, **self.finite,
            "protected_inputs": I.protected_from_plan(PLAN), "checker": self.checker,
            "compiler_version": commands["compiler"][1].strip(),
            "compiler_executable_sha256": "d"*64,
            "rules_report_sha256": I.digest(self.prepare / "rules.json"),
            "dependency_recovery": {"status": "complete", "failed": {},
                                    "ledger_written": False, "new_kernel_acceptances_claimed": False}}
        dump(self.prepare / "receipt.json", self.preparation)
        put(self.package / "source" / self.entry["path"], self.source)
        put(self.package / "object/P196/Fixture.olean", "synthetic object fixture, not a Lean proof")
        put(self.package / "Audit.lean", "import P196.Fixture\n#print axioms Fixture.ok\n")
        self.live = self.root / "live/lean"
        put(self.live / "P196/Fixture.lean", self.source)
        put(self.live / "P196/Dependency.lean", "import Lean\n")
        put(self.live / ".lake/build/lib/lean/P196/Dependency.olean", "synthetic dependency fixture")
        self.snapshot = [
            {"module": "P196.Dependency", "source_sha256": I.digest(self.live/"P196/Dependency.lean"),
             "imports": [], "olean_sha256": I.digest(self.live/".lake/build/lib/lean/P196/Dependency.olean"),
             "trace_sha256": None},
            {"module": "P196.Fixture", "source_sha256": self.entry["source_sha256"],
             "imports": ["P196.Dependency"]}]
        dump(self.package / "dependency_snapshot_before.json", self.snapshot)
        dump(self.package / "dependency_snapshot_after.json", self.snapshot)
        phases = {
            "compile": self.process(self.package / "compile",
                ["lake", "env", "lean", "-j1", "-D", "Elab.async=false", "-o",
                 self.cwd+"/.lake/build/lib/lean/P196/Fixture.olean", "P196/Fixture.lean"], ""),
            "fresh_official_kernel_replay": self.process(self.package / "replay",
                self.checker["invocation"]+["P196.Fixture"], ""),
            "axiom_audit": self.process(self.package / "audit",
                ["lake", "env", "lean", "-j1", "-D", "Elab.async=false", "/original/Audit.lean"],
                "'Fixture.ok' does not depend on any axioms\n")}
        obj_sha = I.digest(self.package / "object/P196/Fixture.olean")
        self.receipt = {
            "schema": 1, "status": "passed", "module": self.entry["module"],
            "source_sha256": self.entry["source_sha256"], "exact_endpoints": self.entry["endpoints"],
            "source_commit": self.finite["source_commit"], "shard": 0,
            "plan_sha256": self.finite["plan_sha256"], "source_origin": {k:self.entry[k] for k in
                ("origin_commit", "origin_path", "git_blob")},
            "preparation_receipt_sha256": I.digest(self.prepare / "receipt.json"),
            "protected_inputs": I.protected_from_plan(PLAN), "checker": self.checker,
            "fresh_replay_required": True, "ledger_written": False,
            "aggregate_budget_acceptance_claimed": False, "phases": phases,
            "olean_sha256": obj_sha, "available_olean_sha256": obj_sha,
            "observed_axioms": {"Fixture.ok": []},
            "dependency_snapshot_sha256": I.digest(self.package/"dependency_snapshot_before.json")}
        self.save()

    def process(self, folder, command, output):
        put(folder / "stdout.log", output)
        put(folder / "stderr.log", "")
        put(folder / "resources.log", "synthetic resource fixture\n")
        record = {"status": "passed", "returncode": 0, "wall_timeout": False,
                  "fresh_process": True, "bad_proof_output": False, "limits": LIMITS,
                  "started_at_utc": "2026-12-24T00:00:00+00:00",
                  "completed_at_utc": "2026-12-24T00:00:01+00:00",
                  "pid": 123, "command": command, "cwd": self.cwd,
                  "stdout_sha256": I.digest(folder/"stdout.log"),
                  "stderr_sha256": I.digest(folder/"stderr.log"),
                  "resources_sha256": I.digest(folder/"resources.log")}
        dump(folder/"process.json", record)
        return record

    def save(self):
        dump(self.package/"receipt.json", self.receipt)

    def validate(self):
        self.save()
        return I.validate_module_receipt(self.package, self.prepare, self.preparation,
                                        self.entry, self.finite, PLAN, CORE, 0)

    def change_phase(self, name, key, value):
        self.receipt["phases"][name][key] = value
        folder = {"compile":"compile","fresh_official_kernel_replay":"replay","axiom_audit":"audit"}[name]
        dump(self.package/folder/"process.json", self.receipt["phases"][name])

    def raw_snapshot(self):
        old = CORE.LEAN
        CORE.LEAN = self.live
        try:
            gate = SimpleNamespace(
                closure=lambda _: ["P196.Dependency", "P196.Fixture"],
                dependencies=lambda m: ["P196.Dependency"] if m=="P196.Fixture" else [])
            return A.make_gate_class(CORE).raw_snapshot(gate, "P196.Fixture")
        finally:
            CORE.LEAN = old

class IntegrityTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.f = Fixture(self.temp.name)

    def test_valid_metadata_fixture(self):
        result = self.f.validate()
        self.assertEqual(result["module"], "P196.Fixture")
        self.assertFalse(result["fresh_replay_in_aggregate_job"])
        self.assertEqual(I.validate_preparation(self.f.prepare, self.f.finite, PLAN)["status"], "ready")

    def test_source_and_scope_substitutions(self):
        original = copy.deepcopy(self.f.receipt)
        mutations = {
            "source_commit": "0"*40, "source_sha256": "0"*64, "exact_endpoints": ["Other.ok"],
            "module": "P196.Other", "shard": 7, "plan_sha256": "0"*64,
            "preparation_receipt_sha256": "0"*64, "protected_inputs": {},
            "source_origin": {}, "fresh_replay_required": False, "ledger_written": True,
            "aggregate_budget_acceptance_claimed": True, "status": "incomplete"}
        for field, value in mutations.items():
            with self.subTest(field=field):
                self.f.receipt = copy.deepcopy(original)
                self.f.receipt[field] = value
                with self.assertRaises(ValueError):
                    self.f.validate()

    def test_checker_substitution(self):
        self.f.receipt = copy.deepcopy(self.f.receipt)
        self.f.receipt["checker"]["commit"] = "0"*40
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_checker_shortcut_flag(self):
        self.f.receipt = copy.deepcopy(self.f.receipt)
        self.f.receipt["checker"]["invocation"].append("--fresh")
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_missing_phase(self):
        del self.f.receipt["phases"]["fresh_official_kernel_replay"]
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_nonzero_exit_even_when_marked_passed(self):
        self.f.change_phase("fresh_official_kernel_replay", "returncode", 1)
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_timeout_even_when_marked_passed(self):
        self.f.change_phase("compile", "wall_timeout", True)
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_process_not_fresh(self):
        self.f.change_phase("fresh_official_kernel_replay", "fresh_process", False)
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_resource_limit_relaxation(self):
        self.f.change_phase("compile", "limits", {**LIMITS, "wall_seconds": 999999})
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_noop_compile_command(self):
        self.f.change_phase("compile", "command", ["true"])
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_replay_wrong_module(self):
        self.f.change_phase("fresh_official_kernel_replay", "command",
                            self.f.checker["invocation"] + ["Init.Prelude"])
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_process_json_differs_from_inline_record(self):
        path = self.f.package/"compile/process.json"
        data = I.strict_json(path)
        data["elapsed_seconds"] = 50
        dump(path, data)
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_mutated_log(self):
        put(self.f.package/"replay/stdout.log", "changed")
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_custom_axiom_with_rehashed_logs(self):
        put(self.f.package/"audit/stdout.log", "'Fixture.ok' depends on axioms: [Custom.oracle]\n")
        self.f.change_phase("axiom_audit", "stdout_sha256", I.digest(self.f.package/"audit/stdout.log"))
        self.f.receipt["observed_axioms"] = {"Fixture.ok": ["Custom.oracle"]}
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_sorry_output_with_rehashed_logs(self):
        put(self.f.package/"compile/stdout.log", "declaration uses 'sorry'\n")
        self.f.change_phase("compile", "stdout_sha256", I.digest(self.f.package/"compile/stdout.log"))
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_wrong_audit_source(self):
        put(self.f.package/"Audit.lean", "import P196.Fixture\n#print axioms Other.ok\n")
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_forged_observed_axioms(self):
        self.f.receipt["observed_axioms"] = {"Fixture.ok": ["propext"]}
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_object_mutation(self):
        put(self.f.package/"object/P196/Fixture.olean", "changed object")
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_source_mutation(self):
        put(self.f.package/"source/lean/P196/Fixture.lean", self.f.source+"-- changed\n")
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_after_snapshot_mutation(self):
        changed = copy.deepcopy(self.f.snapshot)
        changed[0]["olean_sha256"] = "0"*64
        dump(self.f.package/"dependency_snapshot_after.json", changed)
        with self.assertRaises(ValueError):
            self.f.validate()

    def test_duplicate_snapshot_module(self):
        changed = [self.f.snapshot[0], *self.f.snapshot]
        with self.assertRaises(ValueError):
            I.validate_snapshot_shape(changed, "P196.Fixture")

    def test_restored_dependency_object_mutation(self):
        I.require_same_snapshot(self.f.snapshot, self.f.raw_snapshot())
        put(self.f.live/".lake/build/lib/lean/P196/Dependency.olean", "changed dependency")
        with self.assertRaises(ValueError):
            I.require_same_snapshot(self.f.snapshot, self.f.raw_snapshot())

    def test_restored_dependency_source_mutation(self):
        put(self.f.live/"P196/Dependency.lean", "import Lean\n--changed\n")
        with self.assertRaises(ValueError):
            I.require_same_snapshot(self.f.snapshot, self.f.raw_snapshot())

    def test_evidence_modified_after_intake(self):
        accepted = self.f.validate()
        put(self.f.package/"Audit.lean", "changed")
        with self.assertRaises(ValueError):
            I.unchanged_package(self.f.package, accepted["package_manifest"])

    def test_common_copies_must_match_objects(self):
        first = self.f.validate()
        second = copy.deepcopy(first)
        second["olean_sha256"] = "0"*64
        with self.assertRaises(ValueError):
            I.unique_imports([first, second], {"P196.Fixture"})

    def test_missing_imported_module(self):
        with self.assertRaises(ValueError):
            I.unique_imports([self.f.validate()], {"P196.Fixture", "P196.Missing"})

    def test_preparation_wrong_pin(self):
        self.f.preparation["driver_sha256"] = "0"*64
        dump(self.f.prepare/"receipt.json", self.f.preparation)
        with self.assertRaises(ValueError):
            I.validate_preparation(self.f.prepare, self.f.finite, PLAN)

    def test_preparation_modified_checker_source(self):
        record = self.f.process(self.f.prepare/"checker/source_status",
            ["git", "status", "--porcelain", "--untracked-files=no"], " M Main.lean\n")
        with self.assertRaises(ValueError):
            I.validate_preparation(self.f.prepare, self.f.finite, PLAN)

    def test_json_duplicate_key(self):
        path = Path(self.temp.name)/"duplicate.json"
        put(path, '{"status":"failed","status":"passed"}')
        with self.assertRaises(ValueError):
            I.strict_json(path)

    def test_symlink_file_rejected(self):
        alias = Path(self.temp.name)/"alias"
        alias.symlink_to(self.f.package/"receipt.json")
        with self.assertRaises(ValueError):
            I.checked_file(self.temp.name, "alias")

    def test_original_verify_is_not_reimplemented(self):
        cls = A.make_gate_class(CORE)
        self.assertIs(cls.verify, CORE.Gate.verify)
        self.assertNotIn("verify", cls.__dict__)

    def test_artifact_cohort_exactly_85(self):
        config = {"finite": {**self.f.finite, "workflow_path": "workflow.yml"}}
        rows = download.artifact_requests(config, PLAN)
        self.assertEqual(len(rows), 85)
        self.assertEqual(sum(row["kind"]=="leaf" for row in rows), 61)
        self.assertEqual(sum(row["kind"]=="common" for row in rows), 16)

class InheritedTrustTests(unittest.TestCase):
    def test_protected_git_input_cannot_be_omitted(self):
        changed = copy.deepcopy(PLAN)
        changed["protected_git_blobs"] = {}
        with self.assertRaises(ValueError):
            A.validate_inherited_configuration(changed, PLAN)

    def test_absence_check_cannot_be_omitted(self):
        changed = copy.deepcopy(PLAN)
        changed["absent_trusted_paths"] = []
        with self.assertRaises(ValueError):
            A.validate_inherited_configuration(changed, PLAN)

class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.archive = self.root/"artifact.zip"

    def make_zip(self, files):
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", UserWarning)
            with zipfile.ZipFile(self.archive, "w") as out:
                for name, content in files:
                    out.writestr(name, content)
        return I.digest(self.archive)

    def test_archive_roundtrip_and_path_order(self):
        checksum = self.make_zip([("Foo.lean","source"),("Foo/Bar.lean","nested"),
                                  ("receipt.json",'{"status":"passed"}')])
        destination = self.root/"unpacked"
        I.extract_zip(self.archive, destination, checksum)
        I.validate_extracted_zip(self.archive, destination)

    def test_mutable_extraction_cannot_replace_original_zip(self):
        checksum = self.make_zip([("receipt.json",'{"status":"failed"}')])
        destination = self.root/"unpacked"
        I.extract_zip(self.archive, destination, checksum)
        put(destination/"receipt.json",'{"status":"passed"}')
        with self.assertRaises(ValueError):
            I.validate_extracted_zip(self.archive, destination)

    def test_extra_unmanifested_extracted_file(self):
        checksum = self.make_zip([("receipt.json","fixture")])
        destination = self.root/"unpacked"
        I.extract_zip(self.archive, destination, checksum)
        put(destination/"extra","untrusted")
        with self.assertRaises(ValueError):
            I.validate_extracted_zip(self.archive, destination)

    def test_wrong_zip_hash(self):
        self.make_zip([("receipt.json","fixture")])
        with self.assertRaises(ValueError):
            I.extract_zip(self.archive, self.root/"unpacked", "0"*64)

    def test_path_traversal(self):
        checksum = self.make_zip([("../outside","bad")])
        with self.assertRaises(ValueError):
            I.extract_zip(self.archive, self.root/"unpacked", checksum)

    def test_absolute_path(self):
        checksum = self.make_zip([("/outside","bad")])
        with self.assertRaises(ValueError):
            I.extract_zip(self.archive, self.root/"unpacked", checksum)

    def test_duplicate_member(self):
        checksum = self.make_zip([("receipt.json","one"),("receipt.json","two")])
        with self.assertRaises(ValueError):
            I.extract_zip(self.archive, self.root/"unpacked", checksum)

    def test_symlink_member(self):
        row = zipfile.ZipInfo("link")
        row.create_system = 3
        row.external_attr = (stat.S_IFLNK | 0o777) << 16
        with zipfile.ZipFile(self.archive, "w") as out:
            out.writestr(row, "/outside")
        with self.assertRaises(ValueError):
            I.extract_zip(self.archive, self.root/"unpacked", I.digest(self.archive))

    def test_size_bound(self):
        checksum = self.make_zip([("large","x"*100)])
        with self.assertRaises(ValueError):
            I.extract_zip(self.archive, self.root/"unpacked", checksum, max_bytes=1)

    def test_cross_run_and_cross_commit_metadata(self):
        metadata = {"id": 123, "name": "expected", "size_in_bytes": 20, "expired": False,
                    "digest": "sha256:"+"a"*64, "workflow_run": {"id": 7, "head_sha": "b"*40}}
        expected = {"id":123, "name":"expected", "run_id":7, "source_commit":"b"*40}
        self.assertEqual(I.validate_artifact_metadata(metadata, expected), "a"*64)
        for field, value in (("id",8),("head_sha","c"*40)):
            with self.subTest(field=field):
                changed = copy.deepcopy(metadata)
                changed["workflow_run"][field] = value
                with self.assertRaises(ValueError):
                    I.validate_artifact_metadata(changed, expected)

    def test_missing_digest_and_expired_metadata(self):
        metadata = {"id": 123, "name": "expected", "expired": False,
                    "digest": "sha256:"+"a"*64, "workflow_run": {"id":7,"head_sha":"b"*40}}
        expected = {"name":"expected","run_id":7,"source_commit":"b"*40}
        for field, value in (("digest",""),("expired",True),("name","other")):
            with self.subTest(field=field):
                changed = {**metadata, field:value}
                with self.assertRaises(ValueError):
                    I.validate_artifact_metadata(changed, expected)

class DiscoveryRecoveryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        archive = self.root/"seed.zip"
        with zipfile.ZipFile(archive,"w") as out:
            out.writestr("fixture.json",'{"scope":"download-only synthetic fixture"}')
        self.zip_bytes = archive.read_bytes()
        self.zip_hash = I.digest(archive)
        finite = {"source_commit":"a"*40,"run_id":"7","run_attempt":"1","workflow_path":"workflow.yml"}
        base = {"source_commit":"b"*40,"run_id":"8","run_attempt":"1","artifact_id":9000,
                "artifact_name":"accepted-base","zip_sha256":self.zip_hash}
        self.config = {"repository":"taco-jpg/p196-algorithm","finite":finite,"base":base}
        self.run = {"id":7,"head_sha":finite["source_commit"],"run_attempt":1,
                    "path":"workflow.yml","status":"completed","conclusion":"success"}
        def metadata(identity,name,run,commit):
            return {"id":identity,"name":name,"size_in_bytes":len(self.zip_bytes),"expired":False,
                    "digest":"sha256:"+self.zip_hash,
                    "workflow_run":{"id":run,"head_sha":commit}}
        self.finite_rows = [metadata(i+1,row["name"],7,finite["source_commit"])
                            for i,row in enumerate(download.artifact_requests(self.config,PLAN))]
        self.base_rows = [metadata(9000,"accepted-base",8,base["source_commit"])]
        owner = self
        self.calls = []
        class FakeGitHub:
            def __init__(self,*args): pass
            def json(self,path): return copy.deepcopy(owner.run)
            def artifacts(self,run): return copy.deepcopy(owner.finite_rows if str(run)=="7" else owner.base_rows)
            def download(self,identity,destination):
                owner.calls.append(identity)
                Path(destination).write_bytes(owner.zip_bytes)
        self.fake = FakeGitHub

    def test_repeated_discovery_reuses_verified_extraction(self):
        with patch.object(download,"GitHub",self.fake):
            self.assertEqual(download.discover(self.config,PLAN,self.root/"out",dump),0)
            self.assertEqual(download.discover(self.config,PLAN,self.root/"out",dump),0)
        self.assertEqual(len(self.calls),86)

    def test_interrupted_extraction_is_recovered_from_pinned_zip(self):
        with patch.object(download,"GitHub",self.fake):
            self.assertEqual(download.discover(self.config,PLAN,self.root/"out",dump),0)
            extracted = self.root/"out/artifacts/1/extracted"
            put(extracted/"fixture.json","incomplete")
            self.assertEqual(download.discover(self.config,PLAN,self.root/"out",dump),0)
        self.assertEqual(len(self.calls),86)
        self.assertEqual(I.strict_json(self.root/"out/artifacts/1/extraction_recovery.json")["status"],
                         "replacing_incomplete_own_cache")

if __name__ == "__main__":
    unittest.main()



