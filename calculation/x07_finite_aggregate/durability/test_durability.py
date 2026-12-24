"""Small synthetic integrity/publication tests. No Lean, network, or real ref writes."""
from __future__ import annotations
import copy
import io
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bundle
import publish

SOURCE, PARENT, COMMIT, TREE = "1" * 40, "2" * 40, "3" * 40, "4" * 40

def make_zip(path, contents):
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, data in sorted(contents.items()):
            archive.writestr(name, data)

class Fixture:
    def __init__(self, root):
        self.root = Path(root)
        self.base_zip, self.report_zip = self.root / "base.zip", self.root / "verification.zip"
        self.ledger = b'{"synthetic_test_fixture_only":true,"original_entries":[1,2]}\n'
        report = bundle.canonical({"status": "passed", "source_commit": SOURCE,
            "phases": {key: {"status": "passed"} for key in ("rules", "build", "kernel_replay", "axioms")}})
        manifest = bundle.canonical({"source_commit": SOURCE, "run_id": "10", "run_attempt": "1",
            "gate_status": "passed", "report_sha256": bundle.sha_bytes(report),
            "source_closure_complete": True, "object_closure_complete": True})
        binding = bundle.canonical({"status": "EXACT_OFFICIAL_LEDGER_COPY",
            "entries_created_or_modified": False, "source_commit": SOURCE, "run_id": "10",
            "ledger_sha256": bundle.sha_bytes(self.ledger), "report_sha256": bundle.sha_bytes(report)})
        self.base_contents = {"manifest.json": manifest, "verification.json": report,
            "kernel-replay-ok.json": self.ledger, "native_replay_ledger_binding.json": binding,
            "lean/P196/A.lean": b"-- synthetic source fixture\n", "lean/P196/A.olean": b"synthetic object bytes"}
        make_zip(self.base_zip, self.base_contents)
        make_zip(self.report_zip, {"x07.json": report, "x07.log": b"synthetic log\n"})
        self.base = {"source_commit": SOURCE, "run_id": "10", "run_attempt": "1",
            "zip_sha256": bundle.sha_file(self.base_zip), "report_zip_sha256": bundle.sha_file(self.report_zip),
            "verification_sha256": bundle.sha_bytes(report)}
        self.native = {"manifest_sha256": bundle.sha_bytes(manifest), "ledger_member": "kernel-replay-ok.json",
            "ledger_sha256": bundle.sha_bytes(self.ledger), "binding_member": "native_replay_ledger_binding.json",
            "binding_sha256": bundle.sha_bytes(binding), "report_member": "x07.json"}
        self.builder = bundle.Builder(self.base_zip, self.report_zip, self.base, self.native)
        self.scope = {"aggregate_source_commit": SOURCE, "aggregate_run_id": "20", "aggregate_run_attempt": "1",
            "accepted_base": self.base, "native_evidence": self.native,
            "historical_leaf_modules": 61, "historical_common_modules": 2, "historical_receipt_copies": 77,
            "fresh_aggregate_modules": [{"module": f"synthetic.aggregate.{i}"} for i in range(4)]}
        bindings = {
            "evidence/aggregate/summary.json": "aggregate_summary_sha256",
            "evidence/aggregate/prepare/receipt.json": "aggregate_preparation_sha256",
            "evidence/aggregate/prepare/finite_intake.json": "historical_intake_sha256",
            "configuration/aggregate-manifest.json": "aggregate_manifest_sha256",
            "configuration/durability-policy.json": "durability_policy_sha256"}
        for logical, key in bindings.items():
            data = bundle.canonical({"synthetic": logical})
            self.add(logical, data)
            self.scope[key] = bundle.sha_bytes(data)
        self.receipts = []
        for index in range(81):
            logical = f"synthetic-receipts/{index}/receipt.json"
            data = bundle.canonical({"synthetic_test_only": index})
            self.add(logical, data)
            self.receipts.append({"kind": "historical" if index < 77 else "fresh_aggregate",
                                  "receipt_path": logical, "receipt_sha256": bundle.sha_bytes(data)})
        self.add("closure/lean/P196/A.lean", self.base_contents["lean/P196/A.lean"])
        self.add("closure/lean/P196/A.olean", self.base_contents["lean/P196/A.olean"])
        self.add("logs/first.log", b"identical original phase log\n")
        self.add("logs/second.log", b"identical original phase log\n")
        self.closure = [{"module": "P196.A", "imports": [], "source_path": "closure/lean/P196/A.lean",
            "source_sha256": bundle.sha_bytes(self.base_contents["lean/P196/A.lean"]),
            "object_path": "closure/lean/P196/A.olean",
            "object_sha256": bundle.sha_bytes(self.base_contents["lean/P196/A.olean"]),
            "trace_path": None, "trace_sha256": None}]
        self.evidence = {"receipts": self.receipts}
        self.destination = self.root / "durable"

    def add(self, logical, data):
        path = self.root / ("input-" + bundle.sha_bytes(logical.encode()))
        path.write_bytes(data)
        self.builder.add(logical, path)
        return path

    def write(self):
        return self.builder.write(self.destination, self.scope, self.closure, self.evidence)

    def mutate_manifest(self, change):
        path = self.destination / "proofs.zip"
        with zipfile.ZipFile(path) as archive:
            contents = {name: archive.read(name) for name in archive.namelist()}
        manifest = bundle.parse_json(contents["manifest.json"])
        change(manifest)
        contents["manifest.json"] = bundle.canonical(manifest)
        make_zip(path, contents)
        report_path = self.destination / "report.json"
        report = bundle.parse_json(report_path.read_bytes())
        report["manifest_sha256"] = bundle.sha_bytes(contents["manifest.json"])
        report["archives"]["proofs.zip"] = {"sha256": bundle.sha_file(path), "bytes": path.stat().st_size}
        report["logical_files"] = len(manifest["files"])
        report_path.write_bytes(bundle.canonical(report))

class PackageTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.fixture = Fixture(self.temporary.name)
    def tearDown(self):
        self.temporary.cleanup()
    def test_exact_archives_dedup_and_recovery(self):
        f = self.fixture
        f.write()
        report, manifest = bundle.verify(f.destination, expected_source=SOURCE)
        self.assertEqual(bundle.sha_file(f.base_zip), bundle.sha_file(f.destination / "accepted-base.zip"))
        self.assertEqual(bundle.sha_file(f.report_zip), bundle.sha_file(f.destination / "accepted-base-verification.zip"))
        self.assertEqual(manifest["files"]["logs/first.log"], manifest["files"]["logs/second.log"])
        self.assertEqual(manifest["files"]["closure/lean/P196/A.olean"]["storage"]["archive"], "accepted-base.zip")
        destination = f.root / "recovered"
        bundle.materialize(f.destination, destination, expected_source=SOURCE)
        self.assertEqual((destination / "accepted-base/kernel-replay-ok.json").read_bytes(), f.ledger)
        self.assertFalse(report["ledger_entries_created_or_modified"])
        self.assertEqual(report["lean_processes_started"], 0)
    def test_repeat_packaging_is_identical(self):
        f = self.fixture
        first = f.write()
        report = (f.destination / "report.json").read_bytes()
        self.assertEqual(first, f.write())
        self.assertEqual(report, (f.destination / "report.json").read_bytes())
    def test_input_changed_before_packaging(self):
        f = self.fixture
        path = f.add("logs/extra", b"immutable")
        path.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed during"):
            f.write()
    def test_conflicting_logical_entry(self):
        with self.assertRaisesRegex(ValueError, "conflicts"):
            self.fixture.add("logs/first.log", b"different")
    def test_evidence_snapshot_rejects_changed_log(self):
        f = self.fixture
        folder = f.root / "phase"
        folder.mkdir()
        path = folder / "stdout.log"
        path.write_bytes(b"original\n")
        captured = [{"path": "stdout.log", "bytes": 9, "sha256": bundle.sha_file(path)}]
        path.write_bytes(b"modified\n")
        with self.assertRaisesRegex(ValueError, "accepted digest"):
            f.builder.add_tree("evidence/phase", folder, captured)
    def test_wrong_native_ledger_pin(self):
        f = self.fixture
        native = {**f.native, "ledger_sha256": "0" * 64}
        with self.assertRaisesRegex(ValueError, "member changed"):
            bundle.validate_native_base(f.base_zip, f.report_zip, f.base, native)
    def test_ledger_modification_flag_is_rejected(self):
        f = self.fixture
        data = bundle.parse_json(f.base_contents["native_replay_ledger_binding.json"])
        data["entries_created_or_modified"] = True
        f.base_contents["native_replay_ledger_binding.json"] = bundle.canonical(data)
        make_zip(f.base_zip, f.base_contents)
        f.base["zip_sha256"] = bundle.sha_file(f.base_zip)
        f.native["binding_sha256"] = bundle.sha_bytes(f.base_contents["native_replay_ledger_binding.json"])
        with self.assertRaisesRegex(ValueError, "unchanged original ledger"):
            bundle.validate_native_base(f.base_zip, f.report_zip, f.base, f.native)
    def test_changed_archive(self):
        f = self.fixture
        f.write()
        with (f.destination / "proofs.zip").open("ab") as stream:
            stream.write(b"altered")
        with self.assertRaisesRegex(ValueError, "archive changed"):
            bundle.verify(f.destination, expected_source=SOURCE)
    def test_source_pin(self):
        self.fixture.write()
        with self.assertRaisesRegex(ValueError, "externally pinned"):
            bundle.verify(self.fixture.destination, expected_source=PARENT)
    def test_missing_dependency_even_after_rehash(self):
        f = self.fixture
        f.write()
        f.mutate_manifest(lambda m: m["closure"][0]["imports"].append("P196.Missing"))
        with self.assertRaisesRegex(ValueError, "dependency closure"):
            bundle.verify(f.destination, expected_source=SOURCE)
    def test_missing_receipt_even_after_rehash(self):
        f = self.fixture
        f.write()
        f.mutate_manifest(lambda m: m["evidence"]["receipts"].pop())
        with self.assertRaisesRegex(ValueError, "receipt inventory"):
            bundle.verify(f.destination, expected_source=SOURCE)
    def test_missing_trace_even_after_rehash(self):
        f = self.fixture
        f.write()
        f.mutate_manifest(lambda m: m["closure"][0].update(trace_sha256="a" * 64))
        with self.assertRaisesRegex(ValueError, "trace metadata"):
            bundle.verify(f.destination, expected_source=SOURCE)
    def test_unrelated_output_file_blocks(self):
        f = self.fixture
        f.write()
        (f.destination / "unrelated").write_text("preserve")
        with self.assertRaisesRegex(ValueError, "unrelated"):
            f.write()
        self.assertEqual((f.destination / "unrelated").read_text(), "preserve")
    def test_recovery_never_overwrites_destination(self):
        f = self.fixture
        f.write()
        destination = f.root / "existing"
        destination.mkdir()
        with self.assertRaisesRegex(ValueError, "already exists"):
            bundle.materialize(f.destination, destination, expected_source=SOURCE)
    def test_unsafe_archive_member(self):
        path = self.fixture.root / "unsafe.zip"
        make_zip(path, {"../escape": b"bad"})
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            bundle.zip_members(path)
    def test_archive_symlink(self):
        path = self.fixture.root / "link.zip"
        with zipfile.ZipFile(path, "w") as archive:
            row = zipfile.ZipInfo("link")
            row.external_attr = (stat.S_IFLNK | 0o777) << 16
            archive.writestr(row, "target")
        with self.assertRaisesRegex(ValueError, "symlink"):
            bundle.zip_members(path)

class PublicationTests(unittest.TestCase):
    def policy(self):
        return {"repository": publish.REPOSITORY, "publication": {"enabled": True,
            "branch": publish.TARGET, "expected_parent": PARENT, "directory": publish.PREFIX,
            "aggregate_job_name": "aggregate", "aggregate_workflow_path": ".github/workflows/test.yml"}}
    def report(self):
        return {"scope": {"aggregate_source_commit": SOURCE, "aggregate_run_id": "20", "aggregate_run_attempt": "1"},
                "archives": {name: {"sha256": bundle.sha_bytes(b"synthetic"), "bytes": 9} for name in bundle.PARTS}}
    def test_inactive_and_main_are_rejected(self):
        for field, value in (("enabled", False), ("branch", "main"), ("expected_parent", None)):
            policy = self.policy()
            policy["publication"][field] = value
            with self.assertRaises(ValueError):
                publish.validate_policy(policy)
    def test_tls_remains_enabled(self):
        with patch.dict(os.environ, {"GIT_SSL_NO_VERIFY": "1", "GIT_CONFIG_COUNT": "99"}):
            env = publish.git_environment("synthetic-token")
        self.assertNotIn("GIT_SSL_NO_VERIFY", env)
        settings = {env[f"GIT_CONFIG_KEY_{i}"]: env[f"GIT_CONFIG_VALUE_{i}"] for i in range(int(env["GIT_CONFIG_COUNT"]))}
        self.assertEqual(settings["http.sslVerify"], "true")
        self.assertEqual(settings["http.https://github.com/.sslVerify"], "true")
    def test_staged_blob_change_is_rejected(self):
        class Process:
            stdout = io.BytesIO(b"modified")
            def wait(self): return 0
        with patch.object(publish.subprocess, "Popen", return_value=Process()):
            with self.assertRaisesRegex(ValueError, "Staged publication bytes differ"):
                publish.verify_staged_blob("unused", {}, "a" * 40,
                    {"sha256": bundle.sha_bytes(b"original"), "bytes": 8})
    def test_dispatch_values_use_environment_not_shell_interpolation(self):
        workflow = (HERE / "workflow.template.yml").read_text()
        self.assertNotIn('"${{ inputs.', workflow)
        self.assertIn('X07_DURABILITY_POLICY: ${{ inputs.durability_policy }}', workflow)
        self.assertIn('--policy "$X07_DURABILITY_POLICY"', workflow)
    def test_stale_parent_blocks_before_fetch(self):
        calls = []
        with patch.object(publish, "run_git", side_effect=lambda *a, **k: calls.append(a[2])), \
             patch.object(publish, "remote_head", return_value="9" * 40):
            with self.assertRaisesRegex(ValueError, "advanced"):
                publish.push_bundle("unused", self.policy(), SOURCE, self.report(), "synthetic-token")
        self.assertFalse(any(row[0] in ("push", "fetch", "commit-tree") for row in calls))
    def fake_git(self, calls, directory):
        class Result:
            returncode, stdout = 0, ""
        def run(_folder, _env, args, **_kwargs):
            calls.append(args)
            result = Result()
            if args[0] == "rev-parse": result.stdout = PARENT
            elif args[0] == "cat-file": result.returncode = 1
            elif args[0] == "hash-object": result.stdout = "5" * 40
            elif args[0] == "write-tree": result.stdout = TREE
            elif args[0] == "commit-tree": result.stdout = COMMIT
            elif args[0] == "diff-tree":
                root = publish.PREFIX + "/" + SOURCE + "/20-1/"
                result.stdout = "\n".join(root + name for name in bundle.OUTPUTS)
            return result
        return run
    def test_only_nonforce_push_to_exact_owned_branch(self):
        with tempfile.TemporaryDirectory() as directory:
            for name in bundle.OUTPUTS: (Path(directory) / name).write_bytes(b"synthetic")
            calls = []
            with patch.object(publish, "run_git", side_effect=self.fake_git(calls, directory)), \
                 patch.object(publish, "remote_head", side_effect=[PARENT, PARENT, COMMIT]), \
                 patch.object(publish, "verify_staged_blob"):
                result = publish.push_bundle(directory, self.policy(), SOURCE, self.report(), "synthetic-token")
            self.assertEqual([row for row in calls if row[0] == "push"],
                             [["push", "--porcelain", "origin", COMMIT + ":refs/heads/" + publish.TARGET]])
            self.assertIn(["commit-tree", TREE, "-p", PARENT], calls)
            self.assertFalse(result["force_push"])
    def test_parent_race_blocks_push(self):
        with tempfile.TemporaryDirectory() as directory:
            for name in bundle.OUTPUTS: (Path(directory) / name).write_bytes(b"synthetic")
            calls = []
            with patch.object(publish, "run_git", side_effect=self.fake_git(calls, directory)), \
                 patch.object(publish, "remote_head", side_effect=[PARENT, "9" * 40]), \
                 patch.object(publish, "verify_staged_blob"):
                with self.assertRaisesRegex(ValueError, "advanced during"):
                    publish.push_bundle(directory, self.policy(), SOURCE, self.report(), "synthetic-token")
            self.assertFalse(any(row[0] == "push" for row in calls))
    def test_failed_aggregate_job_blocks_publication(self):
        class API:
            def json(self, path):
                if "/jobs?" in path:
                    return {"total_count": 1, "jobs": [{"name": "aggregate", "status": "completed", "conclusion": "failure"}]}
                return {"id": 20, "run_attempt": 1, "head_sha": SOURCE, "path": ".github/workflows/test.yml", "status": "in_progress"}
        with self.assertRaisesRegex(ValueError, "has not passed"):
            publish.validate_completed_job(API(), self.report()["scope"], SOURCE, self.policy()["publication"])

if __name__ == "__main__":
    unittest.main()
