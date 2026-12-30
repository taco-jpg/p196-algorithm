"""Exercise the boundary between historical receipts and migrated inputs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import audit_checkpoints
import checkpoint_migration
import checkpoint_history
from physical_migration import DEFAULT_MANIFEST, PhysicalMigration, git_blob


# Exact production provenance rows; runtime fixtures below rebind only their
# test repository identities and payloads, never the production source records.
_POST_BASELINE_EXAMPLES = json.loads(r'''[
  {
    "component": "report37",
    "row": {
      "path": "reports/boundaries/uniform-caps/right-three-cell-prefix-report-publication/manifest.json",
      "blob": "fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523",
      "sha256": "42b0394efc6424fa440e8c76885e64707b9a4c5fc28f847510632ccc3046c9cb",
      "bytes": 79301,
      "mode": "100644",
      "reason": "Exact post-baseline intake of the reviewed report37-payloads; original bytes and execution status are preserved.",
      "source_commit": "83e285b487a66b69104602da4a66ecec01b29b4c",
      "reference_policy": "historical",
      "immutable_evidence": true,
      "post_baseline_origin": {
        "source_commit": "f9cbfe341d87397c2d486840eae0f3d1d044b398",
        "source_path": "reports/research/AAECPrefixThreeReportIntake01/manifest.json",
        "source_blob": "fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523",
        "source_mode": "100644",
        "component_commit": "83e285b487a66b69104602da4a66ecec01b29b4c",
        "component_tree": "309ef4919f03df44e28db384984e309d6f18b050",
        "reference_policy": "historical",
        "original_execution_context": "Storage/reference snapshot: f9cbfe341d87397c2d486840eae0f3d1d044b398; original execution identities, statuses, source pins, archive-member names, helper guards, and original-path contracts remain authoritative and unchanged."
      }
    },
    "schema": "p196.prefix3_reports.no_ref_input.v1",
    "status": null,
    "reference_target": "../../../.github/workflows/verify.yml"
  },
  {
    "component": "research77",
    "row": {
      "path": "research/boundaries/seam228/root-prefix-17-4-13-5-closing-prefix-8-5-6-twelve-edge-integration-20261223/completed/source_manifest.json",
      "blob": "0b8858bab06a87b48637f056db29c99413feb4ef",
      "sha256": "1c53f998e85f92cdc8e0983ef1354547931289adfbddd93d07426c52651b83a0",
      "bytes": 8296,
      "mode": "100644",
      "reason": "Exact post-baseline intake of the reviewed research77-payloads; original bytes and execution status are preserved.",
      "source_commit": "6537168e55ec00c67fce3b86f9f2c602b8157903",
      "reference_policy": "historical",
      "immutable_evidence": true,
      "post_baseline_origin": {
        "source_commit": "8a17c5b481aa8e5d06f07f19143caad9594c6506",
        "source_path": "research/checkpoints/d64b-whole5-twelve856-main-20261223/completed/source_manifest.json",
        "source_blob": "0b8858bab06a87b48637f056db29c99413feb4ef",
        "source_mode": "100644",
        "component_commit": "6537168e55ec00c67fce3b86f9f2c602b8157903",
        "component_tree": "7c9eea483982da2c18fda7c369218af98adc494f",
        "reference_policy": "historical",
        "original_execution_context": "Exact frozen context retained in the Seam228 component manifest; storage identity is not fresh execution acceptance."
      }
    },
    "schema": "p196-completed-main-evidence-files-v1",
    "status": "CANONICAL_GATE_AND_INDEPENDENT_ACTUAL_REVIEW_PASS",
    "reference_target": "../COMPLETED.md"
  }
]''')


class CheckpointMigrationTests(unittest.TestCase):
    old_source = "lean/P196/Agent7/Result.lean"
    new_source = "lean/P196/Carry/FiniteReturn.lean"
    old_manifest = "reports/Agent7/source_manifest.json"
    new_manifest = "reports/carry/finite-return/provenance.json"
    before = b"import P196.Agent7.Dependency\n-- original proof identity\n"
    after = b"import P196.Carry.Dependency\n-- original proof identity\n"

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.git("init", "--quiet")
        self.document = {"schema_version": 1, "scope": "migration boundary fixture",
                         "moves": [], "edits": []}

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True,
                              capture_output=True).stdout

    def put(self, name, raw):
        target = self.root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        return raw

    @staticmethod
    def receipt(files):
        return json.dumps({"files": {name: {"sha256": hashlib.sha256(raw).hexdigest(),
                                             "bytes": len(raw)}
                                      for name, raw in files.items()}}).encode()

    def baseline(self, files):
        for name, raw in files.items():
            self.put(name, raw)
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", "baseline checkpoint")
        self.document["base_commit"] = self.git("rev-parse", "HEAD").decode().strip()

    def move(self, old, new, after=None, policy=None):
        source, target = self.root / old, self.root / new
        before = source.read_bytes()
        target.parent.mkdir(parents=True, exist_ok=True)
        source.rename(target)
        if after is None:
            after = before
        target.write_bytes(after)
        self.document["moves"].append({
            "old_path": old, "new_path": new,
            "old_blob": git_blob(before), "new_blob": git_blob(after),
            "old_mode": "100644", "new_mode": "100644", "reason": "Group by subject."})
        if policy is not None:
            self.document["moves"][-1]["reference_policy"] = policy
        if after != before:
            self.document["edits"].append({"path": new, "old_blob": git_blob(before),
                                            "new_blob": git_blob(after),
                                            "reason": "Reviewed exact reference changes."})

    def save_migration(self):
        self.put(DEFAULT_MANIFEST, json.dumps(self.document, indent=2).encode())

    def declare_historical(self, old):
        row = next((row for row in self.document["moves"] if row["old_path"] == old), None)
        if row is None:
            raw = self.git("show", self.document["base_commit"] + ":" + old)
            row = {"old_path": old, "new_path": old, "old_blob": git_blob(raw),
                   "new_blob": git_blob(raw), "old_mode": "100644", "new_mode": "100644",
                   "reason": "Individually retain this exact historical receipt."}
            self.document["moves"].append(row)
        row["reference_policy"] = "historical"

    def fixture(self, extra=None, changed_manifest=None):
        files = {self.old_source: self.before,
                 self.old_manifest: self.receipt({self.old_source: self.before})}
        files.update(extra or {})
        self.baseline(files)
        self.move(self.old_source, self.new_source, self.after)
        self.move(self.old_manifest, self.new_manifest, changed_manifest,
                  policy="historical" if changed_manifest is None else None)
        self.save_migration()

    def audit(self, verify_generated=False):
        with patch.object(audit_checkpoints, "ROOT", self.root), \
                patch.object(audit_checkpoints, "DATA", self.root / "docs/audit"):
            result = audit_checkpoints.run(verify_generated)
            self.assertEqual(audit_checkpoints.ROOT, self.root)
            return result

    def minimum_width_baseline(self):
        # Reuse the archive gate's exact bounded fixture, including the original
        # source/object/status pins, instead of mocking the named validator.
        from test_nonfull_b_minimum_width_archive import Serotine13MinimumWidthArchiveTests
        fixture = Serotine13MinimumWidthArchiveTests()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        files = {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                 for path in fixture.root.rglob("*") if path.is_file()
                 and ".git" not in path.relative_to(fixture.root).parts}
        self.baseline(files)
        self.assertEqual(self.audit()["failure_count"], 0)
        return fixture, files

    def test_relocated_live_named_manifest_cannot_fall_through_to_files_map(self):
        fixture, _ = self.minimum_width_baseline()
        malformed = dict(fixture.value, p196_status="resolved", files={})
        raw = json.dumps(malformed, indent=2).encode()
        self.put(fixture.name, raw)
        old_result = self.audit()
        self.assertGreater(old_result["failure_count"], 0)
        self.put(fixture.name, self.git("show", self.document["base_commit"] + ":" + fixture.name))
        destination = "research/nondecimal/minimum-width/source_manifest.json"
        self.move(fixture.name, destination, raw, policy="live")
        self.save_migration()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0, result)
        self.assertEqual(result["current_manifest_count"], 1)
        self.assertEqual(result["historical_manifest_count"], 0)
        row = result["manifests"][0]
        self.assertEqual(row["path"], destination)
        self.assertEqual(row["original_validator_path"], fixture.name)
        self.assertEqual(row["schema"], old_result["manifests"][0]["schema"])
        self.assertEqual(row["status"], "needs-schema-review")
        self.assertFalse(row["compiler_acceptance_claimed"])
        self.assertFalse(row["canonical_acceptance_claimed"])

    def test_live_named_packet_uses_current_payloads_after_valid_rename(self):
        fixture, files = self.minimum_width_baseline()
        prefix = "research/nondecimal/minimum-width/"
        for old in files:
            tail = Path(old).relative_to(fixture.folder).as_posix()
            new = prefix + ("provenance.json" if old == fixture.name else tail)
            self.move(old, new, policy="live")
        self.save_migration()
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["historical_manifest_count"], 0)
        self.assertEqual(result["current_manifest_count"], 1)
        self.assertTrue(all(row["resolved_path"].startswith(prefix) for row in result["records"]))
        self.assertFalse(result["manifests"][0]["compiler_acceptance_claimed"])
        old_source = (fixture.folder / fixture.source).as_posix()
        new_source = prefix + fixture.source
        original = files[old_source]
        corrupted = original + b"changed retained current bytes\n"
        self.put(new_source, corrupted)
        row = next(row for row in self.document["moves"] if row["old_path"] == old_source)
        row["new_blob"] = git_blob(corrupted)
        self.document["edits"].append({"path": new_source, "old_blob": git_blob(original),
            "new_blob": git_blob(corrupted), "reason": "Negative current-payload fixture."})
        self.save_migration()
        failed = self.audit()
        self.assertGreater(failed["failure_count"], 0, failed)
        self.assertTrue(any(row["resolved_path"] == new_source and row["status"] == "digest-mismatch"
                            for row in failed["records"]))

    def test_all_relocated_named_contracts_precede_generic_shape_recognizers(self):
        names = set(audit_checkpoints.HISTORICAL_CHECKPOINT_DOCUMENTS)
        names.update(audit_checkpoints.HISTORICAL_TRANSPORT_BINDINGS)
        names.update(audit_checkpoints.SEROTINE_ARCHIVE_MANIFEST_BLOBS)
        names.update(audit_checkpoints._SX_HANDLERS)
        names.update({audit_checkpoints.ARCHIVE17_TRANSPORT_PATH,
            audit_checkpoints.SEROTINE13_MINIMUM_WIDTH_MANIFEST,
            audit_checkpoints.SEROTINE13_PHYSICAL_HISTORY_MANIFEST,
            "research/checkpoints/serotine4-stationary-fourth-projection/SOURCE_MANIFEST.json",
            "research/checkpoints/serotine4-stationary-pathlift/publication/objects/manifest.json",
            "research/checkpoints/494839-w20-paired-ends/MANIFEST.json",
            "reports/research/W20Joint44/precompile-manifest.json",
            "research/checkpoints/494839-w20-reset-reuse/manifest.json",
            "research/checkpoints/494839-w20-support/manifest.json",
            "reports/research/W20ScalarT240PhaseMass/isolated-manifest.json",
            "docs/audit/history/fixture_lean_input_manifest.json",
            "docs/audit/lean_input_manifest.json"})
        malformed = b'{"files":{}}'
        self.baseline({name: malformed for name in names})
        for index, old in enumerate(sorted(names)):
            self.move(old, f"research/subjects/packet-{index}/provenance.json", policy="live")
        self.save_migration()
        result = self.audit()
        self.assertEqual(result["migration_validation"], "passed", result)
        self.assertEqual(result["current_manifest_count"], len(names), result)
        self.assertEqual(result["historical_manifest_count"], 0)
        self.assertGreaterEqual(result["failure_count"], len(names))
        for row in result["manifests"]:
            with self.subTest(original=row["original_validator_path"]):
                self.assertEqual(row["status"], "needs-schema-review")
                self.assertNotEqual(row["schema"], "relative file hash map")

    def test_live_and_absent_policies_cannot_inherit_historical_acceptance(self):
        self.fixture()
        row = next(row for row in self.document["moves"] if row["old_path"] == self.old_manifest)
        for policy in ("live", None, "historical"):
            with self.subTest(policy=policy):
                row.pop("reference_policy", None)
                if policy is not None:
                    row["reference_policy"] = policy
                self.save_migration()
                result = self.audit()
                historical = policy == "historical"
                self.assertEqual(result["historical_manifest_count"], int(historical))
                self.assertEqual(result["current_manifest_count"], int(not historical))
                self.assertEqual(result["failure_count"] == 0, historical)

    def test_unmoved_historical_receipt_requires_own_declaration(self):
        self.baseline({self.old_source: self.before,
                       self.old_manifest: self.receipt({self.old_source: self.before})})
        self.move(self.old_source, self.new_source, self.after)
        self.save_migration()
        current = self.audit()
        self.assertEqual(current["historical_manifest_count"], 0)
        self.assertGreater(current["failure_count"], 0)
        self.declare_historical(self.old_manifest)
        self.save_migration()
        historical = self.audit()
        self.assertEqual(historical["historical_manifest_count"], 1)
        self.assertEqual(historical["failure_count"], 0)

    def test_edited_manifest_cannot_be_declared_historical(self):
        self.fixture(changed_manifest=self.receipt({self.new_source: self.after}))
        self.declare_historical(self.old_manifest)
        self.save_migration()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["migration_validation"], "failed")

    def test_exact_renames_and_import_edit_preserve_only_historical_acceptance(self):
        self.fixture()
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["migration_validation"], "passed")
        self.assertEqual(result["historical_manifest_count"], 1)
        self.assertEqual(result["current_manifest_count"], 0)
        row = result["records"][0]
        self.assertEqual(row["manifest"], self.new_manifest)
        self.assertEqual(row["resolved_path"], self.new_source)
        self.assertEqual(row["original_resolved_path"], self.old_source)
        self.assertEqual(row["status"], "verified-historical-git")
        self.assertEqual(row["verification_scope"], "historical-baseline-only")
        self.assertEqual(row["snapshot_commit"], self.document["base_commit"])
        self.assertEqual(row["snapshot_sha256"], hashlib.sha256(self.before).hexdigest())
        self.assertEqual(row["snapshot_git_blob_sha1"], git_blob(self.before))
        self.assertEqual(row["actual_sha256"], hashlib.sha256(self.after).hexdigest())
        self.assertEqual(row["actual_git_blob_sha1"], git_blob(self.after))
        self.assertNotEqual(row["snapshot_sha256"], row["actual_sha256"])
        self.assertFalse((self.root / self.old_source).exists())
        self.assertFalse((self.root / self.old_manifest).exists())

    def test_external_view_uses_explicit_inventory_and_exact_source_bytes(self):
        same = "reports/Agent7/note.txt"
        self.fixture(extra={same: b"unchanged historical note\n"})
        original = audit_checkpoints._run_snapshot
        observed = []

        def inspect(*args, **kwargs):
            if audit_checkpoints.ROOT != self.root:
                view = audit_checkpoints.ROOT
                self.assertFalse(view.is_relative_to(self.root))
                self.assertIn(self.old_source, kwargs["inventory"])
                self.assertEqual(kwargs["selected_manifests"], {self.old_manifest})
                self.assertEqual((view / self.old_source).read_bytes(), self.before)
                self.assertFalse(os.path.samefile(view / self.old_source, self.root / self.new_source))
                self.assertTrue(os.path.samefile(view / same, self.root / same))
                self.assertTrue((view / ".git").read_text().startswith("gitdir: "))
                observed.append(view)
            return original(*args, **kwargs)

        with patch.object(audit_checkpoints, "_run_snapshot", side_effect=inspect):
            result = self.audit()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(len(observed), 1)
        self.assertFalse(observed[0].exists())

    def test_corrupted_destination_is_rejected_before_either_audit(self):
        self.fixture()
        self.put(self.new_source, b"corrupt destination\n")
        with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
            result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        snapshot.assert_not_called()
        self.assertTrue(any("reviewed new blob" in error for error in result["migration_errors"]))

    def test_complete_baseline_validation_detects_unrelated_deletion(self):
        self.fixture(extra={"research/unique.txt": b"preserve unique failed argument\n"})
        (self.root / "research/unique.txt").unlink()
        with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
            result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        snapshot.assert_not_called()
        self.assertTrue(any("unique.txt" in error for error in result["migration_errors"]))

    def test_edited_manifest_with_renamed_basename_checks_current_source(self):
        self.fixture(changed_manifest=self.receipt({self.new_source: self.after}))
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["historical_manifest_count"], 0)
        self.assertEqual(result["current_manifest_count"], 1)
        self.assertEqual(result["records"][0]["verification_scope"], "physical-current-tree")
        self.assertEqual(result["records"][0]["status"], "verified")
        self.assertEqual(result["records"][0]["actual_sha256"], hashlib.sha256(self.after).hexdigest())

    def test_edited_manifest_is_never_restored_for_unchanged_packet(self):
        original_receipt = self.receipt({self.old_source: self.before})
        dependent = "reports/Other/manifest.json"
        self.fixture(extra={dependent: self.receipt({self.old_manifest: original_receipt})},
                     changed_manifest=self.receipt({self.new_source: self.after}))
        self.declare_historical(dependent)
        self.save_migration()
        original = audit_checkpoints._run_snapshot

        def inspect(*args, **kwargs):
            if audit_checkpoints.ROOT != self.root:
                self.assertNotIn(self.old_manifest, kwargs["inventory"])
                self.assertFalse((audit_checkpoints.ROOT / self.old_manifest).exists())
            return original(*args, **kwargs)

        with patch.object(audit_checkpoints, "_run_snapshot", side_effect=inspect):
            result = self.audit()
        self.assertEqual(result["failure_count"], 1, result)
        self.assertIn(self.old_manifest, result["historical_excluded_manifests"])
        row = next(row for row in result["records"] if row["manifest"] == dependent)
        self.assertEqual(row["status"], "missing")
        self.assertEqual(row["verification_scope"], "historical-baseline-only")

    def test_new_manifest_never_looks_up_virtual_old_source(self):
        self.fixture()
        name = "reports/carry/new_manifest.json"
        self.put(name, self.receipt({self.old_source: self.before}))
        missing = self.audit()
        row = next(row for row in missing["records"] if row["manifest"] == name)
        self.assertEqual(row["status"], "missing")
        self.assertEqual(row["verification_scope"], "physical-current-tree")
        self.assertGreater(missing["failure_count"], 0)
        self.put(name, self.receipt({self.new_source: self.before}))
        stale = self.audit()
        row = next(row for row in stale["records"] if row["manifest"] == name)
        self.assertEqual(row["status"], "digest-mismatch")
        self.put(name, self.receipt({self.new_source: self.after}))
        current = self.audit()
        self.assertEqual(current["failure_count"], 0, current)
        self.assertEqual(current["historical_manifest_count"], 1)
        self.assertEqual(current["current_manifest_count"], 1)

    def test_malformed_physical_json_and_jsonl_cannot_hide_in_baseline_view(self):
        for suffix, before, after in [("json", b'{"kept":true}\n', b"not valid JSON\n"),
                                      ("jsonl", b'{"kept":true}\n', b'{"kept":true}\nnot JSON\n')]:
            with self.subTest(suffix=suffix):
                folder = self.root / suffix
                folder.mkdir()
                original_root = self.root
                self.root = folder
                self.git("init", "--quiet")
                self.document = {"schema_version": 1, "scope": "syntax fixture", "moves": [], "edits": []}
                self.fixture(extra={"results/data." + suffix: before})
                self.move("results/data." + suffix, "results/carry/data." + suffix, after)
                self.save_migration()
                with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
                    result = self.audit()
                self.assertGreater(result["failure_count"], 0)
                self.assertEqual(result["structured_data"]["errors"][0]["path"], "results/carry/data." + suffix)
                snapshot.assert_not_called()
                self.root = original_root

    def test_concurrent_source_mutation_invalidates_entire_audit(self):
        self.fixture()
        original = audit_checkpoints._run_snapshot

        def mutate(*args, **kwargs):
            result = original(*args, **kwargs)
            if audit_checkpoints.ROOT != self.root:
                self.put(self.new_source, self.after + b"-- concurrent change\n")
            return result

        with patch.object(audit_checkpoints, "_run_snapshot", side_effect=mutate):
            result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["records"], [])
        self.assertTrue(any("inputs changed during" in error for error in result["migration_errors"]))

    def test_concurrent_migration_manifest_mutation_is_rejected(self):
        self.fixture()
        original = audit_checkpoints._run_snapshot

        def mutate(*args, **kwargs):
            result = original(*args, **kwargs)
            if audit_checkpoints.ROOT != self.root:
                self.put(DEFAULT_MANIFEST, (self.root / DEFAULT_MANIFEST).read_bytes() + b"\n")
            return result

        with patch.object(audit_checkpoints, "_run_snapshot", side_effect=mutate):
            result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        self.assertTrue(any("manifest changed during" in error for error in result["migration_errors"]))

    def test_preexisting_historical_failure_is_not_relabelled_as_passed(self):
        self.fixture(extra={"reports/incorrect_manifest.json": self.receipt({self.old_source: b"incorrect bytes\n"})})
        self.declare_historical("reports/incorrect_manifest.json")
        self.save_migration()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        row = next(row for row in result["records"] if row["manifest"] == "reports/incorrect_manifest.json")
        self.assertEqual(row["status"], "digest-mismatch")
        self.assertEqual(row["verification_scope"], "historical-baseline-only")
        self.assertIn("differ", row["historical_detail"])

    def test_generated_gate_executes_only_current_resolved_program(self):
        old_folder = str(Path(audit_checkpoints.GENERATED_MANIFEST).parent)
        new_folder = "calculation/carry/three-cell-witness"
        contents = {
            "verify.py": b'raise RuntimeError("Historical program must never run")\n',
            "model.py": b"# baseline model\n", "lat2.txt": b"0\n",
            "counterexample.json": b"{}\n", "manifest.json": b'{}\n'}
        self.baseline({old_folder + "/" + name: raw for name, raw in contents.items()})
        current_script = b'from pathlib import Path\nassert "three-cell-witness" in str(Path(__file__))\nprint("current checker ran")\n'
        for name in contents:
            self.move(old_folder + "/" + name, new_folder + "/" + name,
                      current_script if name == "verify.py" else None)
        self.save_migration()
        stale = self.audit()
        self.assertEqual(stale["failure_count"], 1, stale)
        result = self.audit(verify_generated=True)
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["historical_manifest_count"], 0)
        row = result["generated_objects"][0]
        self.assertEqual(row["verification_scope"], "physical-current-tree")
        self.assertEqual(row["manifest"], new_folder + "/manifest.json")
        self.assertIn("current checker ran", row["output"])
        self.assertEqual(row["input_sha256"][new_folder + "/verify.py"], hashlib.sha256(current_script).hexdigest())

    def test_older_pinned_snapshot_is_not_overwritten_by_migration_baseline(self):
        self.fixture()
        snapshot = "1" * 40
        older = b"older source pinned by historical receipt\n"
        result = {"manifests": [], "records": [{
            "manifest": self.old_manifest, "resolved_path": self.old_source,
            "status": "verified-historical-git", "snapshot_commit": snapshot,
            "snapshot_path": self.old_source, "snapshot_sha256": hashlib.sha256(older).hexdigest(),
            "snapshot_git_blob_sha1": git_blob(older), "snapshot_bytes": len(older)}],
            "generated_objects": [], "summary_checks": [], "structured_data": {"errors": []}}
        migration = PhysicalMigration(self.root, self.document)
        checkpoint_migration._translate_historical(
            result, migration,
            {self.new_source: checkpoint_migration._identity_bytes(self.after, "100644"),
             self.new_manifest: checkpoint_migration._identity_bytes((self.root / self.new_manifest).read_bytes(), "100644")},
            {self.old_source: checkpoint_migration._identity_bytes(self.before, "100644"),
             self.old_manifest: checkpoint_migration._identity_bytes((self.root / self.new_manifest).read_bytes(), "100644")})
        row = result["records"][0]
        self.assertEqual(row["snapshot_commit"], snapshot)
        self.assertEqual(row["snapshot_sha256"], hashlib.sha256(older).hexdigest())
        self.assertEqual(row["baseline_identity"]["sha256"], hashlib.sha256(self.before).hexdigest())
        self.assertEqual(row["actual_sha256"], hashlib.sha256(self.after).hexdigest())

    def test_edited_summary_is_checked_only_in_current_scope(self):
        summary = {"lane_summaries": {
            "research_synthesis": {"decimal_cases": 2, "unsat_scoped_cases": 1,
                                   "unknown_timeout_cases": 1},
            "research_ancestry": {"constructive_cases": 3, "outcomes": {"UNSAT": 2, "UNKNOWN": 1}}},
            "overall_synthesis_summary": {"models": 5, "narrow_unsat": 3, "unknown_timeouts": 2}}
        self.fixture(extra={checkpoint_migration._SUMMARY: json.dumps(summary).encode()})
        summary["overall_synthesis_summary"]["models"] = 99
        self.move(checkpoint_migration._SUMMARY, "results/search/checkpoint.json", json.dumps(summary).encode())
        self.save_migration()
        result = self.audit()
        self.assertEqual(result["failure_count"], 1, result)
        current = [row for row in result["summary_checks"]
                   if row["verification_scope"] == "physical-current-tree"]
        historical = [row for row in result["summary_checks"]
                      if row["verification_scope"] == "historical-baseline-only"]
        self.assertEqual(len(current), 3)
        self.assertEqual(len(historical), 0)
        self.assertEqual(sum(row["status"] == "inconsistent" for row in current), 1)
        self.assertTrue(all(row["status"] == "consistent" for row in historical))

    def test_current_output_hashes_are_checked_but_not_serialized_into_themselves(self):
        original_output = b'{"generated_objects": []}\n'
        current_output = b'{"generated_objects": [], "scope": "previous current output"}\n'
        name = "reports/history_manifest.json"
        self.fixture(extra={checkpoint_migration._PREVIOUS: original_output,
                            name: self.receipt({checkpoint_migration._PREVIOUS: original_output})})
        self.declare_historical(name)
        self.put(checkpoint_migration._PREVIOUS, current_output)
        self.document["edits"].append({"path": checkpoint_migration._PREVIOUS,
                                        "old_blob": git_blob(original_output),
                                        "new_blob": git_blob(current_output),
                                        "reason": "Regenerated checkpoint output."})
        self.save_migration()
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        row = next(row for row in result["records"] if row["manifest"] == name)
        self.assertEqual(row["snapshot_sha256"], hashlib.sha256(original_output).hexdigest())
        self.assertIn("current_identity_omitted", row)
        self.assertNotIn("actual_sha256", row)
        serialized = json.dumps(result)
        self.assertNotIn(hashlib.sha256(current_output).hexdigest(), serialized)
        self.assertNotIn(git_blob(current_output), serialized)
        self.assertNotIn(hashlib.sha256((self.root / DEFAULT_MANIFEST).read_bytes()).hexdigest(), serialized)

    def test_archive_member_hash_is_never_replaced_by_container_hash(self):
        old, new = "research/Agent7/objects.zip", "research/carry/objects.zip"
        archive, member = b"immutable archive fixture", b"exact member bytes"
        self.fixture(extra={old: archive})
        self.move(old, new)
        self.save_migration()
        result = {"manifests": [], "records": [{
            "manifest": self.old_manifest, "resolved_path": old + "!Result.olean",
            "status": "verified-archived-object", "actual_sha256": hashlib.sha256(member).hexdigest(),
            "bytes": len(member)}], "generated_objects": [], "summary_checks": [],
            "structured_data": {"errors": []}}
        migration = PhysicalMigration(self.root, self.document)
        checkpoint_migration._translate_historical(
            result, migration,
            {new: checkpoint_migration._identity_bytes(archive, "100644"),
             self.new_manifest: checkpoint_migration._identity_bytes((self.root / self.new_manifest).read_bytes(), "100644")},
            {old: checkpoint_migration._identity_bytes(archive, "100644"),
             self.old_manifest: checkpoint_migration._identity_bytes((self.root / self.new_manifest).read_bytes(), "100644")})
        row = result["records"][0]
        self.assertEqual(row["resolved_path"], new + "!Result.olean")
        self.assertEqual(row["snapshot_sha256"], hashlib.sha256(member).hexdigest())
        self.assertEqual(row["actual_sha256"], hashlib.sha256(member).hexdigest())
        self.assertEqual(row["current_archive_identity"]["sha256"], hashlib.sha256(archive).hexdigest())
        self.assertNotEqual(row["actual_sha256"], row["current_archive_identity"]["sha256"])

    def test_new_symlink_cannot_supply_current_payloads(self):
        self.fixture()
        (self.root / "linked-source.lean").symlink_to(self.root / self.new_source)
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        self.assertTrue(any("symbolic link" in error for error in result["migration_errors"]))

    def post_baseline_fixture(self, *, bad_digest=False):
        """Use production provenance shapes with synthetic, non-reserved roles."""
        fixtures, initial = [], {}
        for index, example in enumerate(_POST_BASELINE_EXAMPLES):
            example = json.loads(json.dumps(example))
            if example["component"] == "report37":
                # Synthetic bytes cannot satisfy the exact pinned AAEC delivery.
                # Keep the production rows above intact for metadata-only checks.
                example["row"]["post_baseline_origin"]["source_path"] = (
                    "reports/research/PostBaselineTransportFixture/manifest.json")
            old = example["row"]["post_baseline_origin"]["source_path"]
            target = example["reference_target"]
            probe = os.path.normpath((Path(old).parent / target).as_posix())
            initial[probe] = ("fixed baseline " + str(index) + "\n").encode()
            fixtures.append({"source_path": old, "canonical_path": example["row"]["path"],
                             "target": target, "probe": probe, "example": example})
        self.baseline(initial)
        for index, fixture in enumerate(fixtures):
            original = ("original post-baseline payload " + str(index) + "\n").encode()
            fixture["original_probe"] = original
            self.put(fixture["probe"], original)
            expected = b"preserved original mismatch\n" if bad_digest and index == 1 else original
            value = {"schema": fixture["example"]["schema"],
                     "files": {fixture["target"]: {
                         "sha256": hashlib.sha256(expected).hexdigest(), "bytes": len(original)}}}
            if fixture["example"]["status"] is not None:
                value["status"] = fixture["example"]["status"]
            raw = json.dumps(value, indent=2).encode()
            fixture["raw"] = raw
            self.put(fixture["source_path"], raw)
            self.git("add", "--all")
            self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                     "commit", "--quiet", "-m", "original post-baseline context " + str(index))
            fixture["source_commit"] = self.git("rev-parse", "HEAD").decode().strip()
        for index, fixture in enumerate(fixtures):
            self.put(fixture["probe"], initial[fixture["probe"]])
            new_probe = "tools/post-baseline-fixture/current-" + str(index) + ".txt"
            current_probe = ("different current payload " + str(index) + "\n").encode()
            self.move(fixture["probe"], new_probe, current_probe, policy="live")
            fixture.update(current_probe_path=new_probe, current_probe=current_probe)
            destination = self.root / fixture["canonical_path"]
            destination.parent.mkdir(parents=True, exist_ok=True)
            (self.root / fixture["source_path"]).rename(destination)
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", "separate destination component")
        component = self.git("rev-parse", "HEAD").decode().strip()
        component_tree = self.git("rev-parse", "HEAD^{tree}").decode().strip()
        self.document["new_files"] = []
        for fixture in fixtures:
            row = json.loads(json.dumps(fixture["example"]["row"]))
            row.update(blob=git_blob(fixture["raw"]), bytes=len(fixture["raw"]),
                       sha256=hashlib.sha256(fixture["raw"]).hexdigest(),
                       source_commit=component,
                       reason="Hermetic identity fixture derived from the exported provenance row.")
            row["post_baseline_origin"].update(
                source_commit=fixture["source_commit"], source_blob=row["blob"],
                component_commit=component, component_tree=component_tree,
                original_execution_context="Hermetic test identities; no production acceptance claim.")
            self.document["new_files"].append(row)
        self.save_migration()
        return fixtures, component

    def test_post_baseline_real_rows_use_separate_original_contexts(self):
        fixtures, component = self.post_baseline_fixture()
        original = audit_checkpoints._run_snapshot
        observed = []
        by_old = {fixture["source_path"]: fixture for fixture in fixtures}

        def inspect(*args, **kwargs):
            if audit_checkpoints.ROOT != self.root:
                self.assertFalse(args[0])
                self.assertFalse(kwargs["include_summary"])
                self.assertEqual(len(kwargs["selected_manifests"]), 1)
                old = next(iter(kwargs["selected_manifests"]))
                fixture = by_old[old]
                view = audit_checkpoints.ROOT
                self.assertEqual(kwargs["validator_roles"], {old: old})
                self.assertEqual((view / old).read_bytes(), fixture["raw"])
                self.assertEqual((view / fixture["probe"]).read_bytes(), fixture["original_probe"])
                self.assertFalse(os.path.samefile(view / old, self.root / fixture["canonical_path"]))
                observed.append(view)
            return original(*args, **kwargs)

        with patch.object(audit_checkpoints, "_run_snapshot", side_effect=inspect):
            result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["post_baseline_historical_manifest_count"], 2)
        self.assertEqual(result["baseline_historical_manifest_count"], 0)
        self.assertEqual(result["current_manifest_count"], 0)
        self.assertEqual(len(observed), 2)
        self.assertTrue(all(not view.exists() for view in observed))
        for fixture in fixtures:
            row = next(row for row in result["records"]
                       if row["manifest"] == fixture["canonical_path"])
            self.assertEqual(row["original_validator_path"], fixture["source_path"])
            self.assertEqual(row["snapshot_commit"], fixture["source_commit"])
            self.assertNotEqual(row["snapshot_commit"], component)
            self.assertEqual(row["migration_baseline_commit"], self.document["base_commit"])
            self.assertEqual(row["snapshot_path"], fixture["probe"])
            self.assertIn("..", row["original_resolved_path"])
            self.assertEqual(row["resolved_path"], fixture["current_probe_path"])
            self.assertEqual(row["snapshot_sha256"], hashlib.sha256(fixture["original_probe"]).hexdigest())
            self.assertEqual(row["actual_sha256"], hashlib.sha256(fixture["current_probe"]).hexdigest())
            self.assertNotEqual(row["snapshot_sha256"], row["actual_sha256"])
            self.assertEqual(row["verification_scope"], "historical-post-baseline-only")
            self.assertEqual(row["status"], "verified-historical-git")
            self.assertFalse(row["current_source_acceptance_claimed"])

    def test_post_baseline_missing_or_live_policy_keeps_current_scope(self):
        self.post_baseline_fixture()
        original = json.loads(json.dumps(self.document))
        for variant in ("unlisted", "no-origin", "no-policy", "live", "not-immutable",
                        "integer-immutable", "live-origin"):
            with self.subTest(variant=variant):
                self.document = json.loads(json.dumps(original))
                if variant == "unlisted":
                    self.document["new_files"] = []
                for row in self.document["new_files"]:
                    if variant == "no-origin":
                        row.pop("post_baseline_origin")
                    elif variant == "no-policy":
                        row.pop("reference_policy")
                    elif variant == "live":
                        row["reference_policy"] = "live"
                    elif variant == "not-immutable":
                        row["immutable_evidence"] = False
                    elif variant == "integer-immutable":
                        row["immutable_evidence"] = 1
                    elif variant == "live-origin":
                        row["post_baseline_origin"]["reference_policy"] = "live"
                self.save_migration()
                result = self.audit()
                self.assertEqual(result["post_baseline_historical_manifest_count"], 0, result)
                self.assertEqual(result["current_manifest_count"], 2)
                self.assertGreater(result["failure_count"], 0)
                self.assertTrue(all(row["verification_scope"] == "physical-current-tree"
                                    for row in result["records"]))

    def test_post_baseline_unbound_metadata_fails_before_any_snapshot(self):
        self.post_baseline_fixture()
        original = json.loads(json.dumps(self.document))
        cases = (
            ("source_commit", "abc"),
            ("source_commit", True),
            ("source_commit", original["new_files"][0]["blob"]),
            ("source_commit", self.document["base_commit"]),
            ("source_path", "../manifest.json"),
            ("source_path", "/manifest.json"),
            ("source_path", "reports//manifest.json"),
            ("source_path", "reports/absent/manifest.json"),
            ("source_blob", "0" * 40),
            ("source_mode", "100755"),
        )
        for field, value in cases:
            with self.subTest(field=field, value=value):
                self.document = json.loads(json.dumps(original))
                self.document["new_files"][0]["post_baseline_origin"][field] = value
                self.save_migration()
                with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
                    result = self.audit()
                snapshot.assert_not_called()
                self.assertEqual(result["migration_validation"], "failed")
        for field, value in (("sha256", "0" * 64), ("bytes", True), ("bytes", 1)):
            with self.subTest(current_field=field):
                self.document = json.loads(json.dumps(original))
                self.document["new_files"][0][field] = value
                self.save_migration()
                with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
                    result = self.audit()
                snapshot.assert_not_called()
                self.assertEqual(result["migration_validation"], "failed")

    def test_post_baseline_changed_body_cannot_repin_itself_as_frozen(self):
        fixtures, _ = self.post_baseline_fixture()
        row = self.document["new_files"][0]
        changed = fixtures[0]["raw"] + b"\n"
        self.put(row["path"], changed)
        row.update(blob=git_blob(changed), sha256=hashlib.sha256(changed).hexdigest(), bytes=len(changed))
        row["post_baseline_origin"]["source_blob"] = row["blob"]
        self.save_migration()
        with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
            result = self.audit()
        snapshot.assert_not_called()
        self.assertEqual(result["migration_validation"], "failed")
        self.assertTrue(any("exact commit" in error for error in result["migration_errors"]))

    def test_post_baseline_original_failure_is_not_promoted(self):
        fixtures, _ = self.post_baseline_fixture(bad_digest=True)
        result = self.audit()
        row = next(row for row in result["records"] if row["manifest"] == fixtures[1]["canonical_path"])
        self.assertEqual(result["failure_count"], 1, result)
        self.assertEqual(row["status"], "digest-mismatch")
        self.assertEqual(row["historical_status"], "digest-mismatch")
        self.assertEqual(row["snapshot_commit"], fixtures[1]["source_commit"])
        self.assertFalse(row["current_source_acceptance_claimed"])

    def test_post_baseline_generated_claim_cannot_select_original_execution(self):
        self.post_baseline_fixture()
        self.document["new_files"][0]["post_baseline_origin"]["source_path"] = audit_checkpoints.GENERATED_MANIFEST
        self.save_migration()
        with patch.object(audit_checkpoints, "_run_snapshot") as snapshot:
            result = self.audit(verify_generated=True)
        snapshot.assert_not_called()
        self.assertEqual(result["migration_validation"], "failed")
        self.assertTrue(any("Generated inputs" in error for error in result["migration_errors"]))

    def test_post_baseline_result_normalization_cannot_escape_original_tree(self):
        for example in _POST_BASELINE_EXAMPLES:
            old = example["row"]["post_baseline_origin"]["source_path"]
            produced = (Path(old).parent / example["reference_target"]).as_posix()
            self.assertEqual(checkpoint_migration._post_baseline_original_path(produced),
                             os.path.normpath(produced))
        for name in ("../outside", "a/../../outside", "/outside", "a\\outside",
                     "a//outside", "a/\0outside"):
            with self.subTest(path=name), self.assertRaises(ValueError):
                checkpoint_migration._post_baseline_original_path(name)

    def test_post_baseline_history_prefetch_uses_nested_original_commit(self):
        production = {"moves": [], "new_files": [example["row"] for example in _POST_BASELINE_EXAMPLES]}
        roles = checkpoint_history.selected_manifests(
            production, {row["path"] for row in production["new_files"]})
        origins = checkpoint_history.post_baseline_origins(production, frozen_only=True)
        for row in production["new_files"]:
            self.assertEqual(roles[row["path"]], row["post_baseline_origin"]["source_path"])
            self.assertEqual(origins[row["path"]]["source_commit"],
                             row["post_baseline_origin"]["source_commit"])
            self.assertNotEqual(origins[row["path"]]["source_commit"], row["source_commit"])
        fixtures, component = self.post_baseline_fixture()
        constants = ("COMPACT21_RECOVERY_SOURCE = " + repr("1" * 40) + "\n"
                     "HISTORICAL_TRANSPORT_BINDINGS = {}\n"
                     "HISTORICAL_CHECKPOINT_DOCUMENTS = {}\n"
                     "STRICT_PACKET_SCHEMAS = {'fixture-strict'}\n"
                     "GENERATED_MANIFEST = " + repr(audit_checkpoints.GENERATED_MANIFEST) + "\n")
        self.put("tools/audit_checkpoints.py", constants.encode())
        # Non-manifest frozen payloads also need the commits validated by the
        # adapter; ordinary nested commit-looking fields confer no such role.
        old_note, new_note = "research/original-context/note.json", "research/retained-context/note.json"
        raw = b"{}\n"
        self.put(old_note, raw)
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", "original non-manifest frozen payload")
        note_commit = self.git("rev-parse", "HEAD").decode().strip()
        (self.root / new_note).parent.mkdir(parents=True, exist_ok=True)
        (self.root / old_note).rename(self.root / new_note)
        row = json.loads(json.dumps(self.document["new_files"][0]))
        row.update(path=new_note, blob=git_blob(raw), sha256=hashlib.sha256(raw).hexdigest(), bytes=len(raw))
        row["post_baseline_origin"].update(source_commit=note_commit, source_path=old_note,
                                          source_blob=git_blob(raw))
        self.document["new_files"].append(row)
        self.save_migration()
        self.git("add", "--all")
        commits = checkpoint_history.required_commits(self.root)
        self.assertTrue({fixture["source_commit"] for fixture in fixtures} <= set(commits))
        self.assertIn(note_commit, commits)
        self.assertNotIn(component, commits)
        current_path = self.root / fixtures[0]["canonical_path"]
        original_raw = current_path.read_bytes()
        for changed in ("valid-json-bytes", "executable-mode"):
            with self.subTest(prefetch_change=changed):
                try:
                    if changed == "valid-json-bytes":
                        current_path.write_bytes(original_raw + b"\n")
                    else:
                        current_path.chmod(0o755)
                    with self.assertRaisesRegex(ValueError, "current identity differs"):
                        checkpoint_history.required_commits(self.root)
                finally:
                    current_path.write_bytes(original_raw)
                    current_path.chmod(0o644)

    def test_unbound_live_origin_cannot_alias_a_named_role_or_active_lean(self):
        self.post_baseline_fixture()
        lean = "lean/P196/Current/PostBaselineFixture.lean"
        raw = b"-- representative current renamed Lean input\n"
        name = "research/current-inputs/source_manifest.json"
        manifest = self.receipt({lean: raw})
        self.put(lean, raw)
        self.put(name, manifest)
        self.document["new_files"].extend([
            {"path": lean, "blob": git_blob(raw), "mode": "100644",
             "reason": "Active current input has no historical exception."},
            {"path": name, "blob": git_blob(manifest), "mode": "100644",
             "reason": "Unbound live-role negative fixture.",
             "reference_policy": "live", "immutable_evidence": False,
             "post_baseline_origin": {
                 "source_commit": "0" * 40, "source_path": "lean/lake-manifest.json",
                 "source_blob": git_blob(manifest), "source_mode": "100644",
                 "reference_policy": "live"}}])
        self.save_migration()
        roles = checkpoint_history.selected_manifests(
            self.document, set(checkpoint_migration._inventory(self.root)))
        self.assertEqual(roles[name], name)
        self.assertNotIn(name, checkpoint_history.post_baseline_origins(
            self.document, frozen_only=True))
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        entry = next(row for row in result["manifests"] if row["path"] == name)
        self.assertEqual(entry["schema"], "relative file hash map")
        self.assertEqual(entry["verification_scope"], "physical-current-tree")
        self.assertNotEqual(entry.get("original_validator_path"), "lean/lake-manifest.json")
        row = next(row for row in result["records"] if row["manifest"] == name)
        self.assertEqual(row["resolved_path"], lean)
        self.assertEqual(row["actual_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(row["verification_scope"], "physical-current-tree")
        self.assertNotIn("snapshot_commit", row)
        self.assertEqual((self.root / lean).read_bytes(), raw)


if __name__ == "__main__":
    unittest.main()
