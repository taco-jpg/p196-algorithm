"""Synthetic byte-integrity tests only. No Lean, network, real object execution, or ledger inference."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import stat
import tempfile
import unittest
import warnings
import zipfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("recovery_export", HERE / "export_accepted171.py")
E = importlib.util.module_from_spec(spec)
spec.loader.exec_module(E)

def encoded(value):
    return E.canonical(value)

def pin(data):
    return {"sha256": E.hashlib.sha256(data).hexdigest(), "bytes": len(data)}

def make_zip(path, members):
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, data in members.items():
            archive.writestr(name, data)
    return E.file_pin(path)

class Fixture:
    def __init__(self, root):
        self.root = root
        self.cache, self.intake, self.out = root / "cache", root / "intake", root / "export"
        self.cache.mkdir()
        self.intake.mkdir()
        self.policy = json.loads((HERE / "export_policy.json").read_text())
        self.policy["destination_prefix"] = "synthetic-test-only"
        self.old_modules = ["P196.Synthetic.Module" + str(i) for i in range(305)]
        self.modules = self.old_modules + self.policy["new_modules"]
        self.rows, self.members, self.old_files = [], {}, []
        for module in self.modules:
            prefix = "lean/" + module.replace(".", "/")
            entries = []
            for ext in (".lean", ".olean", ".trace"):
                data = ("SYNTHETIC_NONPROOF_FIXTURE " + module + ext + "\n").encode()
                name = prefix + ext
                self.members[name] = data
                entries.append({"path": name, **pin(data)})
                if module in self.old_modules:
                    self.old_files.append({"path": name, **pin(data), "archive": "base", "member": name})
            self.rows.append({"module": module, "files": entries, "imports": [],
                              "source_sha256": entries[0]["sha256"], "olean_sha256": entries[1]["sha256"]})
        self.prior = {
            "status": self.policy["previous"]["status"],
            "original_source_commit": self.policy["previous"]["source_commit"],
            "original_run_id": self.policy["previous"]["run_id"],
            "closure_modules": 305, "closure_files": 915,
            "archives": {"base": {"sha256": "0" * 64, "bytes": 0,
                                   "commit": "0" * 40, "path": "synthetic-test-only.zip"}},
            "files": self.old_files, "missing_components": [], "proof_processes_started": 0,
            "active_lean_objects_restored": False, "native_ledger_entries_created_or_modified": False
        }
        self.prior_path = root / "prior.json"
        self.write_prior()
        self.guarded_path = root / "guarded.zip"
        self.guarded_members = {name: self.members[name] for name in self.members
                               if any(name == "lean/" + m.replace(".", "/") + ".olean"
                                      for m in self.policy["new_modules"])}
        self.guarded_members["manifest.json"] = b'{"scope":"synthetic test only"}\n'
        self.policy["guarded_archive"].update(make_zip(self.guarded_path, self.guarded_members))
        expected = self.policy["accepted"]
        self.report = {"status": "passed", "source_commit": expected["source_commit"],
                       "toolchain": self.policy["toolchain"],
                       "phases": {p: {"status": "passed"} for p in ("rules", "build", "kernel_replay", "axioms")},
                       "source_modules_sha256": {row["module"]: row["source_sha256"] for row in self.rows}}
        report_bytes = encoded(self.report)
        ledger_bytes = b'{"synthetic_test_only":true}\n'
        self.registry = {"X07AdaptiveZeros": {"modules": self.old_modules[:169] + self.policy["new_modules"]}}
        registry_bytes = encoded(self.registry)
        toolchain_bytes = (self.policy["toolchain"] + "\n").encode()
        self.binding = {
            "status": "EXACT_OFFICIAL_LEDGER_COPY", "source_commit": expected["source_commit"],
            "run_id": str(expected["run_id"]), "accepted_selected_modules": 171,
            "entries_created_or_modified": False, "ledger_sha256": pin(ledger_bytes)["sha256"],
            "report_sha256": pin(report_bytes)["sha256"]}
        self.manifest = {
            "source_commit": expected["source_commit"], "github_sha": expected["source_commit"],
            "run_id": str(expected["run_id"]), "run_attempt": str(expected["run_attempt"]),
            "gate_status": "passed", "report_matches_checkout": True, "report_matches_toolchain": True,
            "source_closure_complete": True, "object_closure_complete": True,
            "missing_sources": [], "missing_objects": [], "toolchain": self.policy["toolchain"],
            "report_sha256": pin(report_bytes)["sha256"], "module_count": 307, "modules": self.rows,
            "registry_file_sha256": pin(registry_bytes)["sha256"],
            "toolchain_file_sha256": pin(toolchain_bytes)["sha256"]}
        self.members.update({
            "manifest.json": encoded(self.manifest), "verification.json": report_bytes,
            "kernel-replay-ok.json": ledger_bytes, "native_replay_ledger_binding.json": encoded(self.binding),
            "project.registry.json": registry_bytes, "lean/lean-toolchain": toolchain_bytes})
        self.policy["accepted"]["original_sha256"] = {
            name: pin(self.members[name])["sha256"] for name in self.policy["accepted"]["original_sha256"]}
        self.policy["original_artifacts"]["dependencies"].update(
            make_zip(self.cache / "dependencies.zip", self.members))
        self.ver_members = {"x07.json": report_bytes, "x07.log": b"synthetic fixture; no Lean was run\n"}
        self.policy["original_artifacts"]["verification"].update(
            make_zip(self.cache / "verification.zip", self.ver_members))
        self.dep_inventory = {name: pin(data) for name, data in self.members.items()}
        self.ver_inventory = {name: pin(data) for name, data in self.ver_members.items()}
        self.policy["intake_input_pins"]["report_sha256"] = pin(report_bytes)["sha256"]
        for kind, row in self.policy["original_artifacts"].items():
            self.policy["intake_input_pins"]["artifacts"][kind]["zip_sha256"] = row["sha256"]
        pins = {
            "source_commit": expected["source_commit"], "run_id": str(expected["run_id"]),
            "run_attempt": str(expected["run_attempt"]), "selected_modules_from_original_binding": 171,
            "closure_modules": 307, "manifest_files_checked": 921, "toolchain": self.policy["toolchain"],
            "manifest_sha256": self.dep_inventory["manifest.json"]["sha256"],
            "report_sha256": self.dep_inventory["verification.json"]["sha256"],
            "native_ledger_sha256": self.dep_inventory["kernel-replay-ok.json"]["sha256"],
            "native_binding_sha256": self.dep_inventory["native_replay_ledger_binding.json"]["sha256"],
            "registry_sha256": self.dep_inventory["project.registry.json"]["sha256"]}
        receipt = {"status": "passed", "lean_invocations": 0, "new_ledger_entries": 0,
                   "reader_sha256": self.policy["intake_reader_sha256"],
                   "native_ledger_parsed_or_modified": False, "original_pins": pins}
        intake_data = {
            "receipt.json": receipt, "original_pins.json": pins,
            "original_input_pins.json": self.policy["intake_input_pins"],
            "run_metadata.json": {"id": expected["run_id"], "head_sha": expected["source_commit"],
                                  "run_attempt": 1, "status": "completed", "conclusion": "success"},
            "artifact_metadata.json": {kind: {"id": p["artifact_id"], "size_in_bytes": p["bytes"],
                "workflow_run": {"id": expected["run_id"], "head_sha": expected["source_commit"]}}
                for kind, p in self.policy["original_artifacts"].items()},
            "manifest_file_checks.json": [{"module": row["module"], "source_sha256": row["source_sha256"],
                "olean_sha256": row["olean_sha256"], "files_checked": 3} for row in self.rows],
            "all_original_archive_members.json": {"dependencies": self.dep_inventory,
                                                 "verification": self.ver_inventory}}
        for name, value in intake_data.items():
            (self.intake / name).write_bytes(encoded(value))
        for name in E.ORIGINAL_NAMES:
            destination = self.intake / "original" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(self.members[name])
        for name, data in self.ver_members.items():
            destination = self.intake / "original-verification" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
        self.policy_path = root / "policy.json"
        self.write_policy()

    def write_prior(self):
        self.prior_path.write_bytes(encoded(self.prior))
        self.policy["previous"]["map_sha256"] = E.file_pin(self.prior_path)["sha256"]

    def write_policy(self):
        self.policy_path.write_bytes(encoded(self.policy))

    def run(self):
        self.write_policy()
        return E.export(self.policy, self.policy_path, self.prior_path, self.guarded_path,
                        self.intake, self.cache, self.out)

class RecoveryIntegrityTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def fixture(self):
        return Fixture(self.root)

    def test_complete_minimal_export_preserves_original_ledger(self):
        f = self.fixture()
        before = f.members["kernel-replay-ok.json"]
        receipt, _ = f.run()
        self.assertEqual(receipt["old_files_unchanged"], 915)
        self.assertEqual(receipt["matching_guarded_objects_reused"], 2)
        self.assertEqual(receipt["new_object_bytes_duplicated"], 0)
        with zipfile.ZipFile(f.out / "accepted171_delta.zip") as archive:
            self.assertEqual(len(archive.namelist()), 4)
            self.assertFalse(any(n.endswith(".olean") for n in archive.namelist()))
        with zipfile.ZipFile(f.out / "accepted171_evidence.zip") as archive:
            self.assertEqual(archive.read("original/kernel-replay-ok.json"), before)
        self.assertEqual((f.intake / "original/kernel-replay-ok.json").read_bytes(), before)

    def test_repeated_export_is_identical(self):
        f = self.fixture()
        _, first = f.run()
        _, second = f.run()
        self.assertEqual(first, second)

    def test_prior_map_hash_change_rejected(self):
        f = self.fixture()
        f.prior_path.write_bytes(f.prior_path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "map SHA256"):
            f.run()

    def test_inherited_old_file_change_rejected_even_with_new_map_pin(self):
        f = self.fixture()
        f.prior["files"][0]["sha256"] = "1" * 64
        f.write_prior()
        with self.assertRaisesRegex(ValueError, "Old accepted file changed"):
            f.run()

    def test_missing_old_locator_rejected(self):
        f = self.fixture()
        f.prior["files"].pop()
        f.write_prior()
        with self.assertRaisesRegex(ValueError, "Prior map file count"):
            f.run()

    def test_new_object_mismatch_rejected_even_with_matching_zip_pin(self):
        f = self.fixture()
        name = next(n for n in f.guarded_members if n.endswith(".olean"))
        f.guarded_members[name] += b"changed"
        f.policy["guarded_archive"].update(make_zip(f.guarded_path, f.guarded_members))
        with self.assertRaisesRegex(ValueError, "Guarded object does not match"):
            f.run()

    def test_missing_new_object_rejected(self):
        f = self.fixture()
        del f.guarded_members[next(n for n in f.guarded_members if n.endswith(".olean"))]
        f.policy["guarded_archive"].update(make_zip(f.guarded_path, f.guarded_members))
        with self.assertRaisesRegex(ValueError, "Guarded archive inventory"):
            f.run()

    def test_failed_intake_rejected(self):
        f = self.fixture()
        path = f.intake / "receipt.json"
        value = json.loads(path.read_text())
        value["status"] = "failed"
        path.write_bytes(encoded(value))
        with self.assertRaisesRegex(ValueError, "intake did not pass"):
            f.run()

    def test_unpinned_reader_rejected(self):
        f = self.fixture()
        path = f.intake / "receipt.json"
        value = json.loads(path.read_text())
        value["reader_sha256"] = "2" * 64
        path.write_bytes(encoded(value))
        with self.assertRaisesRegex(ValueError, "intake did not pass"):
            f.run()

    def test_modified_native_binding_rejected(self):
        f = self.fixture()
        altered = copy.deepcopy(f.binding)
        altered["entries_created_or_modified"] = True
        with self.assertRaisesRegex(ValueError, "ledger binding"):
            E.validate_origin(f.policy, f.manifest, f.report, altered, f.registry, f.dep_inventory)

    def test_failed_original_phase_rejected(self):
        f = self.fixture()
        altered = copy.deepcopy(f.report)
        altered["phases"]["kernel_replay"]["status"] = "failed"
        with self.assertRaisesRegex(ValueError, "Incomplete original phase"):
            E.validate_origin(f.policy, f.manifest, altered, f.binding, f.registry, f.dep_inventory)

    def test_unexpected_new_module_rejected(self):
        f = self.fixture()
        current, _ = E.file_table(f.manifest)
        current["lean/P196/Unexpected.lean"] = pin(b"unexpected")
        with self.assertRaisesRegex(ValueError, "exactly the old closure"):
            E.relation_plan(f.prior, current, {n: pin(b) for n, b in f.guarded_members.items()}, f.policy)

    def test_manifest_missing_trace_rejected(self):
        f = self.fixture()
        altered = copy.deepcopy(f.manifest)
        altered["modules"][0]["files"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete source/object/trace"):
            E.file_table(altered)

    def test_duplicate_zip_member_rejected(self):
        path = self.root / "duplicate.zip"
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            with zipfile.ZipFile(path, "w") as archive:
                archive.writestr("x", b"one")
                archive.writestr("x", b"two")
        with self.assertRaisesRegex(ValueError, "Duplicate ZIP member"):
            E.archive_inventory(path, E.file_pin(path))

    def test_traversal_zip_member_rejected(self):
        path = self.root / "traversal.zip"
        make_zip(path, {"../outside": b"bad"})
        with self.assertRaisesRegex(ValueError, "Unsafe archive member"):
            E.archive_inventory(path, E.file_pin(path))

    def test_symlink_zip_member_rejected(self):
        path = self.root / "symlink.zip"
        with zipfile.ZipFile(path, "w") as archive:
            info = zipfile.ZipInfo("link")
            info.external_attr = (stat.S_IFLNK | 0o777) << 16
            archive.writestr(info, "elsewhere")
        with self.assertRaisesRegex(ValueError, "ZIP symlink"):
            E.archive_inventory(path, E.file_pin(path))

    def test_evidence_changed_after_validation_rejected(self):
        source = self.root / "evidence.txt"
        source.write_bytes(b"original")
        expected = E.file_pin(source)
        source.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed while packaging"):
            E.write_zip(self.root / "evidence.zip", [("evidence.txt", source, expected)])

    def test_existing_unowned_output_directory_rejected(self):
        f = self.fixture()
        f.out.mkdir()
        (f.out / "unrelated.txt").write_text("do not modify")
        with self.assertRaisesRegex(ValueError, "Nonempty unowned"):
            f.run()
        self.assertEqual((f.out / "unrelated.txt").read_text(), "do not modify")

if __name__ == "__main__":
    unittest.main()
