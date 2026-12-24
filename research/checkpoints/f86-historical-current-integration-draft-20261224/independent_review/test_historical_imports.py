#!/usr/bin/env python3
"""SYNTHETIC filesystem tests; no authentic cache, Lean object, or proof is used.

Only historical_imports.REPORT and INPUTS are replaced with fixture pins.
The dynamic-loader hook applies these same two replacements for end-to-end
tests; it does not change any validation function or source bytes.
"""
import ast
import copy
import hashlib
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SUBJECT = Path(os.environ.get("F86_HISTORICAL_SOURCE_DIR",
    "/tmp/f86_historical_import_integration_0001")).resolve()
HIST = SUBJECT / "runtime/historical_imports.py"
CACHE = SUBJECT / "runtime/cache_import.py"
EXPECTED = {
    "runtime/historical_imports.py": "eb5b6840459922a9190a58aff5815a1888a872f5ee8e0f4a22ffeea4a633ee54",
    "runtime/cache_import.py": "5e33b9df0cf674ce5abcb3d4bca8681256081fc50f2bf243d06250ba103ab1c8",
    "prior/cache_import.ac20.py.txt": "41c0311d498c552d638398791eb6079d6298c6a666b2db1ae2ea8749f66ff7b6",
    "SOURCE_DELTA.json": "e89a2b5f8d4350150071e55f7606bac20245fbcf99cba812c5ad19ca4b3eced7",
}
PARSER_PATH = HERE / "fixtures/lean_source.original.py.txt"
PARSER_SHA = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
TAG = "SYNTHETIC_UNITTEST_ONLY_NOT_REAL_ACCEPTANCE_OR_OBJECT_RECOVERY"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
A = "P196.PaperAffineDynamics.Finite"
B = "P196.PaperInterfaceDictionary.Enumeration"
DEP = "P196.SyntheticDependencyOnly"
CURRENT = "P196.SyntheticSelectedCurrent"
NEW = "P196.SyntheticUpcomingConsumer"
HIST_MODULES = (A, B, DEP)
COLLECTOR = "257ae576dd32d0af18300ca107c5fa92ba327da188c7e1eea34c9ac93e6c0726"
SCOPE_IMPORT = "IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM"
SCOPE_LEDGER = "EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT"
SCOPE_SELECTED = "EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
OLD_SCOPE = "EXACT_ORIGINAL_FULL55_REPORT_AND_UNCHANGED_LEDGER_MATCH"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def dump(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    path.chmod(0o644)

def pin(root, relative):
    p = root / relative
    return {"path": relative, "sha256": sha(p.read_bytes()),
            "bytes": p.stat().st_size, "mode": stat.S_IMODE(p.stat().st_mode)}

def load_module(name, path):
    loader = importlib.machinery.SourceFileLoader(name, str(path))
    spec = importlib.util.spec_from_loader(name, loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module

def snapshot(root):
    return {p.relative_to(root).as_posix(): (sha(p.read_bytes()), stat.S_IMODE(p.stat().st_mode))
            for p in root.rglob("*") if p.is_file() and not p.is_symlink()}

def subject_pins():
    return {relative: sha((SUBJECT / relative).read_bytes()) for relative in EXPECTED}

assert subject_pins() == EXPECTED, "Unreviewed subject bytes"
assert sha(PARSER_PATH.read_bytes()) == PARSER_SHA, "Unreviewed parser fixture"
CI = load_module("synthetic_exact_cache_import_subject", CACHE)
H = load_module("synthetic_exact_historical_imports_subject", HIST)
PARSER = load_module("synthetic_authentic_original_parser", PARSER_PATH)
API = {k: getattr(CI, k) for k in ("need", "member", "checked", "file_sha", "replay_key")}

class SyntheticFixture:
    def __init__(self, scope="import"):
        self.tmp = tempfile.TemporaryDirectory(prefix="p196_SYNTHETIC_history_")
        self.top = Path(self.tmp.name).resolve()
        self.repo, self.export = self.top / "repo", self.top / "current_export"
        self.carrier = self.top / "historical_carrier"
        self.original = self.carrier / "original"
        for p in (self.repo, self.export, self.original):
            p.mkdir(parents=True)
        self.scope = scope
        self.tool_files = {
            "tools/verify.py": b"# SYNTHETIC TEST ONLY; never executed\n",
            "tools/lean_source.py": PARSER_PATH.read_bytes(),
            "lean/lean-toolchain": (TOOLCHAIN + "\n").encode(),
            "lean/lakefile.toml": b'name = "SYNTHETIC_UNITTEST_ONLY"\n',
            "lean/lake-manifest.json": dump({"fixture": TAG, "packages": []}),
        }
        self.sources = {
            A: ("import " + DEP + "\n-- " + TAG + "\n").encode(),
            B: ("import Std\n-- " + TAG + " " + B + "\n").encode(),
            DEP: ("import Std\n-- " + TAG + " " + DEP + "\n").encode(),
            CURRENT: ("import Std\n-- " + TAG + " " + CURRENT + "\n").encode(),
            NEW: ("import " + A + " " + B + "\n-- " + TAG + "\n").encode(),
        }
        for rel, raw in self.tool_files.items():
            write(self.original / rel, raw)
            write(self.repo / rel, raw)
            write(self.export / rel, raw)
        for module, raw in self.sources.items():
            write(self.repo / self.src(module), raw)
        self.old_keys = {}
        self.hist_rows = []
        for m in HIST_MODULES:
            write(self.original / self.src(m), self.sources[m])
            self.object_files(self.original, m)
            self.old_keys[m] = CI.replay_key(self.original, m, TOOLCHAIN)
            self.hist_rows.append(self.row(m, self.original, OLD_SCOPE))
        write(self.original / "lean/.lake/kernel-replay-ok.json", dump(self.old_keys))
        self.registry = {"projects": {}}
        write(self.repo / "lean/registry.json", dump(self.registry))
        registry_sha = sha(json.dumps(self.registry, sort_keys=True).encode())
        verification_sha = sha(self.tool_files["tools/verify.py"])
        parser_sha = sha(self.tool_files["tools/lean_source.py"])
        old_sources = {m: sha(self.sources[m]) for m in HIST_MODULES}
        old_fingerprint = sha(json.dumps(
            {"modules": old_sources, "registry": registry_sha, "toolchain": TOOLCHAIN},
            sort_keys=True).encode())
        self.old_report = {
            "fixture": TAG, "status": "passed", "errors": [], "mode": "full", "base": None,
            "source_commit": H.FULL55, "toolchain": TOOLCHAIN,
            "compiler_version": "SYNTHETIC compiler identity; no compiler ran",
            "source_modules_sha256": old_sources, "registry_sha256": registry_sha,
            "source_tree_sha256": old_fingerprint, "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "verification_script_sha256": verification_sha,
            "verification_support_sha256": {"lean_source.py": parser_sha},
            "phases": {k: {"status": "passed"} for k in ("rules", "build", "kernel_replay", "axioms")},
        }
        self.old_report["phases"]["kernel_replay"].update(
            incomplete_count=0, accepted_module_keys=dict(self.old_keys))
        self.inputs = {
            "fixture": TAG, "checked_out_commit": H.FULL55,
            "source_tree_sha256": old_fingerprint,
            "source_modules_sha256": old_sources,
            "verification_tools_sha256": {"verify.py": verification_sha, "lean_source.py": parser_sha},
            "input_git_blob_sha1": {
                **{self.src(m): blob(self.sources[m]) for m in HIST_MODULES},
                **{rel: blob(raw) for rel, raw in self.tool_files.items() if rel.startswith("lean/")},
            },
        }
        assert not any(p.startswith("tools/") for p in self.inputs["input_git_blob_sha1"])
        write(self.carrier / "evidence/p196-current-full.json", dump(self.old_report))
        write(self.carrier / "evidence/p196-current-full-inputs.json", dump(self.inputs))
        self.report_pin = (sha(dump(self.old_report)), len(dump(self.old_report)))
        self.inputs_pin = (sha(dump(self.inputs)), len(dump(self.inputs)))
        write(self.carrier / "restore_observation/raw_restore.log",
              (TAG + "\nNo cache action ran. Synthetic log bytes only.\n").encode())
        write(self.carrier / "restore_observation/action_step.json",
              dump({"fixture": TAG, "outcome": "success"}))
        self.restore = {
            "fixture": TAG, "schema": "p196-exact-cache-restore-observation-v1",
            "repository": "taco-jpg/p196-algorithm", "action_commit": H.ACTION,
            "path": "lean/.lake", "primary_key": H.MAIN_KEY, "matched_key": H.MAIN_KEY,
            "cache_hit": True, "action_outcome": "success", "restore_keys": [], "lookup_only": False,
            "enable_cross_os_archive": False, "cache_save_performed": False, "ref_recreated": False,
            "actual_run_id": 900000000000001, "actual_job_id": 900000000000002,
            "actual_attempt": 1, "bootstrap_sha": "e" * 40,
            "legitimate_ref": "refs/heads/SYNTHETIC_ONLY_NO_REMOTE_REF",
            "raw_job_log": dict(pin(self.carrier, "restore_observation/raw_restore.log"),
                               path="raw_restore.log"),
            "action_step_record": dict(pin(self.carrier, "restore_observation/action_step.json"),
                                      path="action_step.json"),
        }
        self.inventory = {
            "fixture": TAG, "schema": "p196-original-full55-provenance-carrier-v1",
            "status": "EXACT_ORIGINAL_FULL55_IMPORT_CARRIER_COPIED_NOT_CURRENT_EXPORT",
            "original_source_commit": H.FULL55, "original_full_report_sha256": self.report_pin[0],
            "original_toolchain": TOOLCHAIN, "official_ledger_copied_unchanged": True,
            "original_job_postprocessor_status": "FAILED_PRESERVED_SEPARATELY_FROM_OFFICIAL_PASS",
            "original_source_fingerprint": old_fingerprint,
            "requested_roots": [A, B], "P196_import_closure": self.hist_rows,
        }
        for flag in ("ledger_entries_created_or_modified", "current_source_equivalence_established",
                     "current_incremental_acceptance_established", "merged_export_authorized",
                     "frozen_ac20_compatible_export", "new_build", "new_replay", "new_axiom_audit", "new_native_query"):
            self.inventory[flag] = False
        self.review = {
            "fixture": TAG, "status": "PASS_ACTUAL_ORIGINAL_FULL55_CARRIER_REVIEW",
            "original_report_sha256": self.report_pin[0], "collector_sha256": COLLECTOR,
            "all_original_closure_sources_objects_traces_and_keys_verified": True,
            **{k: self.restore[k] for k in
               ("actual_run_id", "actual_job_id", "actual_attempt", "bootstrap_sha", "legitimate_ref")},
        }
        self.cfg = {
            "fixture": TAG, "ready": True, "schema": "p196-reviewed-full55-current-import-binding-v1",
            "carrier_directory": str(self.carrier), "collector_sha256": COLLECTOR,
        }
        self.make_current_export(registry_sha, verification_sha, parser_sha)
        self.seal_carrier()

    @staticmethod
    def src(m):
        return "lean/" + m.replace(".", "/") + ".lean"

    @staticmethod
    def lib(m):
        return "lean/.lake/build/lib/lean/" + m.replace(".", "/")

    def object_files(self, root, m):
        write(root / (self.lib(m) + ".olean"), (TAG + " FAKE OLEAN " + m).encode())
        write(root / (self.lib(m) + ".trace"), (TAG + " FAKE TRACE " + m).encode())

    def row(self, m, root, scope):
        return {"module": m, "source": self.src(m), "source_sha256": sha(self.sources[m]),
                "imports": PARSER.imports(self.sources[m].decode()),
                "olean": self.lib(m) + ".olean", "trace": self.lib(m) + ".trace",
                "official_replay_key": CI.replay_key(root, m, TOOLCHAIN),
                "replay_scope": scope,
                "associated_files": [self.lib(m) + ".olean", self.lib(m) + ".trace"]}

    def make_current_export(self, registry_sha, verification_sha, parser_sha):
        write(self.export / self.src(CURRENT), self.sources[CURRENT])
        self.object_files(self.export, CURRENT)
        current_key = CI.replay_key(self.export, CURRENT, TOOLCHAIN)
        self.ledger = {CURRENT: current_key}
        accepted = {CURRENT: current_key}
        if self.scope in ("ledger", "selected"):
            self.ledger.update(self.old_keys)
        if self.scope == "selected":
            accepted.update(self.old_keys)
        ledger_raw = (json.dumps(self.ledger, indent=3, sort_keys=True) + "\n\n").encode()
        write(self.export / "lean/.lake/kernel-replay-ok.json", ledger_raw)
        source_map = {m: sha(raw) for m, raw in self.sources.items() if m != NEW}
        fingerprint = sha(json.dumps(
            {"modules": source_map, "registry": registry_sha, "toolchain": TOOLCHAIN},
            sort_keys=True).encode())
        self.report = {
            "fixture": TAG, "status": "passed", "errors": [], "mode": "changed",
            "base": "b" * 40, "source_commit": "c" * 40, "toolchain": TOOLCHAIN,
            "compiler_version": self.old_report["compiler_version"],
            "source_modules_sha256": source_map, "registry_sha256": registry_sha,
            "source_tree_sha256": fingerprint, "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "verification_script_sha256": verification_sha,
            "verification_support_sha256": {"lean_source.py": parser_sha},
            "phases": {k: {"status": "passed"} for k in ("rules", "build", "kernel_replay", "axioms")},
        }
        self.report["phases"]["kernel_replay"].update(
            incomplete_count=0, accepted_module_keys=accepted)
        write(self.export / "receipts/verification.json", dump(self.report))
        report_pin = pin(self.export, "receipts/verification.json")
        acceptance = {
            "fixture": TAG, "status": "ACTUAL_FIXED_SOURCE_CANONICAL_PASS_PUBLICATION_PENDING",
            "commit": "c" * 40, "tree": "d" * 40, "bootstrap": "e" * 40, "base": "b" * 40,
            "verification_report_sha256": report_pin["sha256"],
            "verification_report_bytes": report_pin["bytes"],
            "own_source_modules": {CURRENT: source_map[CURRENT]}, "source_tree_sha256": fingerprint,
        }
        write(self.export / "receipts/acceptance.json", dump(acceptance))
        write(self.export / "receipts/source.json", dump(
            {"fixture": TAG, "commit": "c" * 40, "tree": "d" * 40, "bootstrap": "e" * 40}))
        write(self.export / "receipts/verification_exit.json", dump(
            {"fixture": TAG, "source_commit": "c" * 40, "exit_code": 0,
             "operation": "official_verify", "timed_out": False}))
        self.files = {p.relative_to(self.export).as_posix(): pin(self.export, p.relative_to(self.export).as_posix())
                      for p in self.export.rglob("*") if p.is_file()}
        self.modules = {CURRENT: self.row(CURRENT, self.export, SCOPE_SELECTED)}
        acceptance_pin = pin(self.export, "receipts/acceptance.json")
        manifest = {
            "fixture": TAG, "schema_version": 2, "status": "ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED",
            "official_ledger_copied_unchanged": True, "ledger_entries_created_or_modified": False,
            "new_build": False, "new_kernel_replay": False, "new_axiom_audit": False, "new_native_query": False,
            "helper_sha256": sha(b"SYNTHETIC EXPORTER ID"), "files": list(self.files.values()),
            "file_count": len(self.files), "total_bytes": sum(p["bytes"] for p in self.files.values()),
            "source_commit": "c" * 40, "source_tree": "d" * 40, "bootstrap": "e" * 40, "base": "b" * 40,
            "acceptance_receipt_sha256": acceptance_pin["sha256"],
            "verification_report_sha256": report_pin["sha256"], "receipt_kind": "incremental_official_only",
            "own_modules": [CURRENT], "verification_source_tree_sha256": fingerprint, "toolchain": TOOLCHAIN,
            "P196_import_closure": list(self.modules.values()),
        }
        write(self.export / "FILE_MANIFEST.json", dump(manifest))
        self.profile = {"source_modules": {NEW: sha(self.sources[NEW])}, "registry_paths": []}
        self.policy = {p: {"sha256": sha(raw), "bytes": len(raw)} for p, raw in self.tool_files.items()}
        self.upstream = {
            "ready": True, "manifest": pin(self.export, "FILE_MANIFEST.json"),
            "acceptance": acceptance_pin, "verification": report_pin,
            "source_receipt": pin(self.export, "receipts/source.json"),
            "build_or_verification_exit": pin(self.export, "receipts/verification_exit.json"),
            "source_commit": "c" * 40, "source_tree": "d" * 40, "bootstrap": "e" * 40,
            "export_helper_sha256": manifest["helper_sha256"], "historical_imports": self.cfg,
        }
        self.cfg.update(current_manifest_sha256=self.upstream["manifest"]["sha256"],
                        current_source_commit=self.upstream["source_commit"])

    def seal_review(self):
        write(self.top / "ACTUAL_CARRIER_REVIEW.SYNTHETIC.json", dump(self.review))
        self.cfg["actual_carrier_review"] = pin(self.top, "ACTUAL_CARRIER_REVIEW.SYNTHETIC.json")

    def seal_inventory(self):
        write(self.carrier / "CARRIER_INVENTORY.json", dump(self.inventory))
        self.cfg["inventory"] = pin(self.carrier, "CARRIER_INVENTORY.json")
        self.review["carrier_inventory_sha256"] = self.cfg["inventory"]["sha256"]
        self.seal_review()

    def seal_carrier(self):
        write(self.carrier / "restore_observation/receipt.json", dump(self.restore))
        self.cfg["restore_receipt"] = pin(self.carrier, "restore_observation/receipt.json")
        self.review["restore_receipt_sha256"] = self.cfg["restore_receipt"]["sha256"]
        self.inventory["original_cache_restore"] = copy.deepcopy(self.restore)
        self.inventory["original_ledger_sha256"] = sha(
            (self.original / "lean/.lake/kernel-replay-ok.json").read_bytes())
        rows = [pin(self.carrier, p.relative_to(self.carrier).as_posix())
                for p in sorted(self.carrier.rglob("*"))
                if p.is_file() and p.name != "CARRIER_INVENTORY.json"]
        self.inventory.update(files=rows, file_count=len(rows), total_bytes=sum(p["bytes"] for p in rows))
        self.seal_inventory()

    def augment(self):
        with mock.patch.object(H, "REPORT", self.report_pin), mock.patch.object(H, "INPUTS", self.inputs_pin):
            return H.augment(self.repo, self.export, self.upstream, self.profile,
                             self.report, self.ledger, self.files, self.modules,
                             TOOLCHAIN, PARSER.imports, API)

    def restore_through_unchanged_guards(self):
        real_exec = importlib.machinery.SourceFileLoader.exec_module
        def inject_fixture_authority(loader, module):
            real_exec(loader, module)
            if Path(loader.path).resolve() == HIST:
                module.REPORT, module.INPUTS = self.report_pin, self.inputs_pin
        with mock.patch.object(importlib.machinery.SourceFileLoader, "exec_module", inject_fixture_authority):
            return CI.restore(self.repo, self.export, self.upstream, self.profile,
                              self.policy, PARSER.imports, self.top / "SYNTHETIC_RECEIPTS")

    def close(self):
        self.tmp.cleanup()

class HistoricalImportTests(unittest.TestCase):
    @classmethod
    def tearDownClass(cls):
        if subject_pins() != EXPECTED:
            raise AssertionError("Production source changed during synthetic tests")

    def fixture(self, scope="import"):
        f = SyntheticFixture(scope)
        self.addCleanup(f.close)
        return f

    def assert_augment_immutable(self, f):
        before = snapshot(f.top)
        maps = copy.deepcopy((f.upstream, f.profile, f.report, f.ledger, f.files, f.modules))
        result = f.augment()
        self.assertEqual(snapshot(f.top), before)
        self.assertEqual((f.upstream, f.profile, f.report, f.ledger, f.files, f.modules), maps)
        return result

    def reject(self, mutate, regex=None, scope="import"):
        f = self.fixture(scope)
        mutate(f)
        before = snapshot(f.top)
        maps = copy.deepcopy((f.upstream, f.profile, f.report, f.ledger, f.files, f.modules))
        context = self.assertRaisesRegex(RuntimeError, regex) if regex else self.assertRaises(RuntimeError)
        with context:
            f.augment()
        self.assertEqual(snapshot(f.top), before)
        self.assertEqual((f.upstream, f.profile, f.report, f.ledger, f.files, f.modules), maps)

    def test_three_replay_scopes_keep_current_ledger_origin(self):
        for requested, expected in (("import", SCOPE_IMPORT), ("ledger", SCOPE_LEDGER), ("selected", SCOPE_SELECTED)):
            with self.subTest(scope=requested):
                f = self.fixture(requested)
                files, modules, origins, module_origins, detail = self.assert_augment_immutable(f)
                self.assertEqual(origins["lean/.lake/kernel-replay-ok.json"], f.export)
                self.assertEqual(files["lean/.lake/kernel-replay-ok.json"], f.files["lean/.lake/kernel-replay-ok.json"])
                self.assertEqual({modules[m]["replay_scope"] for m in HIST_MODULES}, {expected})
                self.assertEqual({module_origins[m] for m in HIST_MODULES}, {f.original})
                self.assertFalse(detail["ledger_entries_created_or_modified"])
                self.assertFalse(detail["current_selected_set_changed"])
                self.assertEqual(set(detail["historical_closure_modules"]), set(HIST_MODULES))

    def test_original_metadata_schema_tools_are_not_git_blob_entries(self):
        f = self.fixture()
        self.assertEqual(set(f.inputs["verification_tools_sha256"]), {"verify.py", "lean_source.py"})
        self.assertFalse(any(p.startswith("tools/") for p in f.inputs["input_git_blob_sha1"]))
        self.assert_augment_immutable(f)

    def test_existing_matching_current_module_keeps_export_origin(self):
        f = self.fixture("selected")
        row = copy.deepcopy(f.hist_rows[0])
        row["replay_scope"] = SCOPE_SELECTED
        for rel in [row["source"], *row["associated_files"]]:
            write(f.export / rel, (f.original / rel).read_bytes())
            f.files[rel] = pin(f.export, rel)
        f.modules[A] = row
        _, mods, _, origins, detail = self.assert_augment_immutable(f)
        self.assertEqual(origins[A], f.export)
        self.assertEqual(mods[A], row)
        self.assertNotIn(A, {r["module"] for r in detail["added_imports"]})

    def test_synthetic_copy_and_postcompare_all_three_scopes(self):
        for scope in ("import", "ledger", "selected"):
            with self.subTest(scope=scope):
                f = self.fixture(scope)
                inputs = (snapshot(f.export), snapshot(f.carrier))
                ledger_raw = (f.export / "lean/.lake/kernel-replay-ok.json").read_bytes()
                original_sources = {m: (f.repo / f.src(m)).read_bytes() for m in f.sources}
                state = f.restore_through_unchanged_guards()
                self.assertEqual((f.repo / "lean/.lake/kernel-replay-ok.json").read_bytes(), ledger_raw)
                self.assertEqual((snapshot(f.export), snapshot(f.carrier)), inputs)
                self.assertEqual({m: (f.repo / f.src(m)).read_bytes() for m in f.sources}, original_sources)
                self.assertEqual(set(state["required_modules"]), set(HIST_MODULES))
                self.assertEqual(state["ledger"], f.ledger)
                self.assertEqual(CI.compare_old(f.repo, state, [NEW])["status"],
                                 "OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED")

    def test_exact_five_change_reverse_delta(self):
        delta = json.loads((SUBJECT / "SOURCE_DELTA.json").read_text())
        self.assertEqual(len(delta["reversible_changes"]), 5)
        body = CACHE.read_text()
        for r in reversed(delta["reversible_changes"]):
            self.assertEqual(body.count(r["after"]), 1)
            body = body.replace(r["after"], r["before"])
        self.assertEqual(body, (SUBJECT / "prior/cache_import.ac20.py.txt").read_text())

    def test_activation_and_current_export_binding_rejections(self):
        for field, value, message in (
            ("ready", False, "inactive"),
            ("schema", "wrong", "inactive"),
            ("current_manifest_sha256", "0" * 64, "current export binding"),
            ("current_source_commit", "0" * 40, "current export binding"),
        ):
            with self.subTest(field=field):
                self.reject(lambda f: f.cfg.__setitem__(field, value), message)

    def test_actual_review_is_required_not_source_review(self):
        for field, value in (
            ("status", "PASS_STATIC_SOURCE_REVIEW_INACTIVE_RECOVERY_ONLY"),
            ("collector_sha256", "0" * 64),
            ("all_original_closure_sources_objects_traces_and_keys_verified", False),
            ("carrier_inventory_sha256", "0" * 64),
        ):
            with self.subTest(field=field):
                def change(f):
                    f.review[field] = value
                    f.seal_review()
                self.reject(change, "Missing actual-byte independent review")

    def test_cache_observation_corruptions(self):
        cases = {
            "primary_key": "wrong-key", "matched_key": "wrong-key", "cache_hit": False,
            "action_outcome": "failure", "restore_keys": ["fallback"],
            "lookup_only": True, "enable_cross_os_archive": True,
            "cache_save_performed": True, "ref_recreated": True,
            "repository": "other/repository", "action_commit": "0" * 40, "path": ".lake",
        }
        for field, value in cases.items():
            with self.subTest(field=field):
                def change(f):
                    f.restore[field] = value
                    f.seal_carrier()
                self.reject(change, "Unreviewed actual cache restore")

    def test_actual_restore_identity_corruptions(self):
        for field in ("actual_run_id", "actual_job_id", "legitimate_ref", "bootstrap_sha"):
            with self.subTest(field=field):
                def change(f):
                    f.review[field] = "SYNTHETIC mismatched value"
                    f.seal_review()
                self.reject(change, "restore/review identity differs")
        def attempt(f):
            f.restore["actual_attempt"] = f.review["actual_attempt"] = 2
            f.seal_carrier()
        self.reject(attempt, "Wrong attempt/source")
        def short_source(f):
            f.restore["bootstrap_sha"] = f.review["bootstrap_sha"] = "e" * 39
            f.seal_carrier()
        self.reject(short_source, "Wrong attempt/source")

    def test_raw_restore_log_binding_cannot_be_substituted(self):
        def change(f):
            f.restore["raw_job_log"]["sha256"] = "0" * 64
            f.seal_carrier()
        self.reject(change, "authority file differs")

    def test_ledger_and_scope_relabelling_rejected(self):
        for field in ("ledger_entries_created_or_modified", "current_source_equivalence_established",
                      "current_incremental_acceptance_established", "merged_export_authorized",
                      "frozen_ac20_compatible_export", "new_replay"):
            with self.subTest(field=field):
                def change(f):
                    f.inventory[field] = True
                    f.seal_inventory()
                self.reject(change, "scope was relabelled")
        def old_scope(f):
            f.hist_rows[0]["replay_scope"] = SCOPE_SELECTED
            f.seal_inventory()
        self.reject(old_scope, "path or replay scope differs")

    def test_inventory_shape_and_files_rejections(self):
        def duplicate(f):
            f.inventory["files"].append(copy.deepcopy(f.inventory["files"][0]))
            f.inventory["file_count"] += 1
            f.inventory["total_bytes"] += f.inventory["files"][0]["bytes"]
            f.seal_inventory()
        self.reject(duplicate, "inventory mismatch")
        def total(f):
            f.inventory["total_bytes"] += 1
            f.seal_inventory()
        self.reject(total, "inventory mismatch")
        def unexpected(f):
            write(f.carrier / "unexpected.SYNTHETIC.txt", b"SYNTHETIC EXTRA")
        self.reject(unexpected, "files missing or unexpected")
        def absent(f):
            (f.original / (f.lib(A) + ".trace")).unlink()
        self.reject(absent, "files missing or unexpected")
        def mode(f):
            (f.original / (f.lib(A) + ".olean")).chmod(0o600)
        self.reject(mode, "mode differs")
        def symlink(f):
            (f.carrier / "unexpected_link").symlink_to(f.original / f.src(A))
        self.reject(symlink, "contains a symlink")

    def test_source_import_and_tool_equivalence_rejections(self):
        def current_source(f):
            write(f.repo / f.src(A), f.sources[A] + b"-- changed synthetic source\n")
        self.reject(current_source, "not exactly current-source-equivalent")
        def old_source(f):
            write(f.original / f.src(A), f.sources[A] + b"-- changed synthetic source\n")
            f.seal_carrier()
        self.reject(old_source, "not exactly current-source-equivalent")
        def imports(f):
            f.hist_rows[0]["imports"] = ["P196.UnrelatedSyntheticModule"]
            f.seal_inventory()
        self.reject(imports, "not exactly current-source-equivalent")
        def current_tool(f):
            write(f.repo / "tools/verify.py", b"# SYNTHETIC changed tool\n")
        self.reject(current_tool, "tool or parser input differs")
        def old_tool_and_current(f):
            raw = b"# SYNTHETIC same-but-unauthenticated tool\n"
            write(f.repo / "tools/verify.py", raw)
            write(f.original / "tools/verify.py", raw)
            f.seal_carrier()
        self.reject(old_tool_and_current, "SHA256 binding differs")
        def lake(f):
            raw = b'name = "SYNTHETIC changed configuration"\n'
            write(f.repo / "lean/lakefile.toml", raw)
            write(f.original / "lean/lakefile.toml", raw)
            f.seal_carrier()
        self.reject(lake, "Lake input Git binding differs")

    def test_trace_object_and_accepted_key_corruptions(self):
        for suffix in (".olean", ".trace"):
            with self.subTest(suffix=suffix):
                def change(f):
                    write(f.original / (f.lib(A) + suffix), b"SYNTHETIC altered bytes")
                    f.seal_carrier()
                self.reject(change, "object/trace/accepted key differs")
        def key(f):
            f.hist_rows[0]["official_replay_key"] = "0" * 64
            f.seal_inventory()
        self.reject(key, "object/trace/accepted key differs")
        def ledger(f):
            value = dict(f.old_keys)
            value[A] = "0" * 64
            write(f.original / "lean/.lake/kernel-replay-ok.json", dump(value))
            f.seal_carrier()
        self.reject(ledger, "object/trace/accepted key differs")
        def selected(f):
            f.report["phases"]["kernel_replay"]["accepted_module_keys"][A] = "0" * 64
            f.ledger[A] = "0" * 64
        self.reject(selected, "Current selected acceptance conflicts")

    def test_closure_and_associated_file_scope_rejections(self):
        def omitted(f):
            f.hist_rows[:] = [r for r in f.hist_rows if r["module"] != DEP]
            f.seal_inventory()
        self.reject(omitted, "closure incomplete")
        def extra(f):
            row = copy.deepcopy(f.hist_rows[-1])
            row["module"] = "P196.UnrelatedSyntheticModule"
            f.hist_rows.append(row)
            f.seal_inventory()
        self.reject(extra, "unrelated modules")
        def overlap_new(f):
            f.profile["source_modules"][A] = sha(f.sources[A])
        self.reject(overlap_new, "module scope differs")
        def unsafe_associated(f):
            f.hist_rows[0]["associated_files"].append("lean/.lake/credentials")
            f.seal_inventory()
        self.reject(unsafe_associated, "object scope differs")
        def trace_path(f):
            f.hist_rows[0]["trace"] = "../outside"
            f.seal_inventory()
        self.reject(trace_path, "path or replay scope differs")

    def test_current_overlap_must_match(self):
        def overlap(f):
            f.modules[A] = dict(f.hist_rows[0], official_replay_key="0" * 64)
        self.reject(overlap, "Current/historical object overlap differs")
        def file_overlap(f):
            rel = f.src(A)
            f.files[rel] = dict(pin(f.original, rel), sha256="0" * 64)
        self.reject(file_overlap, "file overlap differs")

    def test_historical_authority_bytes_cannot_be_changed(self):
        def report(f):
            write(f.carrier / "evidence/p196-current-full.json", dump(
                dict(f.old_report, status="failed")))
            f.seal_carrier()
        self.reject(report, "authority file differs")
        def inputs(f):
            changed = copy.deepcopy(f.inputs)
            changed["verification_tools_sha256"]["verify.py"] = "0" * 64
            write(f.carrier / "evidence/p196-current-full-inputs.json", dump(changed))
            f.seal_carrier()
        self.reject(inputs, "authority file differs")

if __name__ == "__main__":
    print(TAG, flush=True)
    unittest.main(verbosity=2)
