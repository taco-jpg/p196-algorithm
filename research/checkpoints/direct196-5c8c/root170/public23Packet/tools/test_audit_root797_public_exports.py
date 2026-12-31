"""Narrow synthetic fixtures for the pinned PUBLIC_EXPORT inspector.

All generated receipt/object data below is synthetic and carries no native
acceptance. The command-line entry also requires actual repository custody tests
for all 23 production bindings; missing actual data is a failure, not a skip.
"""
import argparse
import base64
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_root797_public_exports as inspector


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


class Fixture:
    """An isolated synthetic transport, using the production validation engine."""
    def __init__(self, kind="admitted"):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name).resolve()
        self.prefix = "research/checkpoints/synthetic-public-export/"
        self.name = self.prefix + "PUBLIC_EXPORT_MANIFEST.json"
        self.module = "SyntheticModule"
        self.kind = kind
        self.object = b"synthetic object; not Lean\n" * 8000 + b"\x00\xff"
        self.parts = []
        self.logs = {}
        self.raw_records = {}
        self.make()

    def close(self):
        self.temp.cleanup()

    def write(self, relative, raw):
        path = self.root / (self.prefix + relative)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        path.chmod(0o644)
        return inspector.digest(raw)

    def file_row(self, path, raw, role, index, module):
        return {**inspector.digest(raw), "permissions": 0o644, "path": path,
                "role": role, "file_index": index, "module": module,
                "chunk_count": max(1, (len(raw) + 32767) // 32768)}

    def make(self):
        admitted = self.kind == "admitted"
        count = 2
        stage_logs = []
        for suffix, content in (
                ("compile", b"synthetic compile output\n"),
                ("default_same_object_replay", b""),
                ("full_literal_audit", b"synthetic full audit output\n")):
            path = "logs/01_" + self.module + "_" + suffix + ".log"
            self.logs[path] = content
            self.write(path, content)
            stage_logs.append({"path": path, "bytes": len(content),
                               "sha256": inspector.digest(content)["sha256"],
                               "permissions": 0o644})
        module_status = ("PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT" if admitted
                         else "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED" if self.kind == "failed"
                         else "DIAGNOSTIC_COMPILE_FAILED_ZERO_ADMITTED")
        receipt_status = ("SYNTHETIC_ADMITTED_TRANSPORT_FIXTURE" if admitted
                          else "FAILED_PARTIAL_0_ADMITTED" if self.kind == "failed"
                          else "DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED")
        item = {"module": self.module, "accepted": admitted, "status": module_status,
                "stage_offset": 2, "source_query_count": count,
                "full_audit_query_count": count, "full_literal_declarations": 1}
        if admitted:
            item.update({"source_query_outputs": count, "audit_query_outputs": count,
                         "compiled_object": {key: inspector.digest(self.object)[key]
                                             for key in ("bytes", "sha256")}})
            item["compiled_object"]["permissions"] = 0o644
        elif self.kind == "diagnostic":
            item.update({"marked_object_reuse_allowed": False,
                         "default_replay_status": "UNRUN_BY_DIAGNOSTIC_POLICY",
                         "full_literal_audit_status": "UNRUN_BY_DIAGNOSTIC_POLICY"})
        leaf = [{"kind": kind, "returncode": 0, "protected_unchanged": True,
                 "stage_elapsed_seconds": "1.000000000", "log": log}
                for kind, log in zip(inspector.LEAF_KINDS, stage_logs)]
        if not admitted:
            leaf = [copy.deepcopy(leaf[0])]
            leaf[0]["returncode"] = 1 if self.kind == "failed" else -15
            if self.kind == "diagnostic":
                leaf[0]["log"]["bytes"] = 0
                leaf[0]["log"]["sha256"] = inspector.digest(b"")["sha256"]
        self.receipt = {
            "schema": "synthetic-original-result-v1", "status": receipt_status,
            "target_order": [self.module],
            "accepted_modules": [self.module] if admitted else [], "modules": [item],
            "github": {"GITHUB_REPOSITORY": "taco-jpg/p196-algorithm",
                       "GITHUB_REF_NAME": "main", "GITHUB_RUN_ID": "123",
                       "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "1" * 40},
            "accepted_source_recompilations_started": 0,
            "accepted_provider_replays_started": 0,
            "accepted_provider_stage_reruns_started": 0,
            "provider_reconstruction_attempts": 0,
            "provider_verification_is_repeated": False,
            "runtime_inputs_unchanged": True, "final_input_integrity_errors": [],
            "restored_accepted_objects": [],
            "stages": [{"kind": "unpack"}, {"kind": "build_checker"}] + leaf}
        receipt_raw = json_bytes(self.receipt)
        receipt_pin = self.write("LEAN_VERIFICATION.redacted.json", receipt_raw)
        files = [self.file_row("public/LEAN_VERIFICATION.redacted.json", receipt_raw,
                               "complete_public_receipt", 0, None)]
        if admitted:
            for index, (path, raw) in enumerate(self.logs.items(), 1):
                files.append(self.file_row(path, raw, inspector.ADMITTED_ROLES[index],
                                           index, self.module))
            files.append(self.file_row("objects/" + self.module + ".olean", self.object,
                                       "admitted_leaf_object", 4, self.module))
        self.manifest = {
            "schema": inspector.SCHEMA, "target_order": [self.module],
            "admitted_modules": [self.module] if admitted else [],
            "provider_file_exports": 0, "raw_chunk_bytes": 32768,
            "maximum_record_bytes": 600000,
            "maximum_wire_bundle_bytes": inspector.MAX_EXPORT_BYTES,
            "files": files, "file_count": len(files),
            "total_raw_bytes": sum(f["bytes"] for f in files),
            "total_chunks": sum(f["chunk_count"] for f in files),
            "public_receipt": {**receipt_pin, "permissions": 0o644},
            "original_receipt": {**inspector.digest(b"synthetic original receipt"),
                                 "permissions": 0o644},
            "receipt_redactions": [], "charge_scope": "Synthetic transport fixture only"}
        records = {}
        auxiliary = {}
        if admitted:
            encoded = base64.b64encode(self.object)
            for offset in range(0, len(encoded), inspector.MAX_PART_BYTES):
                index = len(self.parts) + 1
                relative = "objects/" + self.module + "/part-%04d.b64.txt" % index
                pin = self.write(relative, encoded[offset:offset + inspector.MAX_PART_BYTES])
                self.parts.append({**pin, "order": index, "mode": "100644",
                                   "path": self.prefix + relative})
            obj = {**inspector.digest(self.object), "permissions": 0o644,
                   "encoding": "base64", "parts": self.parts}
            seconds = [{"kind": kind, "seconds": "1.000000000"}
                       for kind in inspector.LEAF_KINDS]
            counts = {"checks": 1, "failed": 0, "source_queries": count,
                      "audit_queries": count, "leaf_stages": 3, "accepted_providers": 0}
            self.admission = {
                "schema": "p196-root797-actual-native-component-admission-v1",
                "status": inspector.ADMISSION_STATUS, "module": self.module,
                "public_receipt": self.manifest["public_receipt"],
                "original_receipt": self.manifest["original_receipt"],
                "public_export_manifest_sha256": inspector.wire_identity(self.manifest),
                "native": {"run_id": 123, "head": "1" * 40, "run_attempt": 1,
                           "three_stages": seconds}, "object": obj,
                "current_root_intake": {"checks": 1, "failed": 0, "source_queries": count,
                                       "audit_queries": count, "literals": 1},
                "accepted_providers": {"count": 0, "compile": 0, "replay": 0},
                "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "runtime_integrity": "1476_INPUTS_UNCHANGED", "conjecture_status": "UNRESOLVED"}
            self.intake = {
                "schema": "p196-root797-current-native-intake-v1",
                "status": inspector.INTAKE_STATUS, "stage_seconds": seconds,
                "object": files[4], "counts": counts, "checks": [{"pass": True}],
                "queries": [{"kind": kind, "events": [{}, {}],
                             "whole_log": inspector.pin_fields(files[index])}
                            for kind, index in (("source", 1), ("audit", 3))],
                "full_conjecture": "UNRESOLVED"}
            records = {"ROOT_COMPONENT_ADMISSION.json": self.admission,
                       "ROOT_INTAKE_CHECKS.json": self.intake}
        elif self.kind == "failed":
            failed_log = next(iter(self.logs.values()))
            aux_pin = self.write("SOURCE_FAILURE.log", failed_log)
            auxiliary = {"SOURCE_FAILURE.log": aux_pin}
            records = {"ROOT_ACTUAL_FAILURE.json": {
                "schema": "p196-root797-actual-native-failure-v1",
                "status": "REJECTED_NO_ADMISSION", "run": 123, "head": "1" * 40,
                "conjecture_status": "UNRESOLVED", "checks": [{"pass": True}],
                "receipt": receipt_pin, "failed_source_log": aux_pin}}
        else:
            last = {"sequence": 0, "phase": "BEFORE_DECLARATION", "declaration": "synthetic"}
            marker = json_bytes(last).replace(b"\n", b"") + b"\n"
            aux_pin = self.write("DECLARATION_PROGRESS.jsonl", marker)
            auxiliary = {"DECLARATION_PROGRESS.jsonl": aux_pin}
            records = {"ROOT_DIAGNOSTIC_INTAKE.json": {
                "schema": "p196-root797-diagnostic-actual-intake-v1",
                "status": "EXACT_DIAGNOSTIC_PROGRESS_LOCALIZED_ZERO_ADMISSION",
                "checks": 1, "rows": [{"pass": True}], "conjecture": "UNRESOLVED",
                "marker": aux_pin, "last_record": last}}
        self.records = records
        custody = {name: self.write(name, json_bytes(record))
                   for name, record in records.items()}
        manifest_pin = self.write("PUBLIC_EXPORT_MANIFEST.json", json_bytes(self.manifest))
        self.binding = {
            "kind": self.kind, "module": self.module, "manifest": manifest_pin,
            "receipt": receipt_pin, "canonical_wire_sha256": inspector.wire_identity(self.manifest),
            "receipt_schema": self.receipt["schema"], "receipt_status": self.receipt["status"],
            "item_status": item["status"], "original_run_id": 123, "original_head": "1" * 40,
            "source_queries": count, "audit_queries": count, "literal_declarations": 1,
            "accepted_provider_count": 0, "custody": custody, "auxiliary": auxiliary}

    def repin_manifest(self):
        self.binding["manifest"] = self.write("PUBLIC_EXPORT_MANIFEST.json",
                                               json_bytes(self.manifest))
        self.binding["canonical_wire_sha256"] = inspector.wire_identity(self.manifest)

    def repin_record(self, name):
        self.binding["custody"][name] = self.write(name, json_bytes(self.records[name]))

    def repin_receipt(self):
        raw = json_bytes(self.receipt)
        self.binding["receipt"] = self.write("LEAN_VERIFICATION.redacted.json", raw)
        self.manifest["files"][0] = self.file_row(
            "public/LEAN_VERIFICATION.redacted.json", raw, "complete_public_receipt", 0, None)
        self.manifest["public_receipt"] = {**self.binding["receipt"], "permissions": 0o644}
        self.manifest["total_raw_bytes"] = sum(f["bytes"] for f in self.manifest["files"])
        self.manifest["total_chunks"] = sum(f["chunk_count"] for f in self.manifest["files"])
        self.repin_manifest()

    def verify(self):
        return inspector._verify(self.root, self.name, self.manifest, self.binding)


class SyntheticCustodyTests(unittest.TestCase):
    def make(self, kind="admitted"):
        fixture = Fixture(kind)
        self.addCleanup(fixture.close)
        return fixture

    def rejected(self, fixture):
        with self.assertRaises((ValueError, KeyError, TypeError, OSError)):
            fixture.verify()

    def test_admitted_complete_transport(self):
        f = self.make()
        result = f.verify()
        self.assertEqual(result["decoded_object_bytes"], len(f.object))
        self.assertEqual(result["decoded_objects"], 1)
        self.assertEqual(result["exact_object_parts"], 2)
        self.assertFalse(result["compiler_acceptance_claimed"])
        self.assertFalse(result["proofs_rerun_by_this_inspector"])

    def test_failed_transport_retains_rejection(self):
        result = self.make("failed").verify()
        self.assertEqual(result["recorded_original_disposition"], "REJECTED_NO_ADMISSION")
        self.assertEqual(result["admitted_modules"], [])
        self.assertEqual(result["decoded_objects"], 0)

    def test_diagnostic_transport_retains_rejection(self):
        result = self.make("diagnostic").verify()
        self.assertEqual(result["recorded_original_disposition"],
                         "REJECTED_DIAGNOSTIC_ZERO_ADMISSION")
        self.assertEqual(result["admitted_modules"], [])
        self.assertEqual(result["decoded_objects"], 0)

    def test_wire_identity_is_not_pretty_file_identity(self):
        f = self.make()
        self.assertNotEqual(f.binding["canonical_wire_sha256"], f.binding["manifest"]["sha256"])
        f.verify()
        f.binding["canonical_wire_sha256"] = f.binding["manifest"]["sha256"]
        self.rejected(f)

    def test_missing_flat_receipt_is_not_satisfied_by_virtual_path(self):
        f = self.make()
        flat = f.root / (f.prefix + "LEAN_VERIFICATION.redacted.json")
        virtual = f.root / (f.prefix + "public/LEAN_VERIFICATION.redacted.json")
        virtual.parent.mkdir()
        flat.rename(virtual)
        self.rejected(f)

    def test_missing_log(self):
        f = self.make()
        (f.root / (f.prefix + next(iter(f.logs)))).unlink()
        self.rejected(f)

    def test_changed_log(self):
        f = self.make()
        path = f.root / (f.prefix + next(iter(f.logs)))
        raw = path.read_bytes()
        path.write_bytes(b"X" + raw[1:])
        self.rejected(f)

    def test_missing_part(self):
        f = self.make()
        (f.root / f.parts[-1]["path"]).unlink()
        self.rejected(f)

    def test_reordered_parts(self):
        f = self.make()
        f.admission["object"]["parts"].reverse()
        f.repin_record("ROOT_COMPONENT_ADMISSION.json")
        self.rejected(f)

    def test_duplicated_part(self):
        f = self.make()
        f.admission["object"]["parts"][1] = copy.deepcopy(f.parts[0])
        f.repin_record("ROOT_COMPONENT_ADMISSION.json")
        self.rejected(f)

    def test_decoded_object_hash_is_checked_after_part_hashes(self):
        f = self.make()
        part = f.parts[0]
        path = f.root / part["path"]
        raw = path.read_bytes()
        changed = (b"A" if raw[:1] != b"A" else b"B") + raw[1:]
        path.write_bytes(changed)
        part.update(inspector.digest(changed))
        f.repin_record("ROOT_COMPONENT_ADMISSION.json")
        self.rejected(f)

    def test_noncanonical_base64_is_rejected(self):
        f = self.make()
        part = f.parts[0]
        path = f.root / part["path"]
        raw = b"!" + path.read_bytes()[1:]
        path.write_bytes(raw)
        part.update(inspector.digest(raw))
        f.repin_record("ROOT_COMPONENT_ADMISSION.json")
        self.rejected(f)

    def test_newline_part_framing_is_rejected(self):
        f = self.make()
        part = f.parts[-1]
        path = f.root / part["path"]
        raw = path.read_bytes() + b"\n"
        path.write_bytes(raw)
        part.update(inspector.digest(raw))
        f.repin_record("ROOT_COMPONENT_ADMISSION.json")
        self.rejected(f)

    def test_wrong_part_path_is_rejected(self):
        f = self.make()
        f.parts[0]["path"] = "research/checkpoints/elsewhere/part-0001.b64.txt"
        f.repin_record("ROOT_COMPONENT_ADMISSION.json")
        self.rejected(f)

    def test_unknown_role_is_rejected_after_repinning(self):
        f = self.make()
        f.manifest["files"][1]["role"] = "unreviewed_provider"
        f.repin_manifest()
        self.rejected(f)

    def test_duplicate_logical_member_is_rejected(self):
        f = self.make()
        f.manifest["files"][2]["path"] = f.manifest["files"][1]["path"]
        f.repin_manifest()
        self.rejected(f)

    def test_path_traversal_is_rejected(self):
        f = self.make()
        f.manifest["files"][1]["path"] = "../elsewhere.log"
        f.repin_manifest()
        self.rejected(f)

    def test_chunk_total_is_checked(self):
        f = self.make()
        f.manifest["total_chunks"] += 1
        f.repin_manifest()
        self.rejected(f)

    def test_failed_receipt_cannot_become_admitted(self):
        f = self.make("failed")
        f.receipt["modules"][0]["accepted"] = True
        f.repin_receipt()
        self.rejected(f)

    def test_failed_source_log_missing_is_rejected(self):
        f = self.make("failed")
        (f.root / (f.prefix + "SOURCE_FAILURE.log")).unlink()
        self.rejected(f)

    def test_diagnostic_marker_missing_is_rejected(self):
        f = self.make("diagnostic")
        (f.root / (f.prefix + "DECLARATION_PROGRESS.jsonl")).unlink()
        self.rejected(f)

    def test_changed_historical_run_is_rejected(self):
        f = self.make()
        f.receipt["github"]["GITHUB_RUN_ID"] = "124"
        f.repin_receipt()
        self.rejected(f)

    def test_changed_provider_execution_boundary_is_rejected(self):
        f = self.make()
        f.receipt["accepted_provider_replays_started"] = 1
        f.repin_receipt()
        self.rejected(f)

    def test_known_malformed_manifest_never_falls_back(self):
        name = next(iter(inspector.BINDINGS))
        f = self.make()
        result = inspector.inspect(name, {"schema": "wrong"}, [], root=f.root)
        self.assertEqual(result["status"], "needs-schema-review")

    def test_unknown_same_family_is_not_silently_skipped(self):
        f = self.make()
        result = inspector.inspect(f.name, f.manifest, [], root=f.root)
        self.assertEqual(result["status"], "needs-schema-review")
        root_name = "PUBLIC_EXPORT_MANIFEST.json"
        result = inspector.inspect(root_name, f.manifest, [], root=f.root)
        self.assertEqual(result["status"], "needs-schema-review")

    def test_other_manifest_family_returns_to_original_dispatch(self):
        f = self.make()
        for name, value in (("research/checkpoints/other/manifest.json",
                             {"files": [{"path": "genuinely-missing.lean"}]}),
                            ("research/checkpoints/other/PUBLIC_EXPORT_MANIFEST.json",
                             {"schema": "another-reviewed-schema"}),
                            ("research/checkpoints/four-base-two-exclusion-native254-admitted/"
                             "PUBLIC_EVIDENCE_MANIFEST.json", {"schema": inspector.SCHEMA})):
            self.assertIsNone(inspector.inspect(name, value, [], root=f.root))

    def test_duplicate_json_keys_are_rejected(self):
        with self.assertRaises(ValueError):
            inspector.parse(b'{"schema":"x","schema":"y"}')

    def test_nonfinite_json_is_rejected(self):
        with self.assertRaises(ValueError):
            inspector.parse(b'{"bad":NaN}')

    def test_symlink_member_is_rejected(self):
        f = self.make()
        path = f.root / (f.prefix + "LEAN_VERIFICATION.redacted.json")
        backup = path.with_name("untrusted-alias.json")
        path.rename(backup)
        path.symlink_to(backup.name)
        self.rejected(f)

    def test_executable_member_is_rejected(self):
        f = self.make()
        (f.root / f.parts[0]["path"]).chmod(0o755)
        self.rejected(f)

    def test_manifest_raw_identity_is_checked(self):
        f = self.make()
        path = f.root / f.name
        path.write_bytes(path.read_bytes() + b" ")
        self.rejected(f)

    def test_oversized_pin_fails_before_file_read(self):
        with self.assertRaises(ValueError):
            inspector.pin_fields({"bytes": inspector.MAX_EXPORT_BYTES + 1,
                                  "sha256": "0" * 64, "git_blob_sha1": "0" * 40})

    def test_inspector_does_not_modify_fixture(self):
        f = self.make()
        before = {p.relative_to(f.root).as_posix(): inspector.digest(p.read_bytes())
                  for p in f.root.rglob("*") if p.is_file()}
        f.verify()
        after = {p.relative_to(f.root).as_posix(): inspector.digest(p.read_bytes())
                 for p in f.root.rglob("*") if p.is_file()}
        self.assertEqual(before, after)


    def alias_failed(self, fixture, record_name, log_name):
        old_record = "ROOT_ACTUAL_FAILURE.json"
        old_log = "SOURCE_FAILURE.log"
        record = fixture.records.pop(old_record)
        record_pin = fixture.binding["custody"].pop(old_record)
        log_pin = fixture.binding["auxiliary"].pop(old_log)
        (fixture.root / (fixture.prefix + old_record)).rename(
            fixture.root / (fixture.prefix + record_name))
        (fixture.root / (fixture.prefix + old_log)).rename(
            fixture.root / (fixture.prefix + log_name))
        fixture.records[record_name] = record
        fixture.binding["custody"][record_name] = record_pin
        fixture.binding["auxiliary"][log_name] = log_pin
        fixture.binding["failure_record_name"] = record_name
        fixture.binding["failure_log_name"] = log_name
        return fixture

    def test_failure_compile_alias_retains_rejection(self):
        f = self.alias_failed(self.make("failed"), "FAILURE.json", "SOURCE_COMPILE.log")
        result = f.verify()
        self.assertEqual(result["recorded_original_disposition"], "REJECTED_NO_ADMISSION")
        self.assertEqual(result["admitted_modules"], [])
        self.assertEqual(result["decoded_objects"], 0)

    def test_root_failed_source_alias_retains_rejection(self):
        f = self.alias_failed(self.make("failed"), "ROOT_FAILURE.json", "FAILED_SOURCE.log")
        result = f.verify()
        self.assertEqual(result["recorded_original_disposition"], "REJECTED_NO_ADMISSION")
        self.assertEqual(result["admitted_modules"], [])
        self.assertEqual(result["decoded_objects"], 0)

    def test_alias_pair_mismatch_rejected(self):
        f = self.alias_failed(self.make("failed"), "FAILURE.json", "SOURCE_COMPILE.log")
        f.binding["failure_log_name"] = "FAILED_SOURCE.log"
        with self.assertRaisesRegex(ValueError, "Unreviewed fixed failed-custody layout"):
            f.verify()

    def test_extra_alias_custody_record_rejected(self):
        f = self.alias_failed(self.make("failed"), "FAILURE.json", "SOURCE_COMPILE.log")
        f.binding["custody"]["EXTRA.json"] = f.write("EXTRA.json", json_bytes({}))
        with self.assertRaisesRegex(ValueError, "Failed-custody members differ"):
            f.verify()

    def test_missing_alias_record_never_falls_back(self):
        f = self.alias_failed(self.make("failed"), "FAILURE.json", "SOURCE_COMPILE.log")
        raw = (f.root / (f.prefix + "FAILURE.json")).read_bytes()
        f.write("ROOT_ACTUAL_FAILURE.json", raw)
        (f.root / (f.prefix + "FAILURE.json")).unlink()
        self.rejected(f)

    def test_missing_alias_log_never_falls_back(self):
        f = self.alias_failed(self.make("failed"), "ROOT_FAILURE.json", "FAILED_SOURCE.log")
        raw = (f.root / (f.prefix + "FAILED_SOURCE.log")).read_bytes()
        f.write("SOURCE_FAILURE.log", raw)
        (f.root / (f.prefix + "FAILED_SOURCE.log")).unlink()
        self.rejected(f)

    def test_changed_alias_log_bound_to_original_receipt(self):
        f = self.alias_failed(self.make("failed"), "FAILURE.json", "SOURCE_COMPILE.log")
        pin = f.write("SOURCE_COMPILE.log", b"altered synthetic failure\n")
        f.binding["auxiliary"]["SOURCE_COMPILE.log"] = pin
        f.records["FAILURE.json"]["failed_source_log"] = pin
        f.repin_record("FAILURE.json")
        with self.assertRaisesRegex(ValueError, "Original failed source-log identity differs"):
            f.verify()

    def test_exact_23_production_dispositions(self):
        self.assertEqual(len(inspector.BINDINGS), 23)
        self.assertEqual(sum(b["kind"] == "admitted" for b in inspector.BINDINGS.values()), 17)
        self.assertEqual(sum(b["kind"] == "failed" for b in inspector.BINDINGS.values()), 5)
        self.assertEqual(sum(b["kind"] == "diagnostic" for b in inspector.BINDINGS.values()), 1)
        added = {p: b for p, b in inspector.BINDINGS.items()
                 if p.startswith("research/checkpoints/base-one-")}
        self.assertEqual(len(added), 14)
        self.assertEqual(sum(b["kind"] == "failed" for b in added.values()), 4)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True, type=Path,
                        help="Full checkout containing all 23 exact custody packets")
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SyntheticCustodyTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    actual = []
    for name, binding in inspector.BINDINGS.items():
        try:
            raw = inspector.read_exact(args.repository.resolve(), name, binding["manifest"],
                                       inspector.MAX_METADATA_BYTES)
            row = inspector.inspect(name, inspector.parse(raw), [], root=args.repository)
        except (ValueError, KeyError, TypeError, OSError) as error:
            row = {"path": name, "status": "needs-schema-review", "error": str(error)}
        actual.append(row)
    failed_actual = [row for row in actual if row["status"] != "inspected-archive-metadata"]
    report = {
        "schema": "p196-public-export-inspector-python-tests-v1",
        "synthetic_test_count": result.testsRun,
        "synthetic_failures": len(result.failures),
        "synthetic_errors": len(result.errors),
        "actual_repository_cases": actual,
        "actual_repository_failures": len(failed_actual),
        "proofs_rerun": False, "fresh_native_admission_claimed": False}
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if result.wasSuccessful() and not failed_actual else 1


if __name__ == "__main__":
    raise SystemExit(main())
