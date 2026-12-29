#!/usr/bin/env python3
"""Nine suffix targets in one separately reserved staged evidence scope."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import sys
import time

sys.dont_write_bytecode = True
PROGRAM_PINS = {
    "cohort_common.py": "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c",
    "process_once.py": "bb3d1755446fa6746c7cc2cb77d74dd8eba68e46b09abf19880face5797145fc",
    "cohort_preflight.py": "b6e68b2a037db1934be772a22e5cd3ddf578d00262a7df13457f2b3ea0dd5f34"
}
HERE = Path(__file__).resolve().parent
for name, expected in PROGRAM_PINS.items():
    path = HERE / name
    if path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("COHORT_HELPER_IDENTITY")
sys.path.insert(0, str(HERE))
from cohort_common import (CohortError, need, save, write_new, read, parse, at, file_pin,
                           compare, copy_new, inventory, pin)
from cohort_preflight import preflight, module_file, CUSTODY, TARGETS
from process_once import run_once, KINDS, WORK, BASE, TOOLCHAIN, LEAN, CHECKER

LOCAL = "LOCAL_STAGE_VALIDATED_PENDING_INDEPENDENT_ACCEPTANCE"
OBJECT_CAP = 67108864
RAW_CAP = 1073741824
METADATA_CAP = 67108864
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def audit_rows(raw, endpoints):
    pattern = re.compile(r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    out = []
    text = raw.decode("utf-8", errors="strict")
    position = 0
    while position < len(text):
        if not text[position:].strip():
            break
        found = pattern.match(text, position)
        need(found is not None and found.end() > position,
             "UNEXPECTED_IMPORTED_AUDIT_OUTPUT")
        position = found.end()
        axioms = [] if found.group(2) is None else [x.strip() for x in found.group(2).split(",") if x.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED,
             "FORBIDDEN_OR_DUPLICATE_AXIOM")
        out.append({"endpoint": found.group(1), "axioms": axioms})
    need([x["endpoint"] for x in out] == endpoints, "EXACT_AUDIT_ENDPOINT_ORDER")
    return out

class Cohort:
    def __init__(self):
        self.ownership = {"created_current_custody": False}
        self.started = time.monotonic()
        self.deadline = self.started + 4500
        self.current = None
        self.directory = None
        self.sequence = 0
        self.local = {}
        self.closed_manifests = {}
        self.state = {i: {"module": TARGETS[i - 1], "status": "NOT_ENTERED",
                         "calls": {k: 0 for k in KINDS}} for i in range(1, 2)}

    def event(self, code, fields=None):
        self.sequence += 1
        save(CUSTODY / "events" / ("%05d.json" % self.sequence),
             {"sequence": self.sequence, "code": code, "unix_ns": time.time_ns(),
              "elapsed_seconds": time.monotonic() - self.started, **(fields or {})})

    def enforce_capture_bound(self):
        rows = inventory(CUSTODY)
        raw_bytes = sum(r["bytes"] for r in rows if r["path"].endswith((".olean", ".lean", ".log")))
        metadata_bytes = sum(r["bytes"] for r in rows) - raw_bytes
        need(raw_bytes <= RAW_CAP and metadata_bytes <= METADATA_CAP,
             "CAPTURE_BOUND_EXCEEDED_COMPLETE_LOCAL_BYTES_RETAINED")

    def prior_paths(self, ordinal):
        result = []
        for i in range(1, ordinal):
            need(i in self.local and self.state[i]["status"] == LOCAL,
                 "PRIOR_LOCAL_STAGE_NOT_VALIDATED")
            root = CUSTODY / "stages" / ("%02d" % i)
            closed = self.closed_manifests[i]
            compare(file_pin(root / "complete_stage_manifest.json"), closed["pin"])
            manifest = closed["document"]
            for row in manifest["files"]:
                path = at(root, row["path"])
                compare(file_pin(path), row)
                result.append(path)
            result.append(root / "complete_stage_manifest.json")
        return result

    def protection(self, stage, official):
        paths = list(self.context["control_paths"]) + list(self.context["runtime_paths"])
        for module in self.context["external_rows"]:
            paths += [module_file(BASE, module, ".lean"), module_file(BASE, module, ".olean")]
        for i in range(1, stage["ordinal"]):
            module = TARGETS[i - 1]
            paths += [module_file(BASE, module, ".lean"), module_file(BASE, module, ".olean")]
        paths += self.prior_paths(stage["ordinal"])
        compare(file_pin(self.overlay_receipt), self.overlay_receipt_pin)
        paths += self.overlay_paths + [self.overlay_receipt]
        paths += [self.source, self.directory / "source.lean"]
        if official:
            paths += [self.obj, self.directory / "object.olean"]
            for kind in KINDS:
                process_dir = self.directory / "processes" / kind
                if (process_dir / "receipt.json").exists():
                    paths += [process_dir / "intent.json", process_dir / "receipt.json",
                              process_dir / "output.log"]
        if (self.directory / "AxiomAudit.lean").exists():
            paths.append(self.directory / "AxiomAudit.lean")
        need(len(paths) == len(set(paths)), "PROTECTION_PATH_DUPLICATE")
        project = [p for p in paths if p.is_relative_to(BASE) or p.is_relative_to(self.verification) or
                   p in (self.directory / "source.lean", self.directory / "object.olean")]
        phase = "project_paths_before_official" if official else "project_paths_before_compile"
        expected = self.context["maps"]["stages"][stage["ordinal"] - 1][phase]
        need(sorted(str(p) for p in project) == sorted(expected), "PHYSICAL_PROJECT_MAP")
        return [{"path": str(p), **file_pin(p)} for p in sorted(paths, key=str)]

    def unchanged(self, before, destination):
        after = [{"path": row["path"], **file_pin(Path(row["path"]))} for row in before]
        save(destination, after)
        need(before == after, "PROTECTED_BYTES_CHANGED")

    def imports(self, stage):
        result = []
        earlier = {TARGETS[i - 1]: i for i in range(1, stage["ordinal"])}
        for module in stage["project_import_closure"]:
            if module in self.context["external_rows"]:
                entry = self.context["external_rows"][module]
                source, obj = entry["source"], entry["object"]
                origin = {"kind": "PRIOR_GENUINE_EXTERNAL_ACCEPTANCE",
                          "authority_kind": entry["authority_kind"],
                          "record": entry["acceptance_record"]}
            else:
                need(module in earlier and earlier[module] in self.local,
                     "UNVALIDATED_OR_FORWARD_LOCAL_IMPORT")
                i = earlier[module]
                entry = self.local[i]
                source, obj = entry["source"], entry["object"]
                origin = {"kind": LOCAL, "stage": i, "Root_FULL": False,
                          "independent_acceptance_pending": True,
                          "complete_stage_manifest": self.closed_manifests[i]["pin"]}
            compare(file_pin(module_file(BASE, module, ".lean")), source)
            compare(file_pin(module_file(BASE, module, ".olean")), obj)
            result.append({"module": module, "source": source, "object": obj, "origin": origin})
        need(len(result) == stage["project_import_count"] and
             len({r["module"] for r in result}) == len(result), "DECLARED_IMPORT_CLOSURE")
        return result

    def prepare_import_overlay(self, stage):
        rows = self.imports(stage)
        need([r["module"] for r in rows] == stage["project_import_closure"] and
             stage["module"] not in {r["module"] for r in rows},
             "OVERLAY_EXACT_DECLARED_IMPORT_CLOSURE")
        copied = []
        for row in rows:
            for extension, kind, cap in ((".lean", "source", METADATA_CAP),
                                         (".olean", "object", OBJECT_CAP)):
                original = module_file(BASE, row["module"], extension)
                destination = module_file(self.verification, row["module"], extension)
                before = file_pin(original)
                compare(before, row[kind])
                need(not destination.exists() and original != destination,
                     "OVERLAY_DESTINATION_FRESH")
                copy_new(original, destination, row[kind], cap)
                original_after = file_pin(original)
                copied_after = file_pin(destination)
                compare(original_after, row[kind])
                compare(copied_after, row[kind])
                copied.append({"module": row["module"], "kind": kind,
                               "origin_path": str(original),
                               "destination_path": str(destination),
                               "identity": row[kind], "acceptance_origin": row["origin"],
                               "origin_before": before, "origin_after_copy": original_after,
                               "destination_after_copy": copied_after})
        expected = [module_file(self.verification, row["module"], extension)
                    for row in rows for extension in (".lean", ".olean")]
        self.overlay_paths = [Path(row["destination_path"]) for row in copied]
        need(self.overlay_paths == expected and
             len(self.overlay_paths) == 2 * stage["project_import_count"] and
             len(set(self.overlay_paths)) == len(self.overlay_paths),
             "OVERLAY_COMPLETE_SOURCE_OBJECT_PATH_SET")
        self.overlay_receipt = self.directory / "import_overlay.json"
        save(self.overlay_receipt, {
            "schema": "p196.original196_finite_data_resource_options_compile0003.import_overlay.v1",
            "status": "EXACT_COMPLETE_IMPORT_SOURCE_OBJECT_OVERLAY",
            "stage": stage["ordinal"], "module": stage["module"],
            "base_root": str(BASE), "verification_root": str(self.verification),
            "ordered_imports": stage["project_import_closure"], "copies": copied,
            "copy_count": len(copied), "project_search_roots": [str(self.verification)],
            "standard_library_root": str(TOOLCHAIN / "lib/lean"),
            "BASE_is_restoration_origin_not_search_fallback": True,
            "local_stage_validation_is_not_Root_FULL": True,
            "accepted_import_compiles": 0, "accepted_import_replays": 0})
        self.overlay_receipt_pin = file_pin(self.overlay_receipt)
        return rows

    def invoke(self, stage, kind):
        result = run_once(self.directory, self.verification, stage, kind,
                          self.source, self.obj, self.directory / "AxiomAudit.lean",
                          self.state[stage["ordinal"]]["calls"], self.deadline)
        self.event("PROCESS_BYTES_CAPTURED", {
            "stage": stage["ordinal"], "kind": kind,
            "receipt": file_pin(self.directory / "processes" / kind / "receipt.json")})
        return result

    def check_process(self, receipt, code):
        need(receipt["calls"] == 1 and receipt["retry_budget"] == 0 and
             receipt["returncode"] == 0 and receipt["unknown"] is False and
             receipt["timed_out"] is False and
             receipt["address_space_bytes"] == 8589934592 and
             0 <= receipt["wall_seconds"] <= receipt["declared_timeout_seconds"] and
             receipt["maximum_resident_kib"] is not None and
             0 <= receipt["maximum_resident_kib"] * 1024 <= 8589934592, code)

    def stage(self, stage):
        i = stage["ordinal"]
        self.current = stage
        self.state[i]["status"] = "ENTERED"
        self.directory = CUSTODY / "stages" / ("%02d" % i)
        self.directory.mkdir(parents=True, exist_ok=False)
        self.verification = WORK / "stage_work" / ("%02d" % i) / "lean"
        self.verification.mkdir(parents=True, exist_ok=False)
        self.source = module_file(self.verification, stage["module"], ".lean")
        self.obj = module_file(self.verification, stage["module"], ".olean")
        save(self.directory / "stage_identity.json", {
            "stage": stage, "candidate": os.environ["GITHUB_SHA"],
            "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
            "Root_FULL": False, "independent_acceptance_pending": True})
        copy_new(at(self.context["package"], stage["source_alias"]), self.source,
                 stage["source"], METADATA_CAP)
        copy_new(self.source, self.directory / "source.lean", stage["source"], METADATA_CAP)
        self.stage_imports = self.prepare_import_overlay(stage)
        save(self.directory / "import_inventory.json", {
            "module": stage["module"], "imports": self.stage_imports,
            "project_import_count": stage["project_import_count"],
            "total_closure": stage["project_import_count"] + 1,
            "local_stage_validation_is_not_prior_Root_FULL": True})
        save(self.directory / "runtime_identity.json", self.context["runtime"])
        before_compile = self.protection(stage, False)
        save(self.directory / "before_compile_protection.json", before_compile)
        compiler = self.invoke(stage, "compiler")
        obj_pin = None
        if self.obj.exists():
            obj_pin = file_pin(self.obj)
            save(self.directory / "produced_object_descriptor.json", obj_pin)
            if obj_pin["bytes"] <= OBJECT_CAP:
                copy_new(self.obj, self.directory / "object.olean", obj_pin, OBJECT_CAP)
            else:
                save(self.directory / "oversize_object.json", {
                    "status": "COMPLETE_LOCAL_OBJECT_RETAINED_NOT_TRANSPORT_ACCEPTED",
                    "complete_object_path": str(self.obj), "pin": obj_pin,
                    "limit": OBJECT_CAP, "always_artifact_root": str(WORK)})
        self.unchanged(before_compile, self.directory / "after_compile_protection.json")
        self.enforce_capture_bound()
        self.check_process(compiler, "COMPILER_FAILED_OR_UNKNOWN")
        need(obj_pin is not None and obj_pin["bytes"] <= OBJECT_CAP and
             (self.directory / "object.olean").exists(), "OBJECT_CUSTODY_INCOMPLETE")
        with self.obj.open("rb") as stream:
            need(stream.read(5) == b"olean", "EXPECTED_OLEAN_HEADER")
        before_kernel = self.protection(stage, True)
        save(self.directory / "before_kernel_protection.json", before_kernel)
        kernel = self.invoke(stage, "same_object_kernel")
        self.unchanged(before_kernel, self.directory / "after_kernel_protection.json")
        self.enforce_capture_bound()
        self.check_process(kernel, "KERNEL_FAILED_OR_UNKNOWN")
        raw_kernel = (self.directory / "processes/same_object_kernel/output.log").read_bytes()
        need(raw_kernel.decode("utf-8", errors="strict").strip() == "replaying " + stage["module"],
             "EXACT_SINGLE_KERNEL_TARGET")
        copy_new(at(self.context["package"], stage["fresh_audit_template"]["path"]),
                 self.directory / "AxiomAudit.lean", stage["fresh_audit_template"], METADATA_CAP)
        before_audit = self.protection(stage, True)
        save(self.directory / "before_audit_protection.json", before_audit)
        audit = self.invoke(stage, "fresh_imported_axiom_audit")
        self.unchanged(before_audit, self.directory / "after_audit_protection.json")
        self.enforce_capture_bound()
        self.check_process(audit, "AUDIT_FAILED_OR_UNKNOWN")
        axioms = audit_rows((self.directory / "processes/fresh_imported_axiom_audit/output.log").read_bytes(),
                            stage["ordered_audit_endpoints"])
        save(self.directory / "ordered_endpoint_axioms.json", axioms)
        compare(file_pin(self.obj), obj_pin)
        compare(file_pin(self.directory / "object.olean"), obj_pin)
        compare(file_pin(self.directory / "AxiomAudit.lean"), stage["fresh_audit_template"])
        validation = {"status": LOCAL, "stage": i, "module": stage["module"],
                      "source": stage["source"], "object": obj_pin,
                      "ordered_endpoints": stage["ordered_audit_endpoints"], "ordered_axioms": axioms,
                      "calls": dict(self.state[i]["calls"]), "accepted_import_compiles": 0,
                      "Root_FULL": False, "independent_actual_acceptance_pending": True,
                      "compiler": file_pin(self.directory / "processes/compiler/receipt.json"),
                      "same_object_kernel": file_pin(self.directory / "processes/same_object_kernel/receipt.json"),
                      "fresh_audit": file_pin(self.directory / "processes/fresh_imported_axiom_audit/receipt.json")}
        save(self.directory / "local_validation.json", validation)
        save(self.directory / "preinstall_custody_manifest.json", {
            "status": "ALL_LOCAL_VALIDATION_BYTES_CAPTURED_BEFORE_DEPENDENT_INSTALL",
            "stage": i, "files": inventory(self.directory)})
        self.enforce_capture_bound()
        # Current object exists only in its isolated verification root until this point.
        installed_source = module_file(BASE, stage["module"], ".lean")
        installed_object = module_file(BASE, stage["module"], ".olean")
        copy_new(self.directory / "source.lean", installed_source, stage["source"], METADATA_CAP)
        copy_new(self.directory / "object.olean", installed_object, obj_pin, OBJECT_CAP)
        save(self.directory / "dependency_install_binding.json", {
            "status": "BYTE_IDENTICAL_INSTALL_AFTER_LOCAL_VALIDATION",
            "source_path": str(installed_source), "source": file_pin(installed_source),
            "object_path": str(installed_object), "object": file_pin(installed_object),
            "preinstall_manifest": file_pin(self.directory / "preinstall_custody_manifest.json"),
            "Root_FULL": False})
        self.state[i]["status"] = LOCAL
        save(self.directory / "terminal_disposition.json", {
            **self.state[i], "stage": i, "Root_FULL": False, "independent_acceptance_pending": True})
        manifest = {"schema": "p196.original196_finite_data_resource_options_compile0003.complete_stage_custody.v1",
                    "stage": i, "module": stage["module"], "status": LOCAL,
                    "files": inventory(self.directory), "Root_FULL": False}
        save(self.directory / "complete_stage_manifest.json", manifest)
        self.closed_manifests[i] = {
            "document": manifest,
            "pin": file_pin(self.directory / "complete_stage_manifest.json")}
        self.local[i] = {"source": stage["source"], "object": obj_pin}
        self.event("LOCAL_STAGE_COMPLETE", {
            "stage": i, "manifest": file_pin(self.directory / "complete_stage_manifest.json"),
            "Root_FULL": False})

    def close(self, error):
        if not self.ownership["created_current_custody"]:
            return
        if error is not None and self.current is not None:
            i = self.current["ordinal"]
            self.state[i]["status"] = "FAILED_OR_INCOMPLETE_CLOSED_NO_RETRY"
            self.local.pop(i, None)
            if self.directory is not None and self.directory.is_dir():
                save(self.directory / "failure_disposition.json", {
                    "stage": i, "error_class": type(error).__name__,
                    "code": str(error) if isinstance(error, CohortError) else "UNEXPECTED_EXCEPTION",
                    "calls": dict(self.state[i]["calls"]), "Root_FULL": False,
                    "later_stages": "NOT_ENTERED", "unknown_outcomes_closed": True})
                save(self.directory / "failed_stage_custody_manifest.json", {
                    "status": "AVAILABLE_BYTES_CAPTURED_WITHOUT_ACCEPTANCE",
                    "stage": i, "files": inventory(self.directory)})
        self.event("COHORT_CLOSED", {"complete_local_stages": sorted(self.local),
                                   "error_class": None if error is None else type(error).__name__})
        save(CUSTODY / "cohort_result.json", {
            "schema": "p196.original196_finite_data_resource_options_compile0003.result_index.v1",
            "status": "ALL_LOCAL_STAGES_COMPLETE_PENDING_INDEPENDENT_REVIEW"
                      if error is None else "STOPPED_WITH_PRIOR_COMPLETE_PREFIX",
            "candidate": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
            "attempt": 1, "stages": self.state, "complete_local_stages": sorted(self.local),
            "Root_FULL": False, "independent_acceptance_pending": True,
            "accepted_import_compiles": 0, "accepted_import_replays": 0,
            "search_calls": 0, "constructor_calls": 0, "decoder_calls": 0,
            "original_calls": 0, "archive_acquisition_calls": 0,
            "error_class": None if error is None else type(error).__name__})
        save(CUSTODY / "complete_custody_manifest.json", {
            "schema": "p196.original196_finite_data_resource_options_compile0003.available_custody.v1",
            "status": "COMPLETE_INVENTORY_OF_AVAILABLE_LOCAL_CUSTODY",
            "files": inventory(CUSTODY), "semantic_acceptance": False})

    def run(self, package, dispatch, dispatch_sha):
        error = None
        try:
            self.context = preflight(package, dispatch, dispatch_sha, self.ownership)
            (WORK / "empty_home").mkdir()
            (WORK / "tmp").mkdir()
            (WORK / "loader_empty").mkdir()
            for stage in self.context["stages"]:
                need(time.monotonic() < self.deadline, "COHORT_SUBJECT_PHASE_DEADLINE")
                self.stage(stage)
        except BaseException as found:
            error = found
        finally:
            try:
                self.close(error)
            except BaseException as closing:
                error = closing
                if self.ownership["created_current_custody"]:
                    try:
                        save(CUSTODY / "emergency_closure.json", {
                            "schema": "p196.original196_finite_data_resource_options_compile0003.emergency_closed.v1",
                            "status": "INCOMPLETE_CUSTODY_CLOSED_NO_RETRY",
                            "candidate": os.environ.get("GITHUB_SHA"),
                            "run_id": os.environ.get("GITHUB_RUN_ID"),
                            "attempt": 1, "error_class": type(closing).__name__,
                            "stages": self.state, "complete_local_stages": sorted(self.local),
                            "Root_FULL": False, "always_artifact_root": str(WORK)})
                    except BaseException:
                        pass
        return 0 if error is None else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--dispatch", required=True)
    parser.add_argument("--dispatch-sha256", required=True)
    args = parser.parse_args()
    try:
        code = Cohort().run(args.package, args.dispatch, args.dispatch_sha256)
    except BaseException:
        code = 1
    print('{"scope":"original196_finite_data_resource_options_compile0003","custody":"/tmp/p196_original196_finite_data_resource_options_compile0003/custody","exit":' + str(code) + '}')
    raise SystemExit(code)

if __name__ == "__main__":
    main()
