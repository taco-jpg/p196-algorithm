#!/usr/bin/env python3
"""Inactive Std-only two-module local13 component. No downloader, parent restoration, or activation."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import resource
import stat
import sys
import time

HERE = Path(__file__).resolve().parent
SCOPE_GIT = "3c6049d2ba22d772a3fc49fd86c7fff87ce538bf"
SCOPE_SHA256 = "aa3ed23a15249961807a8bce95b856d2533653465f9df2474ccab9b6b98df4c7"
WORK_NAME = "p196-std-only-local13-native"
MODE = "STD_ONLY_ZERO_PROJECT_PARENT_BUILD_TWO_NEW"
ACTIVE_STATE = "ROOT_BOUND_EXACT_R95_STD_ONLY_LOCAL13"
BINDING_SCHEMA = "p196-std-only-local13-native-run-binding-v1"
REPOSITORY = "taco-jpg/p196-algorithm"
HELPERS = {
    "standalone_gate": ("helpers/standalone_gate.py", 47799, "c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a", "bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e"),
    "export_stage_bytes": ("helpers/export_stage_bytes.py", 7128, "690777b2d99c3ea6284581dbe5f4f1c423d58e91", "2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6"),
}


def import_exact(name):
    relative, size, git, sha = HELPERS[name]
    path = HERE / relative
    for parent in [HERE, path.parent]:
        if parent.is_symlink() or not parent.is_dir():
            raise RuntimeError("Unsafe component helper directory")
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != size:
        raise RuntimeError("Wrong complete helper file")
    body = path.read_bytes()
    after = path.lstat()
    if (before.st_dev, before.st_ino, before.st_mode, before.st_size, before.st_mtime_ns, before.st_ctime_ns) != (
            after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns, after.st_ctime_ns):
        raise RuntimeError("Helper changed during source authentication")
    if hashlib.sha256(body).hexdigest() != sha or hashlib.sha1(
            ("blob " + str(len(body)) + "\0").encode("ascii") + body).hexdigest() != git:
        raise RuntimeError("Wrong exact helper identity")
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(name, loader=None))
    module.__file__ = str(path)
    exec(compile(body, str(path), "exec"), module.__dict__)
    return module


g = import_exact("standalone_gate")
x = import_exact("export_stage_bytes")
g.WORK_NAME = WORK_NAME
g.require(g.FLAGS == ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"],
          "Strict inherited native flags changed")


def load_scope():
    raw = g.regular_path(HERE, "scope.json").read_bytes()
    record = g.byte_identity(raw)
    g.require(record["git_blob"] == SCOPE_GIT and record["sha256"] == SCOPE_SHA256,
              "Immutable Std-only scope changed")
    scope = g.load_json(raw, "Std-only scope")
    g.require(scope["schema"] == "p196-std-only-local13-full9-native-scope-v1", "Wrong scope schema")
    g.require(scope["counts"] == {
        "new_targets": 2, "new_endpoints": 9, "new_arguments": 6, "native_stages": 6,
        "compiler_observations": 2, "restored_project_objects": 0, "initial_objects": 0,
        "initial_context_files": 4, "final_objects": 2, "final_context_files": 6,
        "Foundation_restoration": 0, "old31_restoration": 0, "accepted_dependency_native_runs": 0},
        "Exact zero-parent two-module scope required")
    g.require(scope["infrastructure"] == [] and scope["accepted_dependencies"] == []
              and scope["parent_context"] == [], "Old project restoration is forbidden")
    g.require(len(scope["targets"]) == 2
              and [len(t["full_statements"]) for t in scope["targets"]] == [5, 4]
              and sum(s["explicit_arguments"] for t in scope["targets"]
                      for s in t["full_statements"]) == 6, "Full9/6 caller scope changed")
    g.require(scope["targets"][0]["imports"] == ["Std"]
              and scope["targets"][1]["imports"] == [scope["targets"][0]["module"]],
              "Only the exact Std and same-cohort import edges are allowed")
    g.require(scope["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
              and scope["native_prior_debits"]["wall_seconds"] == 0
              and scope["native_prior_debits"]["cpu_seconds"] == 0, "Native group or prior changed")
    g.require(scope["limits"]["virtual_memory_bytes"] == 8589934592
              and scope["limits"]["per_audit_wall_seconds"] == 60
              and scope["limits"]["cleanup_wall_seconds"] == 3
              and scope["limits"]["threads"] == 1
              and scope["limits"]["one_cpu"] is True
              and scope["limits"]["default_stack_unchanged"] is True, "Strict resource policy changed")
    g.require(scope["provider_requests_by_component"] == 0 and scope["ledger_written"] is False
              and scope["trace_synthesized"] is False and scope["canonical_verifier_invoked"] is False,
              "Standalone no-provider/no-ledger scope changed")
    return scope, raw


def check_binding(scope, binding):
    fields = {
        "schema", "state", "supplier_mode", "source_commit", "base_commit", "run_id", "job_id",
        "attempt", "workflow_name", "job_name", "root_input_review", "controller_record",
        "scope_record", "input_root", "runtime_root", "runtime_input_authority",
        "restored_project_objects", "provider_requests_by_component"}
    g.require(set(binding) == fields and binding["schema"] == BINDING_SCHEMA
              and binding["state"] == ACTIVE_STATE and binding["supplier_mode"] == MODE,
              "Inactive or malformed Std-only run binding")
    for key in ("source_commit", "base_commit", "root_input_review"):
        g.require(isinstance(binding[key], str) and re.fullmatch("[0-9a-f]{40}", binding[key]),
                  "Unbound current " + key)
    g.require(type(binding["run_id"]) is int and binding["run_id"] > 0
              and type(binding["job_id"]) is int and binding["job_id"] > 0
              and binding["attempt"] == 1, "Unbound current execution")
    for key in ("workflow_name", "job_name"):
        g.require(isinstance(binding[key], str) and binding[key], "Unbound workflow identity")
    g.require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
              and os.environ.get("GITHUB_SHA") == binding["source_commit"]
              and os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])
              and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
              and os.environ.get("GITHUB_WORKFLOW") == binding["workflow_name"]
              and os.environ.get("GITHUB_JOB") == binding["job_name"], "Current host execution differs")
    g.require_identity(g.byte_identity(g.regular_path(HERE, "scope.json").read_bytes()),
                       binding["scope_record"], "current selected scope")
    g.require_identity(g.file_record(Path(__file__).resolve(), 1024 * 1024),
                       binding["controller_record"], "current selected controller")
    authority = binding["runtime_input_authority"]
    g.require(isinstance(authority, dict)
              and set(authority) == {"state", "input_path", "record", "origin"}
              and authority["state"] == "ROOT_AUTHENTICATED_EXACT_R95_RUNTIME_INPUT"
              and authority["input_path"] == scope["input_contract"]["runtime_only_authority_path"],
              "Future Root-authenticated local runtime input required")
    record = authority["record"]
    g.require(isinstance(record, dict) and type(record.get("bytes")) is int
              and 0 < record["bytes"] <= scope["limits"]["small_input_bytes"]
              and isinstance(record.get("sha256"), str)
              and re.fullmatch("[0-9a-f]{64}", record["sha256"])
              and isinstance(record.get("git_blob"), str)
              and re.fullmatch("[0-9a-f]{40}", record["git_blob"]), "Runtime authority is unbound")
    origin = authority["origin"]
    g.require(isinstance(origin, dict)
              and origin.get("kind") in ("ROOT_AUTHENTICATED_CURRENT_CARRIER",
                                         "ROOT_AUTHORIZED_EXISTING_LOCAL_RUNTIME")
              and isinstance(origin.get("root_custody_review"), str)
              and re.fullmatch("[0-9a-f]{40}", origin["root_custody_review"]),
              "No exact Root runtime custody authority")
    g.require(binding["restored_project_objects"] == 0
              and binding["provider_requests_by_component"] == 0, "No inherited project objects or provider work")


class StdOnlyLocalThirteen(g.StandaloneGate):
    def __init__(self, scope, scope_raw, binding, binding_raw):
        selected_scope, selected_raw = load_scope()
        g.require(scope_raw == selected_raw and scope == selected_scope, "Constructor scope is not literal")
        g.require(g.load_json(binding_raw, "exact current run binding") == binding,
                  "Binding value differs from its whole original")
        check_binding(scope, binding)
        super().__init__(scope, scope_raw, binding, binding_raw)
        g.require(self.inputs.is_relative_to(self.tmp) and self.runtime.is_relative_to(self.tmp),
                  "Local runtime and source inputs must stay within RUNNER_TEMP")
        g.require(not self.inputs.is_relative_to(self.runtime) and not self.runtime.is_relative_to(self.inputs),
                  "Local runtime and source inputs must be disjoint")
        self.exporter = x.RawStageExporter(g, self.evidence, scope["exporter_limits"])
        self.runtime_input_record = None
        self.runtime_input_value = None

    def remaining(self):
        wall = min(self.limits["overall_wall_seconds"], self.scope["native_group_caps"]["wall_seconds"])
        wall -= time.monotonic() - self.started
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_used = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        cpu = min(self.limits["overall_cpu_seconds"], self.scope["native_group_caps"]["cpu_seconds"]) - cpu_used
        g.require(wall > 0, "Std-only cumulative1200 wall budget exhausted")
        g.require(cpu >= 1, "Std-only cumulative1200 measured child CPU budget exhausted")
        return wall, cpu

    def prepare(self):
        self.remaining()
        protected_sources = [(Path(__file__).name, self.binding["controller_record"]),
                             ("scope.json", self.binding["scope_record"])]
        protected_sources += [(row["path"], row["record"]) for row in self.scope["helpers"]]
        for relative, record in protected_sources:
            g.read_pinned(HERE, relative, record, self.limits["small_input_bytes"], self.protected_inputs)
        wanted = {row["path"] for row in self.scope["fixed_input_files"]}
        wanted.add(self.scope["input_contract"]["runtime_only_authority_path"])
        actual = set()
        for directory, dirs, names in os.walk(self.inputs, followlinks=False):
            for name in [*dirs, *names]:
                path = Path(directory) / name
                g.require(not path.is_symlink(), "Input symlink is forbidden")
                if path.is_file():
                    actual.add(path.relative_to(self.inputs).as_posix())
                else:
                    g.require(path.is_dir(), "Unexpected input node")
        g.require(actual == wanted and len(wanted) == 5, "Exact four source/audit inputs plus runtime authority required")
        g.require(not self.objects and not self.context_fixed and not self.accepted,
                  "The native project context must begin empty")
        for row in self.scope["fixed_input_files"]:
            raw = g.read_pinned(self.inputs, row["path"], row, self.limits["small_input_bytes"],
                                self.protected_inputs)
            g.write_new(self.evidence / "original-inputs" / g.safe_relative(row["path"]), raw)
            self.context_fixed[row["context_path"]] = self.install(row["context_path"], raw)
        for row in self.scope["targets"]:
            source = g.regular_path(self.context, row["context_source"]).read_text(encoding="utf-8")
            audit = g.regular_path(self.context, row["context_audit"]).read_text(encoding="utf-8")
            imports = re.findall(r"(?m)^import ([A-Za-z0-9_.]+)$", source)
            g.require(imports == row["imports"], "Exact source import edge changed")
            g.require(re.findall(r"(?m)^import ([A-Za-z0-9_.]+)$", audit) == [row["module"]],
                      "Imported full audit target changed")
            g.require(len(re.findall(r"(?m)^example(?: |:)", audit)) == len(row["full_statements"]),
                      "Full imported example count changed")
            for statement in row["full_statements"]:
                g.require(statement["public_header"] in source and statement["full_example"] in audit,
                          "Complete literal public caller or imported example changed")
        authority = self.binding["runtime_input_authority"]
        raw = g.read_pinned(self.inputs, authority["input_path"], authority["record"],
                            self.limits["small_input_bytes"], self.protected_inputs)
        value = g.load_json(raw, "Root local runtime authority")
        g.require(value["schema"] == "p196-std-only-local13-root-runtime-validation-v1"
                  and value["state"] == "ROOT_AUTHENTICATED_EXACT_R95_RUNTIME",
                  "Runtime receipt schema/state mismatch")
        execution = {k: self.binding[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt")}
        g.require(value["current_execution"] == execution
                  and value["root_input_review"] == self.binding["root_input_review"]
                  and value["runtime_root"] == str(self.runtime)
                  and value["runtime_origin"] == authority["origin"], "Current runtime custody binding differs")
        g.require(value["project_objects_supplied"] == 0 and value["provider_requests_by_component"] == 0
                  and value["runtime_inventory_regular_files"] == 4672
                  and value["runtime_source_descriptor_git"] == self.scope["runtime"]["source_descriptor_git"],
                  "Runtime authority cannot restore old project objects")
        self.runtime_records, manifest_raw, manifest_record = g.runtime_inventory(self.scope, self.runtime, True)
        g.require_identity(manifest_record, value["runtime_manifest_record"], "Root-authenticated runtime manifest")
        g.require_identity(self.runtime_records[self.scope["runtime"]["lean_relative_path"]],
                           value["lean_record"], "Root-authenticated compiler")
        g.require_identity(self.runtime_records[self.scope["runtime"]["checker_relative_path"]],
                           value["checker_record"], "Root-authenticated replay executable")
        self.runtime_input_record = g.byte_identity(raw)
        self.runtime_input_value = value
        g.write_new(self.evidence / "runtime-input-authority.original.json", raw)
        self.exporter.required("runtime-input-authority.original.json")
        g.write_new(self.evidence / "runtime_manifest.original.json", manifest_raw)
        g.write_json(self.evidence / "runtime-files.before.json", self.runtime_records)
        self.before_context = self.context_snapshot()
        g.require(len(self.before_context) == 4 and len(self.objects) == 0
                  and self.infra_ready == {}, "Wrong initial0/4 context")
        prepared = {
            "schema": "p196-std-only-local13-preparation-v1",
            "status": "EXACT_STD_ONLY_ZERO_PARENT_INPUTS_PREPARED",
            "execution": execution, "runtime_input_authority": self.runtime_input_record,
            "runtime_manifest": manifest_record, "runtime_source_descriptor_git": self.scope["runtime"]["source_descriptor_git"],
            "protected_input_records": self.protected_inputs, "context_records": self.before_context,
            "restored_project_objects": 0, "Foundation_restoration": 0, "old31_restoration": 0,
            "native_group_caps": self.scope["native_group_caps"], "native_prior_debits": self.scope["native_prior_debits"],
            "provider_requests_by_component": 0, "canonical_ledger_written": False}
        g.write_json(self.evidence / self.scope["paths"]["preparation_receipt"], prepared)
        self.exporter.required(self.scope["paths"]["preparation_receipt"])
        self.status = "PREPARED"
        self.remaining()

    def compiler_observation(self, phase):
        try:
            return super().compiler_observation(phase)
        finally:
            self.exporter.process("compiler-" + phase)
            self.exporter.emit("compiler-" + phase + ".json")

    def stage(self, number, kind, row, classification):
        try:
            return super().stage(number, kind, row, classification)
        finally:
            self.exporter.stage(str(number).zfill(2) + "-" + kind)

    def run(self):
        self.prepare()
        self.compiler_observation("before-native")
        number = 0
        for row in self.scope["targets"]:
            number += 1
            source_axioms = self.stage(number, "compile", row, "NEW_SOURCE")
            number += 1
            self.stage(number, "replay", row, "NEW_SOURCE")
            number += 1
            audit_axioms = self.stage(number, "audit", row, "NEW_SOURCE")
            g.require(audit_axioms == source_axioms, "Source and complete imported axiom observations differ")
            self.accepted[row["module"]] = {
                "status": "EXACT_STD_ONLY_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED",
                "source": g.source_pin(row), "object": self.objects[row["module"]],
                "endpoints": row["endpoints"], "full_statements": row["full_statements"],
                "observed_axioms": audit_axioms, "canonical_replay_key": None,
                "ledger_written": False, "trace": None}
        self.compiler_observation("after-native")
        self.protected_unchanged(full=True)
        final_context = self.context_snapshot()
        g.require(number == 6 and len(self.stage_records) == 6
                  and all(row["status"] == "PASS" for row in self.stage_records),
                  "Exactly six successful new stages required")
        g.require(len(self.accepted) == 2 and len(self.objects) == 2
                  and self.infra_ready == {} and len(final_context) == 6,
                  "Exact final two-object/six-file context required")
        self.remaining()
        self.status = "STD_ONLY_LOCAL13_TWO_MODULES_NINE_FULL_ENDPOINTS_ACCEPTED"
        result = {
            "schema": "p196-std-only-local13-scoped-acceptance-v1", "status": self.status,
            **{k: self.binding[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt")},
            "runtime_input_authority": self.runtime_input_record,
            "runtime_manifest_sha256": self.scope["runtime"]["manifest_sha256"],
            "new_modules": self.accepted, "new_module_count": 2, "new_full_endpoint_count": 9,
            "new_explicit_caller_arguments": 6, "new_source_compiles": 2, "new_same_object_replays": 2,
            "new_full_imported_audits": 2, "retained_accepted_objects": 0,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0, "accepted_dependency_audits": 0,
            "Foundation_restoration": 0, "old31_restoration": 0, "initial_context_records": self.before_context,
            "final_context_objects": 2, "final_context_records": final_context,
            "stage_records": self.stage_records, "compiler_observations": self.compiler_records,
            "native_group_caps": self.scope["native_group_caps"], "native_prior_debits": self.scope["native_prior_debits"],
            "provider_requests_by_component": 0, "canonical_ledger_entries_added": 0,
            "canonical_verifier_invoked": False, "trace_synthesized": False,
            "mathematical_scope": self.scope["result_scope"],
            "aggregate_wall_seconds": time.monotonic() - self.started}
        g.write_json(self.evidence / self.scope["paths"]["acceptance_receipt"], result)
        self.exporter.required(self.scope["paths"]["acceptance_receipt"])
        return result

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and path.is_file() and not path.is_symlink():
                partial[row["module"]] = g.file_record(path)
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        current_cpu = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        result = {
            "schema": "p196-std-only-local13-attempt-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_LOCAL13_ACCEPTANCE",
            "failure": failure, "last_started_stage": self.current_stage,
            "completed_stage_records": self.stage_records,
            "accepted_new_modules": sorted(self.accepted), "present_output_objects": partial,
            "partial_objects_are_not_acceptance": True, "restored_project_objects": 0,
            "runtime_input_authority": self.runtime_input_record,
            "native_group_caps": self.scope["native_group_caps"], "native_prior_debits": self.scope["native_prior_debits"],
            "current_measured_child_cpu_seconds": current_cpu,
            "aggregate_wall_seconds": time.monotonic() - self.started,
            "provider_requests_by_component": 0, "canonical_ledger_written": False}
        g.write_json(self.evidence / self.scope["paths"]["attempt_receipt"], result)
        print("STD_ONLY_LOCAL13_ATTEMPT " + json.dumps(result, sort_keys=True), flush=True)
        self.exporter.required(self.scope["paths"]["attempt_receipt"])
        self.exporter.emit(self.scope["paths"]["preparation_receipt"])
        self.exporter.emit(self.scope["paths"]["acceptance_receipt"])
        summary = self.exporter.collect_existing()
        g.write_json(self.evidence / "raw-native-export-summary.json", summary)
        return result


def main():
    g.require(sys.argv[1:] == ["run-bound"], "Use run-bound only after the exact Root runtime binding")
    scope, scope_raw = load_scope()
    binding_raw = g.regular_path(HERE, "run-binding.json").read_bytes()
    binding = g.load_json(binding_raw, "current Root runtime binding")
    gate = StdOnlyLocalThirteen(scope, scope_raw, binding, binding_raw)
    failure = None
    try:
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        gate.close_receipt(failure)
    if failure is not None:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
