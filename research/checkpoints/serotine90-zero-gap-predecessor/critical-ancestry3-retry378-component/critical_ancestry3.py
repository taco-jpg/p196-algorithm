#!/usr/bin/env python3
"""Inactive actual196 ancestry chain; one copied Foundation and three new triples."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ENGINE = {"bytes":47799,"sha256":"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e","git_blob":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"}
EXPORTER = {"bytes":7128,"sha256":"2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6","git_blob":"690777b2d99c3ea6284581dbe5f4f1c423d58e91"}
SPEC = {"bytes":47201,"sha256":"e3eb558543f2082ce6b94cdecbd8010644afd4153f647c69704d76abc43c0ed3","git_blob":"2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def local_module(name, relative, expected):
    path = HERE / relative
    for item in reversed([path.parent, *path.parent.parents]):
        require(item.is_dir() and not item.is_symlink(), "Unsafe helper directory")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and before.st_size == expected["bytes"], "Wrong helper size or type")
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()}
    after = path.lstat()
    require(actual == expected and (before.st_dev, before.st_ino, before.st_mode, before.st_size,
            before.st_mtime_ns, before.st_ctime_ns, before.st_nlink) ==
            (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns,
             after.st_ctime_ns, after.st_nlink), "Helper identity changed")
    module_spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(module_spec)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module

g = local_module("p196_critical_ancestry3_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_critical_ancestry3_exporter", "helpers/export_stage_bytes.py", EXPORTER)


def pin(record):
    return {"bytes": record["bytes"], "sha256": record["sha256"],
            "git_blob": record.get("git_blob", record.get("computed_git_blob"))}


def valid_pin(record, label):
    require(isinstance(record, dict) and type(record.get("bytes")) is int
            and record["bytes"] >= 0 and isinstance(record.get("sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and isinstance(pin(record)["git_blob"], str)
            and re.fullmatch("[0-9a-f]{40}", pin(record)["git_blob"]), "Unbound byte identity: " + label)
    return pin(record)


# Preserve the unchanged parent validator's original helper name.
checked_pin = valid_pin


def sha_record(record, label):
    require(isinstance(record, dict) and type(record.get("bytes")) is int
            and record["bytes"] > 0 and isinstance(record.get("sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", record["sha256"]), "Unbound archive identity: " + label)
    return record


def exact_paths(root):
    result = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in [*dirs, *names]:
            path = Path(directory) / name
            mode = path.lstat().st_mode
            require(not path.is_symlink() and (stat.S_ISDIR(mode) or stat.S_ISREG(mode)),
                    "Nonregular materialized input")
            if stat.S_ISREG(mode):
                result.add(path.relative_to(root).as_posix())
    return result


COUNTS = {"fresh_modules":3,"new_full_endpoints":6,"explicit_arguments":27,"source_compiles":3,"same_object_replays":3,"full_audit_files":3,"native_stages":9,"retained_parent_objects":1,"retained_parent_context_files":2,"new_fixed_source_audit_files":6,"initial_context_objects":1,"initial_context_files":8,"final_context_objects":4,"final_context_files":11,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":27,"supplemental_explicit_arguments":0,"full_audit_examples":6}


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed strict Foundation ancestry3 scope")
    require(spec["schema"] == "p196-critical-ancestry3-strict-foundation-spec-v1"
            and spec["infrastructure"] == [], "Wrong strict ancestry3 scope")
    require([r["module"] for r in spec["targets"]] == [
        "P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor",
        "P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction",
        "P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"],
        "Changed first-six, generic-nine, actual196 dependency order")
    require([[x["explicit_arguments"] for x in r["full_statements"]]
             for r in spec["targets"]] == [[6, 6], [5, 5, 0], [5]]
            and [r["audit_example_arities"] for r in spec["targets"]] == [[6, 6], [5, 5, 0], [5]]
            and [r["supplemental_statements"] for r in spec["targets"]] == [[], [], []],
            "Changed six complete callers or the zero-argument numeric endpoint")
    require(spec["counts"] == COUNTS, "Changed strict1/2 ->1/8 ->4/11 scope")
    foundation = spec["foundation"]
    require(foundation["module"] == "P196.Foundations.LychrelDigitSums"
            and pin(foundation["source"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and pin(foundation["object"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation_context"] == {
                foundation["context_source"]: foundation["source"],
                foundation["context_object"]: foundation["object"]},
            "Changed exact accepted Foundation source/object pair")
    require(spec["source_control"]["handoff_record"]["git_blob"] ==
            "c2795ef9f8371c7f71101b61119832ff0a06740c"
            and spec["source_control"]["no_whole25_or31_context_restoration"] is True,
            "Wrong reviewed handoff or old-context policy")
    require(spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["prior_native_costs"] == {"attempts": 1, "wall_seconds": 154, "cpu_seconds": 141}
            and spec["limits"]["overall_wall_seconds"] == 1800
            and spec["limits"]["overall_cpu_seconds"] == 1800
            and spec["limits"]["virtual_memory_bytes"] == 8589934592
            and spec["limits"]["one_cpu"] is True and spec["limits"]["threads"] == 1
            and spec["limits"]["default_stack_unchanged"] is True,
            "Changed finite resource envelope")
    require(spec["exporter_limits"]["raw_export_max_files"] == 67
            and spec["exporter_limits"]["raw_export_chunk_bytes"] == 32768
            and spec["output_contract"]["success_raw_members"] == 67,
            "Changed bounded67 original export contract")
    require(spec["future_current_execution"] is None and spec["future_carrier_authority"] is None
            and spec["future_foundation_copy"] is None, "Fixed source invents future execution")
    return spec, raw


def validate_prior378(spec, authorities, historical_handoff, handoff):
    history = spec["retry_history"]
    authority = authorities[history["authority_file"]]
    root = authorities[history["root_review_file"]]
    peer = authorities[history["peer_review_file"]]
    prior = {"attempts": 1, "wall_seconds": 154, "cpu_seconds": 141}
    measured = {"wall_seconds": "153.95206555099998",
                "measured_child_cpu_seconds": "140.23218999999997"}
    require(spec["prior_native_costs"] == prior
            and history["charged_prior_native_costs"] == prior
            and authority["charged_prior_native_costs"] == prior
            and root["recovery_prior_debits"] == prior
            and {k: peer["derived_conservative_retry_prior"][k] for k in prior} == prior,
            "Prior failed module attempt or charged ceilings differ")
    require(authority["schema"] == "p196-critical-ancestry3-recovery378-root-authority-v1"
            and authority["state"] == "ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION"
            and root["schema"] == "p196-root179-actual378-diagnostic-review-v1"
            and root["status"] == "ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"
            and peer["schema"] == "p196-actual378-independent-failure-review-v1"
            and peer["status"] == "INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION",
            "Missing genuine failed378 Root and independent authority")
    require(authority["execution"] == root["execution"] == peer["execution"] == history["execution"]
            and authority["execution"]["terminal_outcome"] == "FAILURE"
            and root["failed_source"] == history["failed_source"]
            == "e5731216bd821564a1c704d19e0362e6a25922c5"
            and root["failed_stage"] == history["failed_stage"] == "01-compile"
            and root["actual_native_stages"] == 1
            and root["fresh_objects"] == root["fresh_endpoints"] == 0
            and authority["new_proof_credit"] == authority["new_project_object_credit"] == 0
            and peer["mathematical_admission"] is False,
            "Failed378 history cannot establish a new object or endpoint")
    require(authority["measured_cost_lexemes"] == history["measured_cost_lexemes"] == measured
            and root["failed_attempt_cost_lexemes"] == {
                "wall": measured["wall_seconds"],
                "measured_child_cpu": measured["measured_child_cpu_seconds"]}
            and peer["original_cost_lexemes"]["current_wall_seconds"] == measured["wall_seconds"]
            and peer["original_cost_lexemes"]["current_measured_child_cpu_seconds"]
            == measured["measured_child_cpu_seconds"]
            and authority["charged_cost_derivation"] == history["charged_cost_derivation"]
            and history["charged_cost_derivation"]["charged_integers_are_measurements"] is False,
            "Original decimal costs or conservative-ceiling qualification differs")
    require(authority["native_group_caps"] == root["recovery_same_group_caps"]
            == peer["same_group_caps"] == spec["native_group_caps"]
            and pin(authority["root_failure_review_record"]) == pin(history["root_review_record"])
            and pin(authority["independent_failure_review_record"]) == pin(history["peer_review_record"])
            and [r["prior_native_attempts"] for r in spec["targets"]] == [1, 0, 0]
            and spec["source_control"]["selected_source_native_attempts"] == [0, 0, 0]
            and all(r["source_native_acceptance"] is None for r in spec["targets"]),
            "Logical prior attempt, unattempted selected sources or original cap differs")
    require(handoff["schema"] == "p196-critical-ancestry3-retry378-repaired-source-handoff-v1"
            and pin(handoff["original_handoff_record"]) == spec["source_control"]["historical_handoff_record"]
            and pin(handoff["prior_failure_authority"]) == pin(history["authority_record"])
            and len(historical_handoff["modules"]) == len(handoff["modules"]) == 3,
            "Repair handoff does not preserve exact historical authority")
    for i, (selected, original) in enumerate(zip(handoff["modules"], historical_handoff["modules"])):
        require(selected["module"] == original["module"]
                and selected["imported_audit"] == original["imported_audit"]
                and selected["endpoints"] == original["endpoints"],
                "Repair changed a full public interface or imported audit")
        require((selected["original_source"] == original["source"]) if i < 2
                else (selected["source"] == original["source"]),
                "Original mathematical source history is not literal")


def check_binding(binding, spec):
    require(binding["schema"] == "p196-critical-ancestry3-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_ANCESTRY3"
            and binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_ANCESTRY3",
            "Inactive: current Foundation copy, runtime and execution must be bound")
    for key in ("source_commit", "base_commit", "root_input_review", "current_host_source_review"):
        require(isinstance(binding.get(key), str) and re.fullmatch("[0-9a-f]{40}", binding[key]),
                "Unbound current " + key)
    require(type(binding.get("run_id")) is int and binding["run_id"] > 0
            and type(binding.get("job_id")) is int and binding["job_id"] > 0
            and type(binding.get("attempt")) is int and binding["attempt"] == 1,
            "Unbound current execution")
    require(os.environ.get("GITHUB_REPOSITORY") == spec["repository"]
            and os.environ.get("GITHUB_SHA") == binding["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Current execution/environment differs")
    require(isinstance(binding.get("workflow_name"), str) and binding["workflow_name"]
            and isinstance(binding.get("job_name"), str) and binding["job_name"]
            and os.environ.get("GITHUB_WORKFLOW") == binding["workflow_name"]
            and os.environ.get("GITHUB_JOB") == binding["job_name"], "Current workflow/job differs")
    valid_pin(binding.get("controller_record"), "current selected controller")
    require(valid_pin(binding.get("scope_record"), "current selected scope") == SPEC,
            "Wrong selected scope identity")
    carrier = valid_pin(binding.get("current_carrier_record"), "complete current carrier")
    require(0 < carrier["bytes"] <= spec["limits"]["carrier_max_bytes"], "Current carrier exceeds bound")
    valid_pin(binding.get("foundation_copy_receipt_record"), "genuine current Foundation copy receipt")
    require(binding["foundation_authority"] == spec["foundation_authority"]["record"],
            "Historical Foundation authority differs")
    for key in ("input_root", "runtime_root", "whole_current_carrier_custody"):
        require(isinstance(binding.get(key), str) and Path(binding[key]).is_absolute(),
                "Unbound absolute local " + key)
    require(binding["provider_requests_by_component"] == 0
            and binding["accepted_dependency_native_runs"] == 0
            and binding["current_native_prior_attempts"] == 1,
            "No provider or accepted-dependency native work is permitted")


class Actual196Ancestry3(g.StandaloneGate):
    def __init__(self, spec, spec_raw, binding, binding_raw):
        check_binding(binding, spec)
        g.WORK_NAME = spec["paths"]["work_directory"]
        super().__init__(spec, spec_raw, binding, binding_raw)
        self.raw_exporter = x.RawStageExporter(g, self.evidence, spec["exporter_limits"])
        self.export_errors = []
        self.parent_snapshot, self.parent_objects = {}, {}
        self.foundation_copy_record = None
        self.status = "AUTHENTICATING_ONE_FOUNDATION_COPY"

    def remaining(self):
        wall, cpu = super().remaining()
        caps = self.scope["native_group_caps"]
        prior = self.scope["prior_native_costs"]
        wall = min(wall, caps["wall_seconds"] - prior["wall_seconds"]
                   - (self.limits["overall_wall_seconds"] - wall))
        cpu = min(cpu, caps["cpu_seconds"] - prior["cpu_seconds"]
                  - (self.limits["overall_cpu_seconds"] - cpu))
        require(wall > 0, "Ancestry3 cumulative wall budget exhausted")
        require(cpu >= 1, "Ancestry3 cumulative CPU budget exhausted")
        return wall, cpu

    def export(self, action, member):
        try:
            return getattr(self.raw_exporter, action)(member)
        except BaseException as error:
            self.export_errors.append({"action": action, "member": member,
                                       "type": type(error).__name__, "message": str(error)})
            return None

    def measured_costs(self):
        used = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)
        cpu = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        return {"prior_wall_seconds": self.scope["prior_native_costs"]["wall_seconds"],
                "prior_cpu_seconds": self.scope["prior_native_costs"]["cpu_seconds"],
                "current_wall_seconds": time.monotonic() - self.started,
                "current_measured_child_cpu_seconds": cpu,
                "wall_cap_seconds": 1200, "cpu_cap_seconds": 1200}

    def prepare(self):
        s, b = self.scope, self.binding
        authorities = {}
        for row in s["authority_files"]:
            raw = g.read_pinned(HERE, row["path"], row["record"], row["record"]["bytes"],
                                self.protected_inputs)
            g.write_new(self.evidence / "original-authority" / Path(row["path"]).name, raw, True)
            authorities[row["path"]] = g.load_json(raw, row["path"])
        authority = authorities["authority/foundation-copy-authority.json"]
        root = authorities["authority/admitted25-root.original.json"]
        peer = authorities["authority/admitted25-peer.original.json"]
        historical_handoff = authorities["authority/ancestry3-handoff.original.json"]
        handoff = authorities["authority/ancestry3-retry378-handoff.json"]
        validate_prior378(s, authorities, historical_handoff, handoff)
        f = s["foundation"]
        require(authority["schema"] == "p196-root179-critical-ancestry3-foundation-authority-v1"
                and authority["status"] == "EXISTING_ACCEPTED_R95_FOUNDATION_SOURCE_OBJECT_BINDING_NO_CURRENT_COPY"
                and authority["module"] == f["module"]
                and pin(authority["source"]) == pin(f["source"])
                and pin(authority["object"]) == pin(f["object"])
                and authority["admitted_parent"] == s["foundation_authority"]["admitted_parent"]
                and authority["runtime"] == s["runtime"]
                and authority["current_carrier"] is None and authority["current_copy_receipt"] is None,
                "Historical accepted Foundation authority differs")
        require(root["schema"] == "p196-root179-original317-scoped-native-admission-v1"
                and root["status"] == "ROOT_SCOPED_NATIVE_ACCEPTANCE"
                and peer["schema"] == "p196-original317-independent-native-review-v1"
                and peer["status"] == "PASS_SCOPED_NATIVE4_FULL5_69",
                "Original accepted25 authority differs")
        for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
            require(root[key] == authority["admitted_parent"][key]
                    and peer["original_execution"][key] == authority["admitted_parent"][key],
                    "Historical source/object execution differs: " + key)
        require(root["retained_context"] == peer["final60_context"]
                and len(root["retained_context"]) == 60
                and len(peer["final25_objects"]) == 25,
                "Historical complete25/60 admission differs")
        for relative, expected in s["foundation_context"].items():
            g.require_identity(pin(root["retained_context"][relative]), expected,
                               "accepted source/object " + relative)
            g.require_identity(pin(peer["final60_context"][relative]), expected,
                               "independent source/object " + relative)
        require(pin(peer["final25_objects"][f["module"]]) == pin(f["object"])
                and root["canonical_ledger_written"] is False,
                "Accepted Foundation object or canonical boundary differs")
        require([m["module"] for m in handoff["modules"]] == [r["module"] for r in s["targets"]]
                and handoff["scope"]["explicit_argument_total"] == 27
                and handoff["scope"]["old_native_stages"] == 0,
                "Changed literal ancestry handoff")

        expected_inputs = {s["paths"]["foundation_copy_receipt"]}
        expected_inputs.update(s["paths"]["foundation_context"] + "/" + p
                               for p in s["foundation_context"])
        require(exact_paths(self.inputs) == expected_inputs,
                "Direct input must contain exactly two Foundation files and one genuine copy receipt")
        copy_raw = g.read_pinned(self.inputs, s["paths"]["foundation_copy_receipt"],
                                 b["foundation_copy_receipt_record"],
                                 s["limits"]["foundation_copy_receipt_bytes"], self.protected_inputs)
        g.write_new(self.evidence / "foundation-copy.original.json", copy_raw, True)
        copy = g.load_json(copy_raw, "genuine current Foundation copy")
        require(copy["schema"] == "p196-critical-ancestry3-foundation-copy-v1"
                and copy["status"] == "AUTHENTICATED_CURRENT_CARRIER_EXACT_FOUNDATION_SOURCE_OBJECT_COPY",
                "Missing genuine current Foundation copy")
        for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt",
                    "root_input_review", "current_host_source_review"):
            require(copy[key] == b[key], "Current copy/execution differs: " + key)
        require(pin(copy["current_carrier_record"]) == pin(b["current_carrier_record"])
                and pin(copy["compact_record"]) == pin(s["foundation_authority"]["compact_record"])
                and copy["foundation_authority"] == s["foundation_authority"]["record"]
                and copy["copied_files"] == s["foundation_context"]
                and copy["runtime_manifest_sha256"] == s["runtime"]["manifest_sha256"],
                "Current carrier, exact compact, runtime or copied pair differs")
        require(copy["current_carrier_fully_authenticated"] is True
                and copy["compact_fully_authenticated"] is True
                and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                and copy["other_parent_project_objects_installed"] == 0
                and copy["accepted_dependency_compiles"] == 0
                and copy["accepted_dependency_replays"] == 0
                and copy["native_processes_by_reader"] == 0
                and copy["current_native_prior_attempts"] == s["prior_native_costs"]["attempts"],
                "Current copy receipt widens the strictly copy-only input")
        self.foundation_copy_record = g.byte_identity(copy_raw)
        carrier = Path(b["whole_current_carrier_custody"])
        self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)), carrier.name)
        self.carrier_record = g.file_record(self.carrier_path, s["limits"]["carrier_max_bytes"])
        g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current carrier")
        self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)
        g.write_new(self.evidence / "runtime-manifest.original.json", runtime_raw, True)
        for relative, expected in s["foundation_context"].items():
            raw = g.read_pinned(self.inputs, s["paths"]["foundation_context"] + "/" + relative,
                                expected, expected["bytes"], self.protected_inputs)
            installed = self.install(relative, raw)
            if relative.endswith(".olean"):
                self.objects[f["module"]] = installed
            else:
                self.context_fixed[relative] = installed
        self.parent_snapshot = self.context_snapshot()
        self.parent_objects = dict(self.objects)
        require(set(self.parent_snapshot) == set(s["foundation_context"])
                and len(self.objects) == 1 and len(self.context_fixed) == 1,
                "Only one accepted Foundation object and its source may enter the project context")
        for helper in s["helpers"]:
            g.read_pinned(HERE, helper["path"], helper["record"], helper["record"]["bytes"],
                          self.protected_inputs)
        g.read_pinned(HERE, "scope.json", SPEC, SPEC["bytes"], self.protected_inputs)
        g.read_pinned(HERE, s["paths"]["controller"], b["controller_record"],
                      b["controller_record"]["bytes"], self.protected_inputs)
        for row, original in zip(s["targets"], handoff["modules"]):
            source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                                   self.protected_inputs)
            audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                  self.protected_inputs)
            source_text, audit_text = source.decode("utf-8", errors="strict"), audit.decode("utf-8", errors="strict")
            require(source_text == original["source"]["raw"]
                    and audit_text == original["imported_audit"]["raw"],
                    "The selected repaired source or unchanged audit bytes changed")
            require(re.findall(r"(?m)^import (\S+)$", source_text) == row["imports"]
                    and re.findall(r"(?m)^import (\S+)$", audit_text) == [row["module"]],
                    "Exact sequential source or imported-audit dependencies differ")
            require(re.findall(r"(?m)^#print axioms (\S+)$", source_text) == row["source_print_names"]
                    and re.findall(r"(?m)^#print axioms (\S+)$", audit_text) == row["audit_axiom_endpoints"],
                    "Complete source/audit axiom queries differ")
            require(len(re.findall(r"(?m)^example(?:\s|$)", audit_text)) == row["audit_examples"]
                    and row["source_axiom_endpoints"] == row["endpoints"] == row["audit_axiom_endpoints"],
                    "Missing full imported endpoint or source axiom query")
            for statement in row["full_statements"]:
                require(source_text.count(statement["public_header"] + " := by") == 1
                        and audit_text.count(statement["full_block"]) == 1
                        and audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1
                        and audit_text.count(statement["full_call"]) == 1,
                        "Literal full caller, including zero-argument endpoint, differs")
            require(row["supplemental_statements"] == [] and row["module"] not in self.objects,
                    "No supplemental endpoint or accepted object replacement is permitted")
            self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            parent = self.context / g.safe_relative(row["context_object"]).parent
            require(parent.is_dir() and not parent.is_symlink(), "Missing safe output parent")
        initial = self.context_snapshot()
        require(set(initial) == set(s["dependency_closure"]["initial_context_paths"])
                and len(initial) == 8 and len(self.objects) == 1,
                "Wrong strict initial1-object/8-file context")
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "critical-ancestry3-foundation-validation.json", {
            "schema": "p196-critical-ancestry3-foundation-validation-v1",
            "status": "EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY",
            "foundation": f, "foundation_authority": s["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "current_carrier_record": self.carrier_record,
            "parent_context_epoch": self.parent_snapshot, "parent_object_epoch": self.parent_objects,
            "initial_context_records": initial, "retained_objects": 1, "retained_context_files": 2,
            "new_source_audit_files": 6, "other_parent_project_objects_installed": 0,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "accepted_dependency_audits": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False})
        self.export("required", "critical-ancestry3-foundation-validation.json")
        self.status = "READY_FOR_THREE_ORDERED_ANCESTRY_TRIPLES"

    def observed_compiler(self, phase):
        try:
            return self.compiler_observation(phase)
        finally:
            self.export("process", "compiler-" + phase)
            self.export("emit", "compiler-" + phase + ".json")

    def run(self):
        self.prepare()
        self.observed_compiler("before-native")
        number = 0
        for row in self.scope["targets"]:
            observations = {}
            for kind in ("compile", "replay", "audit"):
                number += 1
                name = str(number).zfill(2) + "-" + kind
                try:
                    observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")
                finally:
                    self.export("stage", name)
            require(observations["compile"] == observations["audit"],
                    "Fresh source/full imported audit axiom observations differ")
            self.accepted[row["module"]] = {
                "status": "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED",
                "source": g.source_pin(row), "object": self.objects[row["module"]],
                "endpoints": row["endpoints"], "full_statements": row["full_statements"],
                "supplemental_statements": row["supplemental_statements"],
                "full_audit_example_count": row["audit_examples"],
                "primary_explicit_arguments": row["primary_explicit_arguments"],
                "supplemental_explicit_arguments": 0,
                "source_axiom_query_count": len(row["source_axiom_endpoints"]),
                "source_axiom_query_status": row["source_axiom_query_status"],
                "source_observed_axioms": observations["compile"],
                "observed_axioms": observations["audit"], "canonical_replay_key": None,
                "ledger_written": False, "trace": None}
        self.observed_compiler("after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        require(len(self.accepted) == 3 and len(self.objects) == 4 and len(final) == 11
                and len(self.stage_records) == 9 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete exact ancestry3 native scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "Accepted Foundation source/object epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED"
        receipt = {
            "schema": "p196-critical-ancestry3-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "foundation_authority": self.scope["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "fresh_modules": self.accepted, "fresh_module_count": 3, "fresh_full_endpoint_count": 6,
            "fresh_explicit_arguments": 27, "fresh_primary_explicit_arguments": 27,
            "fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 6,
            "fresh_source_compilations": 3, "fresh_same_object_replays": 3,
            "fresh_full_imported_audits": 3, "current_stage_records": self.stage_records,
            "retained_parent_objects": 1, "retained_parent_context_files": 2,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "other_parent_project_objects_installed": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "final_context_objects": 4, "final_context_files": 11,
            "compiler_observations": self.compiler_records, "whole_current_carrier": self.carrier_record,
            "canonical_replay_key": None, "canonical_ledger_written": False,
            "canonical_ledger_entries_added": 0, "trace_synthesized": False,
            "provider_requests_by_component": 0,
            "native_group_caps": self.scope["native_group_caps"],
            "prior_native_costs": self.scope["prior_native_costs"],
            "prior_native_history": self.scope["retry_history"],
            "native_costs": self.measured_costs(),
            "claim_limit": "Only these six exact endpoints; no universal P196 conclusion."}
        g.write_json(self.evidence / "critical-ancestry3-acceptance.json", receipt)
        self.export("required", "critical-ancestry3-acceptance.json")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Acceptance original failed bounded raw export")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-critical-ancestry3-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE",
                  "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
                  "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
                  "failure": failure, "last_started_stage": self.current_stage,
                  "completed_stage_records": self.stage_records, "accepted_fresh_modules": self.accepted,
                  "present_fresh_objects": partial, "partial_object_presence_is_not_acceptance": True,
                  "completed_prefix_requires_separate_root_and_peer_admission": failure is not None,
                  "retained_prefix_native_runs": 0, "provider_requests_by_component": 0,
                  "canonical_ledger_written": False, "raw_export_errors": self.export_errors,
                  "native_group_caps": self.scope["native_group_caps"],
                  "prior_native_costs": self.scope["prior_native_costs"],
                  "prior_native_history": self.scope["retry_history"],
                  "native_costs": self.measured_costs()}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("required", "attempt-result.json")
        summary = self.raw_exporter.collect_existing()
        g.write_json(self.evidence / "raw-export-summary.json", summary)
        print("CRITICAL_ANCESTRY3_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 67,
                    "Successful native original export is not complete67")


def main():
    require(len(sys.argv) == 2, "Usage: critical_ancestry3.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(binding_raw, "Root-bound exact Foundation copy/current execution")
    check_binding(binding, spec)
    gate, failure = None, None
    try:
        gate = Actual196Ancestry3(spec, spec_raw, binding, binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("CRITICAL_ANCESTRY3_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
