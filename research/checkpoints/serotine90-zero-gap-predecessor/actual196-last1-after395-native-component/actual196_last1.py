#!/usr/bin/env python3
"""Restore admitted395 context and run only the repaired actual196 full5 wrapper."""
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
SPEC = {"bytes":49376,"sha256":"51817e573b1776dde2ef67752ff66b17af363d24ed28471c49140488b8dc5dfd","git_blob":"63e313bab947d0d8f40047ca36205fc5c691e192"}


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

g = local_module("p196_actual196_last1_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_actual196_last1_exporter", "helpers/export_stage_bytes.py", EXPORTER)
p395 = local_module("p196_accepted395_parent", "helpers/accepted395_parent.py", {"bytes":20102,"sha256":"aef4ec7b7439659ce44a5bb5edb3fce516e006b3317ae985c77f63a3a697f806","git_blob":"aaa5b55c042b19f8e49ade8067be4a8bc29e91fd"})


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


COUNTS = {"fresh_modules":1,"new_full_endpoints":1,"explicit_arguments":5,"source_compiles":1,"same_object_replays":1,"full_audit_files":1,"native_stages":3,"retained_parent_objects":3,"retained_parent_context_files":8,"new_fixed_source_audit_files":2,"initial_context_objects":3,"initial_context_files":10,"final_context_objects":4,"final_context_files":11,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":5,"supplemental_explicit_arguments":0,"full_audit_examples":1}
BINDING_KEYS = ["schema","state","supplier_mode","controller_record","scope_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","host_input_validation_record","root_parent_admission_record","independent_parent_review_record","provider_requests_by_component","accepted_dependency_native_runs","current_native_prior_attempts"]


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed actual196 last1 scope")
    require(spec["schema"] == "p196-actual196-last1-after395-spec-v1"
            and spec["status"] == "INACTIVE_SOURCE_ONLY_ACCEPTED395_AND_REPAIRED_LAST1_BOUND"
            and spec["infrastructure"] == [], "Wrong fixed last1 source scope")
    require([row["module"] for row in spec["targets"]] ==
            ["P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"]
            and [[item["explicit_arguments"] for item in row["full_statements"]]
                 for row in spec["targets"]] == [[5]]
            and [row["audit_example_arities"] for row in spec["targets"]] == [[5]]
            and [row["supplemental_statements"] for row in spec["targets"]] == [[]],
            "Only the complete actual196 full5 wrapper may be built")
    require(spec["counts"] == COUNTS, "Changed strict3/8 ->3/10 ->4/11 scope")
    target = spec["targets"][0]
    require(pin(target["source"])["git_blob"] == "4dc4fec98b0b7776a426afaec55d3047883ed44a"
            and pin(target["audit"])["git_blob"] == "7bce6088a565365d6685945c2973455cf070bc16"
            and target["source_native_acceptance"] is None
            and target["prior_native_attempts"] == 0
            and target["selected_source_native_attempts"] == 0,
            "Repaired selected source/audit or its uncompiled status differs")
    foundation = spec["foundation"]
    require(foundation["module"] == "P196.Foundations.LychrelDigitSums"
            and pin(foundation["source"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and pin(foundation["object"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation_context"] == {
                foundation["context_source"]: foundation["source"],
                foundation["context_object"]: foundation["object"]},
            "Changed exact accepted Foundation source/object pair")
    control = spec["source_control"]
    require(control["source_handoff_record"]["git_blob"] == "59c3f2e910195facf5fb408c8934f1b0742644a7"
            and control["repair_record"]["git_blob"] == "219ce19725dc48511f71bd3e6fd55d3e5cba75a6"
            and control["repair_source_review"]["git_blob"] == "7beb0d80e093f395d9afd6bb29a565a4159e3e1e"
            and control["public_statement_changes"] == 0 and control["audit_changes"] == 0
            and control["source_changes_from_selected_repaired_handoff"] == 0
            and control["selected_source_native_attempts"] == [0]
            and control["logical_module_prior_attempts"] == [1],
            "Changed repaired source authority or logical-versus-selected attempt history")
    require(spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["prior_native_costs"] == {"attempts": 4, "wall_seconds": 231, "cpu_seconds": 157}
            and spec["limits"]["overall_wall_seconds"] == 1800
            and spec["limits"]["overall_cpu_seconds"] == 1800
            and spec["limits"]["virtual_memory_bytes"] == 8589934592
            and spec["limits"]["one_cpu"] is True and spec["limits"]["threads"] == 1
            and spec["limits"]["default_stack_unchanged"] is True
            and spec["full28_native_costs_included"] is False,
            "Changed ancestry finite resource envelope or mixed full28 costs")
    require(spec["exporter_limits"]["raw_export_max_files"] == 31
            and spec["exporter_limits"]["raw_export_chunk_bytes"] == 32768
            and spec["output_contract"]["success_raw_members"] == 31
            and spec["output_contract"]["native_stage_prefixes"] == ["01-compile", "02-replay", "03-audit"],
            "Changed bounded31 original export contract")
    require(spec["future_current_execution"] is None and spec["future_carrier_authority"] is None
            and spec["future_direct_input_validation"] is None, "Fixed source invents future execution")
    parent = spec["parent395"]
    require(parent["state"] == "ROOT_AND_PEER_ADMITTED_ACCEPTED395_THREE_OBJECTS_EIGHT_FILES"
            and parent["execution"]["terminal_outcome"] == "FAILURE"
            and len(parent["accepted_context"]) == 8
            and sum(path.endswith(".olean") for path in parent["accepted_context"]) == 3
            and len(spec["direct_input_paths"]) == 13
            and parent["future_physical_carrier_equality_to_historical395"] is False,
            "Accepted395 authority or distinct future physical-carrier contract differs")
    for key in ("root_adoption_record", "root_prefix_record", "independent_review_record", "original_stage03_record"):
        valid_pin(parent[key], "fixed395 " + key)
    return spec, raw


def check_binding(binding, spec):
    require(set(binding) == set(BINDING_KEYS), "Unexpected last1 binding fields")
    require(binding["schema"] == "p196-actual196-last1-after395-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_AUTHENTICATED_ACCEPTED395_FOR_ACTUAL196_LAST_ONE"
            and binding["supplier_mode"] == "RESTORE_THREE_ACCEPTED395_OBJECTS_BUILD_ACTUAL196_ONLY",
            "Inactive: accepted395 copy, runtime and current execution must be bound")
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
    valid_pin(binding.get("host_input_validation_record"), "current accepted395 input receipt")
    require(valid_pin(binding["root_parent_admission_record"], "Root395 adoption") ==
                pin(spec["parent395"]["root_adoption_record"])
            and valid_pin(binding["independent_parent_review_record"], "peer395 authority") ==
                pin(spec["parent395"]["independent_review_record"]), "Wrong parent authority")
    # The current physical carrier is bound by the current host;395 is fixed mathematical provenance only.
    for key in ("input_root", "runtime_root", "whole_current_carrier_custody"):
        require(isinstance(binding.get(key), str) and Path(binding[key]).is_absolute(),
                "Unbound absolute local " + key)
    require(binding["provider_requests_by_component"] == 0
            and binding["accepted_dependency_native_runs"] == 0
            and binding["current_native_prior_attempts"] == 4,
            "No provider or accepted-dependency native work is permitted")


class Actual196LastOne(g.StandaloneGate):
    def __init__(self, spec, spec_raw, binding, binding_raw):
        check_binding(binding, spec)
        g.WORK_NAME = spec["paths"]["work_directory"]
        super().__init__(spec, spec_raw, binding, binding_raw)
        self.raw_exporter = x.RawStageExporter(g, self.evidence, spec["exporter_limits"])
        self.export_errors = []
        self.parent_snapshot, self.parent_objects = {}, {}
        self.parent_validation_record = None
        self.original_parent_context = {}
        self.status = "AUTHENTICATING_ADMITTED395_THREE_OBJECT_CONTEXT"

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
        require(self.inputs.is_relative_to(self.tmp) and self.runtime.is_relative_to(self.tmp),
                "Direct input and exact runtime must be under RUNNER_TEMP")
        carrier = Path(b["whole_current_carrier_custody"])
        require(carrier.is_relative_to(self.tmp) and not carrier.is_relative_to(self.work)
                and not carrier.is_relative_to(self.runtime) and not carrier.is_relative_to(self.inputs),
                "Whole current custody must remain outside native work/input/runtime")
        self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)), carrier.name)
        self.carrier_record = g.file_record(self.carrier_path, s["limits"]["carrier_max_bytes"])
        g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current physical carrier")
        self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)
        g.write_new(self.evidence / "runtime-manifest.original.json", runtime_raw, True)
        authority_raw = {}
        for row in s["authority_files"]:
            raw = g.read_pinned(HERE, row["path"], row["record"], row["record"]["bytes"],
                               self.protected_inputs)
            authority_raw[row["path"]] = raw
            g.write_new(self.evidence / "source-authority" / row["path"], raw, True)
        handoff = g.load_json(authority_raw["authority/actual196-last1-handoff.original.json"],
                              "fixed repaired actual196 last1 handoff")
        repair = g.load_json(authority_raw["authority/actual196-wrapper-repair.original.json"],
                             "complete original actual196 wrapper repair")
        source_peer = g.load_json(authority_raw["authority/actual196-wrapper-repair-peer.original.json"],
                                  "narrow independent wrapper source review")
        require(handoff["schema"] == "p196-root179-actual196-last1-after395-handoff-v1"
                and handoff["status"] == "ONE_REPAIRED_FULL5_ENDPOINT_SELECTED_UNCOMPILED"
                and handoff["targets"] == s["targets"]
                and handoff["prior_native_costs"] == s["prior_native_costs"]
                and handoff["native_group_caps"] == s["native_group_caps"]
                and p395.project(handoff["accepted_context"]) == p395.project(s["parent395"]["accepted_context"])
                and pin(handoff["accepted395_authority"]["record"]) == pin(s["parent395"]["root_adoption_record"])
                and pin(handoff["original_stage03"]["record"]) == pin(s["parent395"]["original_stage03_record"])
                and handoff["counts"]["expected_native_originals"] == 31
                and handoff["dependency_native_runs"] == 0
                and handoff["full28_native_costs_included"] is False
                and handoff["current_carrier"] is None and handoff["current_execution"] is None,
                "The complete repaired handoff or fixed accepted-context boundary differs")
        require(repair["public_statement_changed"] is False and repair["imports_changed"] is False
                and repair["options_changed"] is False and repair["full_audit_changed"] is False
                and repair["native_compiles"] == 0
                and pin(repair["after"]["record"]) == pin(s["targets"][0]["source"])
                and pin(repair["before"]["record"]) == pin(s["parent395"]["failed_wrapper_source"])
                and source_peer["status"] == "PASS_SOURCE_ONLY_139"
                and pin(source_peer["selected"]["wrapper"]) == pin(s["targets"][0]["source"])
                and pin(source_peer["selected"]["audit"]) == pin(s["targets"][0]["audit"]),
                "Changed source-only repair or narrow independent source authority")
        parent_receipt = p395.authenticate_parent395(self, g)
        for helper in s["helpers"]:
            g.read_pinned(HERE, helper["path"], helper["record"], helper["record"]["bytes"],
                          self.protected_inputs)
        g.read_pinned(HERE, "scope.json", SPEC, SPEC["bytes"], self.protected_inputs)
        g.read_pinned(HERE, s["paths"]["controller"], b["controller_record"],
                      b["controller_record"]["bytes"], self.protected_inputs)
        for row in s["targets"]:
            source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                                   self.protected_inputs)
            audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                  self.protected_inputs)
            source_text, audit_text = source.decode("utf-8", errors="strict"), audit.decode("utf-8", errors="strict")
            require(source_text == handoff["source"]["body"] == repair["after"]["body"]
                    and audit_text == handoff["audit"]["body"]
                    and not re.search(r"\b(?:sorry|admit)\b", source_text + "\n" + audit_text)
                    and not re.search(r"(?m)^\s*(?:axiom|unsafe)\b", source_text + "\n" + audit_text),
                    "The literal repaired source/audit changed or contains a forbidden proof escape")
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
                        "Literal complete actual196 full5 caller differs")
            require(row["supplemental_statements"] == [] and row["module"] not in self.objects,
                    "No supplemental endpoint or accepted object replacement is permitted")
            self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            parent = self.context / g.safe_relative(row["context_object"]).parent
            require(parent.is_dir() and not parent.is_symlink(), "Missing safe output parent")
        initial = self.context_snapshot()
        require(set(initial) == set(s["dependency_closure"]["initial_context_paths"])
                and len(initial) == 10 and len(self.objects) == 3,
                "Wrong strict initial3-object/10-file context")
        self.protected_unchanged(full=True)
        self.remaining()
        parent_receipt.update({"initial_context_records": initial, "new_source_audit_files": 2,
                               "current_carrier_record": self.carrier_record})
        g.write_json(self.evidence / "accepted395-parent-validation.json", parent_receipt)
        self.export("required", "accepted395-parent-validation.json")
        self.status = "READY_FOR_ACTUAL196_LAST_ONE_TRIPLE"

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
        require(len(self.accepted) == 1 and len(self.objects) == 4 and len(final) == 11
                and len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete exact actual196 last1 native scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "Accepted three-object/eight-file parent epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED"
        receipt = {
            "schema": "p196-actual196-last1-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "foundation_authority": self.scope["foundation_authority"],
            "current_input_validation_record": self.parent_validation_record,
            "fresh_modules": self.accepted, "fresh_module_count": 1, "fresh_full_endpoint_count": 1,
            "fresh_explicit_arguments": 5, "fresh_primary_explicit_arguments": 5,
            "fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 1,
            "fresh_source_compilations": 1, "fresh_same_object_replays": 1,
            "fresh_full_imported_audits": 1, "current_stage_records": self.stage_records,
            "retained_parent_objects": 3, "retained_parent_context_files": 8,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "other_parent_project_objects_installed": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "original395_stage03_context": self.original_parent_context,
            "accepted395_authority": self.scope["parent395"],
            "final_context_objects": 4, "final_context_files": 11,
            "compiler_observations": self.compiler_records, "whole_current_carrier": self.carrier_record,
            "canonical_replay_key": None, "canonical_ledger_written": False,
            "canonical_ledger_entries_added": 0, "trace_synthesized": False,
            "provider_requests_by_component": 0,
            "native_group_caps": self.scope["native_group_caps"],
            "prior_native_costs": self.scope["prior_native_costs"],
            "prior_native_history": self.scope["retry_history"],
            "current_retry_native_history": self.scope["retry_history385"],
            "continuation391_native_history": self.scope["retry_history391"],
            "continuation395_native_history": self.scope["retry_history395"],
            "logical_module_prior_attempts": self.scope["source_control"]["logical_module_prior_attempts"],
            "selected_source_native_attempts": self.scope["source_control"]["selected_source_native_attempts"],
            "full28_native_costs_included": False,
            "native_costs": self.measured_costs(),
            "claim_limit": "Only the repaired actual196 full5 endpoint; all three admitted project objects are retained without compile, replay or audit rerun."}
        g.write_json(self.evidence / "actual196-last1-acceptance.json", receipt)
        self.export("required", "actual196-last1-acceptance.json")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Acceptance original failed bounded raw export")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-actual196-last1-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_ACTUAL196_LAST1_ACCEPTANCE",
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
                  "current_retry_native_history": self.scope["retry_history385"],
            "continuation391_native_history": self.scope["retry_history391"],
            "continuation395_native_history": self.scope["retry_history395"],
            "logical_module_prior_attempts": self.scope["source_control"]["logical_module_prior_attempts"],
            "selected_source_native_attempts": self.scope["source_control"]["selected_source_native_attempts"],
            "full28_native_costs_included": False,
                  "native_costs": self.measured_costs()}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("required", "attempt-result.json")
        summary = self.raw_exporter.collect_existing()
        g.write_json(self.evidence / "raw-export-summary.json", summary)
        print( "ACTUAL196_LAST1_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 31,
                    "Successful native original export is not complete31")


def main():
    require(len(sys.argv) == 2, "Usage: actual196_last1.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(binding_raw, "Root-bound accepted395 context and future current execution")
    check_binding(binding, spec)
    gate, failure = None, None
    try:
        gate = Actual196LastOne(spec, spec_raw, binding, binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print( "ACTUAL196_LAST1_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
