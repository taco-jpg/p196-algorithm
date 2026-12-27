#!/usr/bin/env python3
"""Inactive long-nine closure; one copied Foundation, five fresh context modules and six fresh targets."""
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
SPEC = {"bytes":180482,"sha256":"42542ce15b0051e24e2addaef54f0d4b2388185d76f68a0ed7952cd113772f77","git_blob":"b120f15bda6d9932810b464267798d1a4153037b"}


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

g = local_module("p196_long_nine_complete_closure_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_long_nine_complete_closure_exporter", "helpers/export_stage_bytes.py", EXPORTER)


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


COUNTS = {"fresh_modules":11,"new_full_endpoints":30,"explicit_arguments":193,"source_compiles":11,"same_object_replays":11,"full_audit_files":11,"native_stages":33,"retained_parent_objects":1,"retained_parent_context_files":2,"new_fixed_source_audit_files":22,"initial_context_objects":1,"initial_context_files":24,"final_context_objects":12,"final_context_files":35,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":193,"supplemental_explicit_arguments":0,"full_audit_examples":30,"fresh_context_modules":5,"fresh_context_endpoints":17,"fresh_context_arguments":106,"fresh_target_modules":6,"fresh_target_endpoints":13,"fresh_target_arguments":87,"semantic_modules_including_foundation":12}


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed strict Foundation long-nine complete closure scope")
    require(spec["schema"] == "p196-long-nine-complete-closure-strict-foundation-spec-v1"
            and spec["infrastructure"] == [], "Wrong strict long-nine complete closure scope")
    require([r["module"] for r in spec["targets"]] == [
        "P196.Direct196Nongrowth.Scalar",
        "P196.Direct196Nongrowth.Profiles",
        "P196.Direct196Nongrowth.Double",
        "P196.Direct196Nongrowth.DoubleProfiles",
        "P196.Direct196Nongrowth.Actual",
        "P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix",
        "P196.Direct196Nongrowth.GroupThreeUNineFuture",
        "P196.Direct196Nongrowth.GroupThreeBackZeroFuture",
        "P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture",
        "P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture",
        "P196.Direct196Nongrowth.GroupThreeLongNineExclusion"],
        "Changed five-context then six-target long-nine dependency order")
    require([[x["explicit_arguments"] for x in r["full_statements"]]
             for r in spec["targets"]] == [[6,3,7,6,6,7],[6,6,7],[10,4,2],[6],[7,7,8,8],[5,6,5,6],[5,7],[5,6],[7],[8],[5,7,15]]
            and [r["audit_example_arities"] for r in spec["targets"]] == [[6,3,7,6,6,7],[6,6,7],[10,4,2],[6],[7,7,8,8],[5,6,5,6],[5,7],[5,6],[7],[8],[5,7,15]]
            and [r["supplemental_statements"] for r in spec["targets"]] == [[],[],[],[],[],[],[],[],[],[],[]],
            "Changed thirty complete full callers")
    require(spec["counts"] == COUNTS, "Changed strict1/2 ->1/24 ->12/35 scope")
    foundation = spec["foundation"]
    require(foundation["module"] == "P196.Foundations.LychrelDigitSums"
            and pin(foundation["source"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and pin(foundation["object"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation_context"] == {
                foundation["context_source"]: foundation["source"],
                foundation["context_object"]: foundation["object"]},
            "Changed exact accepted Foundation source/object pair")
    require(spec["source_control"]["handoff_record"]["git_blob"] ==
            "700a085129901427f53922e5fda1ae65fe6168e5"
            and spec["source_control"]["no_whole25_or31_context_restoration"] is True,
            "Wrong reviewed handoff or old-context policy")
    require(spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["prior_native_costs"] == {"attempts": 0, "wall_seconds": 0, "cpu_seconds": 0}
            and spec["limits"]["overall_wall_seconds"] == 1800
            and spec["limits"]["overall_cpu_seconds"] == 1800
            and spec["limits"]["virtual_memory_bytes"] == 8589934592
            and spec["limits"]["one_cpu"] is True and spec["limits"]["threads"] == 1
            and spec["limits"]["default_stack_unchanged"] is True,
            "Changed finite resource envelope")
    require(spec["exporter_limits"]["raw_export_max_files"] == 211
            and spec["exporter_limits"]["raw_export_chunk_bytes"] == 32768
            and spec["output_contract"]["success_raw_members"] == 211,
            "Changed bounded211 original export contract")
    require(spec["future_current_execution"] is None and spec["future_carrier_authority"] is None
            and spec["future_foundation_copy"] is None and spec["future_current_context_authority"] is None,
            "Fixed source invents future execution or context authority")
    return spec, raw


def check_binding(binding, spec):
    require(binding["schema"] == "p196-long-nine-complete-closure-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_LONG_NINE_CLOSURE"
            and binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_SIX_TARGETS",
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
            and binding["current_native_prior_attempts"] == 0,
            "No provider or accepted-dependency native work is permitted")


class LongNineCompleteClosure(g.StandaloneGate):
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
        wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))
        cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))
        require(wall > 0, "Long-nine complete closure cumulative wall budget exhausted")
        require(cpu >= 1, "Long-nine complete closure cumulative CPU budget exhausted")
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
        return {"prior_wall_seconds": 0, "prior_cpu_seconds": 0,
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
        handoff = authorities["authority/long-nine-handoff.original.json"]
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
        require(handoff["schema"] == "p196-long-nine-complete-native-handoff-v1"
                and handoff["status"] == "SOURCE_ONLY_UNCOMPILED"
                and handoff["scope"]["target_modules"] == 6
                and handoff["scope"]["target_full_endpoints"] == 13
                and handoff["scope"]["target_explicit_arguments"] == 87
                and handoff["scope"]["preexisting_context_modules"] == 5
                and handoff["scope"]["preexisting_context_endpoints"] == 17
                and handoff["scope"]["preexisting_context_arguments"] == 106
                and handoff["scope"]["semantic_module_closure"] == 12,
                "Changed exact source-only long-nine handoff")
        original_rows = handoff["preexisting_context"] + handoff["modules"]
        originals = {r["module"]: r for r in original_rows}
        require(len(originals) == len(original_rows) == 11
                and set(originals) == {r["module"] for r in s["targets"]}
                and [r["module"] for r in handoff["preexisting_context"]] ==
                    [r["module"] for r in original_rows[:5]]
                and {r["module"] for r in handoff["preexisting_context"]} ==
                    set(s["dependency_closure"]["new_context_modules"])
                and [r["module"] for r in handoff["modules"]] ==
                    s["dependency_closure"]["new_target_modules"],
                "Missing or conflated context/target source rows")
        amendment = authorities["authority/long-nine-audit-call-amendment.json"]
        require(amendment["schema"] == "p196-long-nine-one-audit-full-explicit-call-amendment-v1"
                and amendment["module"] == "P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture"
                and amendment["unchanged_public_statement"] is True
                and amendment["unchanged_source_body"] is True
                and amendment["mathematical_claim_change"] is False,
                "Unreviewed mathematical or audit amendment")
        changed = originals[amendment["module"]]
        old_audit, new_audit = amendment["original_audit"]["body"], amendment["selected_audit"]["body"]
        suffix = " f L hf hL hp h4 hFBack6 hABack7"
        call = "@P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture.f_back_one_a_back_zero_future"
        require(changed["source"]["raw"] == amendment["theorem_source"]["body"]
                and changed["imported_audit"]["raw"] == old_audit
                and old_audit.count(call) == 1
                and new_audit == old_audit.replace(call, call + suffix)
                and g.byte_identity(old_audit.encode("utf-8")) == pin(amendment["original_audit"]["record"])
                and g.byte_identity(new_audit.encode("utf-8")) == pin(amendment["selected_audit"]["record"])
                and pin(amendment["original_audit"]["record"])["git_blob"] ==
                    "92c8ab1356b6df69f62d01e7393f611baca74b0b"
                and pin(amendment["selected_audit"]["record"])["git_blob"] ==
                    "d912c669eca24436d93a7b903ccf5e9883856a1b",
                "Audit repair is not the sole exact eight-argument suffix")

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
        require(copy["schema"] == "p196-long-nine-complete-closure-foundation-copy-v1"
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
                and copy["native_processes_by_reader"] == 0,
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
        for row in s["targets"]:
            original = originals[row["module"]]
            expected_audit = (new_audit if row["module"] == amendment["module"]
                              else original["imported_audit"]["raw"])
            source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                                   self.protected_inputs)
            audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                  self.protected_inputs)
            source_text, audit_text = source.decode("utf-8", errors="strict"), audit.decode("utf-8", errors="strict")
            require(source_text == original["source"]["raw"]
                    and audit_text == expected_audit,
                    "The original reviewed mathematical source/audit bytes changed")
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
                        "Literal complete public caller or imported application differs")
            require(row["supplemental_statements"] == [] and row["module"] not in self.objects,
                    "No supplemental endpoint or accepted object replacement is permitted")
            self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            parent = self.context / g.safe_relative(row["context_object"]).parent
            require(parent.is_dir() and not parent.is_symlink(), "Missing safe output parent")
        initial = self.context_snapshot()
        require(set(initial) == set(s["dependency_closure"]["initial_context_paths"])
                and len(initial) == 24 and len(self.objects) == 1,
                "Wrong strict initial1-object/24-file context")
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "long-nine-foundation-validation.json", {
            "schema": "p196-long-nine-foundation-validation-v1",
            "status": "EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY",
            "foundation": f, "foundation_authority": s["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "current_carrier_record": self.carrier_record,
            "parent_context_epoch": self.parent_snapshot, "parent_object_epoch": self.parent_objects,
            "initial_context_records": initial, "retained_objects": 1, "retained_context_files": 2,
            "new_source_audit_files": 22,
            "fresh_context_modules": 5, "fresh_target_modules": 6, "other_parent_project_objects_installed": 0,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "accepted_dependency_audits": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False})
        self.export("required", "long-nine-foundation-validation.json")
        self.status = "READY_FOR_ELEVEN_ORDERED_LONG_NINE_TRIPLES"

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
                "closure_role": row["closure_role"],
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
        require(len(self.accepted) == 11 and len(self.objects) == 12 and len(final) == 35
                and len(self.stage_records) == 33 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete exact long-nine complete closure native scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "Accepted Foundation source/object epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "LONG_NINE_ELEVEN_MODULES_THIRTY_FULL_ENDPOINTS193_ACCEPTED"
        receipt = {
            "schema": "p196-long-nine-complete-closure-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "foundation_authority": self.scope["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "fresh_modules": self.accepted, "fresh_module_count": 11, "fresh_full_endpoint_count": 30,
            "fresh_explicit_arguments": 193, "fresh_primary_explicit_arguments": 193,
            "fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 30,
            "fresh_source_compilations": 11, "fresh_same_object_replays": 11,
            "fresh_full_imported_audits": 11,
            "fresh_context_modules": {m: self.accepted[m] for m in self.scope["dependency_closure"]["new_context_modules"]},
            "fresh_target_modules": {m: self.accepted[m] for m in self.scope["dependency_closure"]["new_target_modules"]},
            "context_module_count": 5, "context_full_endpoint_count": 17, "context_explicit_arguments": 106,
            "target_module_count": 6, "target_full_endpoint_count": 13, "target_explicit_arguments": 87, "current_stage_records": self.stage_records,
            "retained_parent_objects": 1, "retained_parent_context_files": 2,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "other_parent_project_objects_installed": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "final_context_objects": 12, "final_context_files": 35,
            "compiler_observations": self.compiler_records, "whole_current_carrier": self.carrier_record,
            "canonical_replay_key": None, "canonical_ledger_written": False,
            "canonical_ledger_entries_added": 0, "trace_synthesized": False,
            "provider_requests_by_component": 0,
            "native_group_caps": self.scope["native_group_caps"],
            "prior_native_costs": self.scope["prior_native_costs"],
            "native_costs": self.measured_costs(),
            "claim_limit": "Only thirty exact context/target endpoints, including conditional actual long-nine exclusion; no universal P196 or occurrence conclusion."}
        g.write_json(self.evidence / "long-nine-complete-closure-acceptance.json", receipt)
        self.export("required", "long-nine-complete-closure-acceptance.json")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Acceptance original failed bounded raw export")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-long-nine-complete-closure-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_LONG_NINE_CLOSURE_ACCEPTANCE",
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
                  "native_costs": self.measured_costs()}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("required", "attempt-result.json")
        summary = self.raw_exporter.collect_existing()
        g.write_json(self.evidence / "raw-export-summary.json", summary)
        print("LONG_NINE_COMPLETE_CLOSURE_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 211,
                    "Successful native original export is not complete211")


def main():
    require(len(sys.argv) == 2, "Usage: long_nine_complete_closure.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(binding_raw, "Root-bound exact Foundation copy/current execution")
    check_binding(binding, spec)
    gate, failure = None, None
    try:
        gate = LongNineCompleteClosure(spec, spec_raw, binding, binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("LONG_NINE_COMPLETE_CLOSURE_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
