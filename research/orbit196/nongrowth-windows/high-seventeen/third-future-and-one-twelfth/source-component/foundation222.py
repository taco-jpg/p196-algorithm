#!/usr/bin/env python3
"""Inactive Foundation222; one copied Foundation and two exact fresh triples."""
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
SPEC = {"bytes":117245,"sha256":"3e5510118093c1decd0ae4b69585dbd611f64c3a7632a3ac4e8b54352bd078e2","git_blob":"bf0975316d0cfc0959c9e832cc52e64a631d9669"}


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

g = local_module("p196_foundation222_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_foundation222_exporter", "helpers/export_stage_bytes.py", EXPORTER)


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


COUNTS = {"fresh_modules":2,"new_full_endpoints":9,"explicit_arguments":222,"source_compiles":2,"same_object_replays":2,"full_audit_files":2,"native_stages":6,"retained_parent_objects":1,"retained_parent_context_files":2,"new_fixed_source_audit_files":4,"initial_context_objects":1,"initial_context_files":6,"final_context_objects":3,"final_context_files":8,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":222,"supplemental_explicit_arguments":0,"full_audit_examples":9}


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed Foundation222 scope")
    require(spec["schema"] == "p196-foundation222-strict-foundation-spec-v1"
            and spec["status"] == "INACTIVE_SOURCE_ONLY_EXACT_222_PENDING_NATIVE"
            and spec["infrastructure"] == [], "Wrong strict Foundation222 scope")
    require([r["module"] for r in spec["targets"]] == [
                "P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts",
                "P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched"],
            "Changed exact two-module Foundation222 order")
    arities = [[32, 15, 19, 29, 30, 20, 20], [29, 28]]
    require([[item["explicit_arguments"] for item in row["full_statements"]]
             for row in spec["targets"]] == arities
            and [row["audit_example_arities"] for row in spec["targets"]] == arities
            and [row["supplemental_statements"] for row in spec["targets"]] == [[], []]
            and all(row["imports"] == ["P196.Foundations.LychrelDigitSums"]
                    and row["prior_native_attempts"] == 0
                    and row["source_native_acceptance"] is None for row in spec["targets"]),
            "Changed nine complete callers or Foundation-only dependency boundary")
    require([len(row["source_axiom_endpoints"]) for row in spec["targets"]] == [7, 2]
            and all(row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED"
                    and row["source_axiom_endpoints"] == row["endpoints"] ==
                        row["audit_axiom_endpoints"] for row in spec["targets"]),
            "All nine selected endpoints require source and imported-audit observations")
    require(spec["counts"] == COUNTS, "Changed strict1/2 ->1/6 ->3/8 scope")
    foundation = spec["foundation"]
    require(foundation["module"] == "P196.Foundations.LychrelDigitSums"
            and pin(foundation["source"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and pin(foundation["object"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation_context"] == {
                foundation["context_source"]: foundation["source"],
                foundation["context_object"]: foundation["object"]},
            "Changed accepted Foundation source/object pair")
    control = spec["source_control"]
    require(control["handoff_record"]["git_blob"] == "7dd6d64787eaf1dd2145ed4c94cbb958a04af35d"
            and control["prior_proposal_record"]["git_blob"] == "47ec39aed815a8d6f8610181647a704a7d9c2605"
            and control["target_metadata_record"]["git_blob"] == "738b820bcb545e2f6381e4a36cf151edae93c09b"
            and control["independent_reproduction_record"]["git_blob"] ==
                "c79193d7aaa5681b74a0cbef9e34150d2c6cf479"
            and control["independent_report_record"]["git_blob"] ==
                "8dac9234f4e07b879d17157b1737b3a631646503"
            and control["all_candidate_source_review_complete"] is True
            and control["no_whole25_or31_context_restoration"] is True
            and control["historical_compact_reference_only"] is True
            and control["source_query_tokens_separate_from_qualified_observed_names"] is True
            and control["all_selected_public_endpoints_queried_in_source_and_imported_audit"] is True
            and control["selected177_unchanged"] is True and control["disjoint77_excluded"] is True,
            "Changed authoritative source packet or exact scope boundary")
    require(spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["prior_native_costs"] == {"attempts": 0, "wall_seconds": 0, "cpu_seconds": 0}
            and spec["limits"]["overall_wall_seconds"] == 1800
            and spec["limits"]["overall_cpu_seconds"] == 1800
            and spec["limits"]["virtual_memory_bytes"] == 8589934592
            and spec["limits"]["one_cpu"] is True and spec["limits"]["threads"] == 1
            and spec["limits"]["default_stack_unchanged"] is True,
            "Changed finite resource envelope")
    require(spec["exporter_limits"]["raw_export_max_files"] == 49
            and spec["exporter_limits"]["raw_export_chunk_bytes"] == 32768
            and spec["output_contract"]["success_raw_members"] == 49
            and spec["output_contract"]["native_stage_prefixes"] == [
                str(3 * module_index + phase_index + 1).zfill(2) + "-" + phase
                for module_index in range(2)
                for phase_index, phase in enumerate(("compile", "replay", "audit"))],
            "Changed bounded49 original export contract")
    require(spec["exact_runtime_zip_record"] == {
                "bytes": 563141676,
                "sha256": "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
                "git_blob": "8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"}
            and spec["foundation_copy_contract"]["schema"] == "p196-foundation222-foundation-copy-v1",
            "Changed direct runtime or Foundation copy contract")
    require(spec["future_current_execution"] is None and spec["future_carrier_authority"] is None
            and spec["future_foundation_copy"] is None, "Fixed source invents future execution")
    return spec, raw


def validate_source_handoff(spec, handoff, metadata, original_metadata,
                            author_reproduction, peer_reproduction, peer_report):
    require(handoff["schema"] == "p196-next-foundation222-source-reviewed-v1"
            and handoff["status"] == "INDEPENDENT_SOURCE_REVIEW_CLOSED_RESERVED_AFTER177_NOT_ACTIVATED"
            and handoff["all_candidate_source_review_complete"] is True
            and handoff["scope"] == {
                "fresh_modules": 2, "public_endpoints": 9, "explicit_arguments": 222,
                "strict_stages": 6, "order": [row["module"] for row in spec["targets"]],
                "accepted_dependencies_recompile": 0}
            and [m["module"] for m in handoff["modules"]] ==
                [row["module"] for row in spec["targets"]]
            and all(value is None for value in handoff["native_bindings"].values()),
            "Changed authoritative two-module222 source packet")
    require(handoff["context"] == [{
                "module": spec["foundation"]["module"],
                "selected_source": pin(spec["foundation"]["source"])["git_blob"],
                "accepted_object": pin(spec["foundation"]["object"])["git_blob"],
                "copy_authority": spec["foundation_authority"]["record"]["git_blob"]}],
            "Source handoff has a different accepted Foundation")
    require(metadata["schema"] == "p196-foundation222-exact-target-selection-v1"
            and metadata["status"] == "SOURCE_ONLY_NATIVE_UNRUN"
            and pin(metadata["source_packet"]) == pin(spec["source_control"]["handoff_record"])
            and pin(metadata["prior_proposal"]) == pin(spec["source_control"]["prior_proposal_record"])
            and metadata["counts"] == {
                "fresh_modules": 2, "full_endpoints": 9, "explicit_arguments": 222,
                "source_compiles": 2, "same_object_replays": 2, "full_audits": 2, "native_stages": 6}
            and metadata["current_execution"] is None and metadata["current_carrier"] is None
            and metadata["current_runtime_materialization"] is None
            and metadata["current_foundation_copy"] is None and metadata["current_native_acceptance"] is None
            and metadata["accepted_source_recompilations"] == 0
            and metadata["mathematical_source_changes"] == 0 and metadata["audit_changes"] == 0
            and metadata["source_review_reruns"] == 0 and metadata["source_review_complete"] is True
            and metadata["source_review_references"] == handoff["reviews"] ==
                spec["source_control"]["source_review_references"]
            and len(metadata["targets"]) == len(original_metadata) == 2,
            "Changed complete selected targets or preserved review references")
    require(author_reproduction["schema"] == "p196-high17-one-exclusion-reproduction-v1"
            and author_reproduction["status"] == "SOURCE_ONLY_UNCOMPILED"
            and author_reproduction["native"] == 0
            and peer_reproduction["schema"] == "p196-independent-high17-one-branch-reproduction-v1"
            and peer_reproduction["status"] == "PASS_SOURCE_ONLY_UNCOMPILED"
            and peer_reproduction["checks"] == 1180 and peer_reproduction["findings"] == 22
            and peer_reproduction["native"] == 0
            and peer_report["schema"] == "p196-independent-high17-one-branch-v1"
            and peer_report["status"] == "PASS_SOURCE_ONLY_UNCOMPILED"
            and peer_report["check_count"] == 1180 and peer_report["finding_count"] == 22
            and peer_report["performed"]["native"] == 0,
            "Missing exact closed one-arm source review; historical author pending annotation is not current")
    for row, author_role, peer_role, report_role in zip(
            spec["targets"], ("forward165", "older57"),
            ("foundation_forward", "matched"), ("forward", "matched")):
        require(pin(author_reproduction["current_sources"][author_role]) == pin(row["source"])
                and pin(peer_reproduction["current"][peer_role]["source"]) == pin(row["source"])
                and pin(peer_reproduction["current"][peer_role]["audit"]) == pin(row["audit"])
                and pin(peer_report["current"][report_role]["source"]) == pin(row["source"])
                and pin(peer_report["current"][report_role]["audit"]) == pin(row["audit"]),
                "Closed source-review roles differ from the selected two modules")
    originals = handoff["modules"]
    for row, original, selected, original_meta in zip(
            spec["targets"], originals, metadata["targets"], original_metadata):
        require(row == selected
                and pin(row["source"]) == pin(original["source"])
                and pin(row["audit"]) == pin(original["audit"])
                and pin(row["source_metadata"]) == pin(original["metadata"])
                and g.byte_identity(original["source"]["raw"].encode("utf-8")) == pin(row["source"])
                and g.byte_identity(original["audit"]["raw"].encode("utf-8")) == pin(row["audit"])
                and g.byte_identity(original["metadata"]["raw"].encode("utf-8")) ==
                    pin(row["source_metadata"])
                and original_meta == json.loads(original["metadata"]["raw"])
                and original_meta["module"] == row["module"]
                and original_meta["endpoints"] == original["interfaces"]
                and original_meta["native"] == 0,
                "Selected scope does not preserve complete supplied metadata/source/audit bytes")
        require(row["source_query_namespace"] == row["module"]
                and [row["module"] + "." + token for token in row["source_query_tokens"]] ==
                    row["source_print_names"] == row["source_axiom_endpoints"] == row["endpoints"]
                and row["audit_axiom_endpoints"] == row["endpoints"]
                and row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED"
                and len(original["interfaces"]) == len(row["full_statements"]),
                "Raw short queries or complete imported endpoints differ")
        for statement, interface in zip(row["full_statements"], original["interfaces"]):
            require(statement["endpoint"] == row["module"] + "." + interface["name"]
                    and statement["public_header"] == interface["header"].rstrip()
                    and statement["explicit_arguments"] == interface["arity"]
                    and statement["argument_names"] == interface["arguments"]
                    and statement["return_type"] == interface["return_type"]
                    and [item["name"] for item in statement["arguments"]] == interface["arguments"],
                    "Exact endpoint names, full binders or result type differ")
    return originals


def check_binding(binding, spec):
    require(binding["schema"] == "p196-foundation222-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222"
            and binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_222",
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


class Foundation222(g.StandaloneGate):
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
        require(wall > 0, "Foundation222 cumulative wall budget exhausted")
        require(cpu >= 1, "Foundation222 cumulative CPU budget exhausted")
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
        handoff = authorities["authority/foundation222-handoff.original.json"]
        metadata = authorities["authority/foundation222-targets.json"]
        original_metadata = [authorities[row["source_metadata"]["path"]] for row in s["targets"]]
        author_reproduction = authorities["authority/source-author-reproduction.original.json"]
        peer_reproduction = authorities["authority/source-independent-reproduction.original.json"]
        peer_report = authorities["authority/source-independent-report.original.json"]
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
        originals = validate_source_handoff(s, handoff, metadata, original_metadata,
                                            author_reproduction, peer_reproduction, peer_report)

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
        require(set(copy) == set(s["foundation_copy_contract"]["required_fields"])
                and copy["schema"] == "p196-foundation222-foundation-copy-v1"
                and copy["status"] == "AUTHENTICATED_CURRENT_CARRIER_EXACT_FOUNDATION_SOURCE_OBJECT_COPY",
                "Missing complete genuine current Foundation copy")
        for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt",
                    "root_input_review", "current_host_source_review"):
            require(copy[key] == b[key], "Current copy/execution differs: " + key)
        require(pin(copy["current_carrier_record"]) == pin(b["current_carrier_record"])
                and pin(copy["historical_compact_record"]) ==
                    pin(s["foundation_authority"]["compact_record"])
                and copy["foundation_authority"] == s["foundation_authority"]["record"]
                and copy["copied_files"] == s["foundation_context"]
                and pin(copy["current_runtime_archive_record"]) == pin(s["exact_runtime_zip_record"])
                and copy["runtime_manifest_sha256"] == s["runtime"]["manifest_sha256"]
                and copy["runtime_regular_file_count"] == s["runtime"]["regular_file_count"],
                "Current direct carrier/runtime/copy or historical provenance differs")
        require(copy["current_carrier_fully_authenticated"] is True
                and copy["current_context_fully_authenticated"] is True
                and copy["current_runtime_fully_authenticated"] is True
                and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                and copy["other_parent_project_objects_installed"] == 0
                and copy["accepted_dependency_compiles"] == 0
                and copy["accepted_dependency_replays"] == 0
                and copy["accepted_dependency_audits"] == 0
                and copy["native_processes_by_reader"] == 0
                and copy["historical_archive_endpoint_requests"] == 0
                and copy["historical_archive_extractions"] == 0
                and copy["current_native_prior_attempts"] == 0
                and copy["native_acceptance_claimed"] is False,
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
        for row, original in zip(s["targets"], originals):
            source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                                   self.protected_inputs)
            audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                  self.protected_inputs)
            source_text, audit_text = source.decode("utf-8", errors="strict"), audit.decode("utf-8", errors="strict")
            require(source_text == original["source"]["raw"]
                    and audit_text == original["audit"]["raw"],
                    "The original reviewed mathematical source/audit bytes changed")
            require(re.findall(r"(?m)^import (\S+)$", source_text) == row["imports"]
                    and re.findall(r"(?m)^import (\S+)$", audit_text) == [row["module"]],
                    "Exact sequential source or imported-audit dependencies differ")
            require(re.findall(r"(?m)^#print axioms (\S+)$", source_text) == row["source_query_tokens"]
                    and re.findall(r"(?m)^#print axioms (\S+)$", audit_text) == row["audit_axiom_endpoints"],
                    "Complete source/audit axiom queries differ")
            require(re.findall(r"(?m)^namespace (\S+)$", source_text) == [row["source_query_namespace"]]
                    and re.findall(r"(?m)^end (\S+)$", source_text) == [row["source_query_namespace"]]
                    and not re.search(r"\b(?:sorry|admit)\b", source_text)
                    and not re.search(r"\b(?:sorry|admit)\b", audit_text)
                    and not re.search(r"(?m)^\s*(?:axiom|unsafe)\b", source_text)
                    and not re.search(r"(?m)^\s*(?:axiom|unsafe)\b", audit_text),
                    "Changed exact query namespace or a source/audit contains a forbidden proof escape")
            require(len(re.findall(r"(?m)^example(?:\s|$)", audit_text)) == row["audit_examples"]
                    and row["endpoints"] == row["audit_axiom_endpoints"]
                    and set(row["source_axiom_endpoints"]) <= set(row["endpoints"]),
                    "Missing full imported endpoint or changed source query subset")
            require(row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED"
                    and row["source_axiom_endpoints"] == row["endpoints"]
                    and len(row["source_query_tokens"]) == len(row["endpoints"]),
                    "All selected222 endpoints require original source queries")
            for statement in row["full_statements"]:
                require(source_text.count(statement["public_header"] + " := by") == 1
                        and audit_text.count(statement["full_block"]) == 1
                        and audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1
                        and audit_text.count("  exact " + statement["full_call"] + "\n") == 1
                        and statement["full_call_resolved_endpoint"] == statement["endpoint"]
                        and (statement["full_call_token"] == statement["endpoint"]
                             or (statement["full_call_token"] == statement["endpoint"].split(".")[-1]
                                 and audit_text.splitlines().count("open " + row["module"]) == 1)),
                        "Literal complete caller or its exact opened namespace differs")
            require(row["supplemental_statements"] == [] and row["module"] not in self.objects,
                    "No supplemental endpoint or accepted object replacement is permitted")
            self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            parent = self.context / g.safe_relative(row["context_object"]).parent
            require(parent.is_dir() and not parent.is_symlink(), "Missing safe output parent")
        initial = self.context_snapshot()
        require(set(initial) == set(s["dependency_closure"]["initial_context_paths"])
                and len(initial) == 6 and len(self.objects) == 1,
                "Wrong strict initial1-object/6-file context")
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "foundation222-foundation-validation.json", {
            "schema": "p196-foundation222-foundation-validation-v1",
            "status": "EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY",
            "foundation": f, "foundation_authority": s["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "current_carrier_record": self.carrier_record,
            "parent_context_epoch": self.parent_snapshot, "parent_object_epoch": self.parent_objects,
            "initial_context_records": initial, "retained_objects": 1, "retained_context_files": 2,
            "new_source_audit_files": 4, "other_parent_project_objects_installed": 0,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "accepted_dependency_audits": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False})
        self.export("required", "foundation222-foundation-validation.json")
        self.status = "READY_FOR_TWO_FOUNDATION222_TRIPLES"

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
            require(set(observations["compile"]) == set(row["source_axiom_endpoints"])
                    and set(observations["audit"]) == set(row["endpoints"])
                    and all(observations["compile"][endpoint] == observations["audit"][endpoint]
                            for endpoint in row["source_axiom_endpoints"]),
                    "Queried source observations or complete imported-audit axioms differ")
            source_observed = observations["compile"] if row["source_axiom_endpoints"] else None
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
                "source_observed_axioms": source_observed,
                "source_print_observations": observations["compile"],
                "observed_axioms": observations["audit"],
                "observed_axioms_origin": "FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY",
                "canonical_replay_key": None,
                "ledger_written": False, "trace": None}
        self.observed_compiler("after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        require(len(self.accepted) == 2 and len(self.objects) == 3 and len(final) == 8
                and len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete two-module Foundation222 scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "Accepted Foundation source/object epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "FOUNDATION222_NINE_ENDPOINTS_ACCEPTED"
        receipt = {
            "schema": "p196-foundation222-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "foundation_authority": self.scope["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "fresh_modules": self.accepted, "fresh_module_count": 2, "fresh_full_endpoint_count": 9,
            "fresh_explicit_arguments": 222, "fresh_primary_explicit_arguments": 222,
            "fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 9,
            "fresh_source_compilations": 2, "fresh_same_object_replays": 2,
            "fresh_full_imported_audits": 2, "current_stage_records": self.stage_records,
            "retained_parent_objects": 1, "retained_parent_context_files": 2,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "other_parent_project_objects_installed": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "final_context_objects": 3, "final_context_files": 8,
            "compiler_observations": self.compiler_records, "whole_current_carrier": self.carrier_record,
            "canonical_replay_key": None, "canonical_ledger_written": False,
            "canonical_ledger_entries_added": 0, "trace_synthesized": False,
            "provider_requests_by_component": 0,
            "native_group_caps": self.scope["native_group_caps"],
            "prior_native_costs": self.scope["prior_native_costs"],
            "native_costs": self.measured_costs(),
            "claim_limit": "Only these nine exact Foundation-only endpoints with all222 explicit arguments. No actual196 or global P196 conclusion is claimed."}
        g.write_json(self.evidence / "foundation222-acceptance.json", receipt)
        self.export("required", "foundation222-acceptance.json")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Acceptance original failed bounded raw export")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-foundation222-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_FOUNDATION222_ACCEPTANCE",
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
        print("FOUNDATION222_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 49,
                    "Successful native original export is not complete49")


def main():
    require(len(sys.argv) == 2, "Usage: foundation222.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(binding_raw, "Root-bound exact Foundation copy/current execution")
    check_binding(binding, spec)
    gate, failure = None, None
    try:
        gate = Foundation222(spec, spec_raw, binding, binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("FOUNDATION222_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
