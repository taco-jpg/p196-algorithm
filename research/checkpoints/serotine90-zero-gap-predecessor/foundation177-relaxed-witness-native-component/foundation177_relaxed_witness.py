#!/usr/bin/env python3
"""Inactive Foundation177AndRelaxedWitness; one copied Foundation and six exact fresh triples."""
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
SPEC = {"bytes":113566,"sha256":"47e3dda8eb169667bd4d6d855c9783257fa95014ee205a1632fe6db733e8ca80","git_blob":"3f6d9baed545a434669d22cdf5c7a9120bd1bebd"}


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

g = local_module("p196_foundation177_relaxed_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_foundation177_relaxed_exporter", "helpers/export_stage_bytes.py", EXPORTER)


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


COUNTS = {"fresh_modules":6,"new_full_endpoints":12,"explicit_arguments":177,"source_compiles":6,"same_object_replays":6,"full_audit_files":6,"native_stages":18,"retained_parent_objects":1,"retained_parent_context_files":2,"new_fixed_source_audit_files":12,"initial_context_objects":1,"initial_context_files":14,"final_context_objects":7,"final_context_files":20,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":177,"supplemental_explicit_arguments":0,"full_audit_examples":12}


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed Foundation177 and relaxed witness scope")
    require(spec["schema"] == "p196-foundation177-relaxed-witness-strict-foundation-spec-v1"
            and spec["status"] == "INACTIVE_SOURCE_ONLY_EXACT_177_AND_RELAXED_WITNESS_PENDING_NATIVE"
            and spec["infrastructure"] == [], "Wrong strict composite scope")
    require([r["module"] for r in spec["targets"]] == ["P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay","P196.Direct196Nongrowth.NongrowingNineColumn","P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing","P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing","P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness"],
            "Changed five-module177 order or final relaxed witness")
    arities = [[10, 21, 12, 11, 15], [14], [7], [30, 31], [26], [0, 0]]
    require([[x["explicit_arguments"] for x in r["full_statements"]]
             for r in spec["targets"]] == arities
            and [r["audit_example_arities"] for r in spec["targets"]] == arities
            and [r["supplemental_statements"] for r in spec["targets"]] == [[], [], [], [], [], []]
            and all(r["imports"] == ["P196.Foundations.LychrelDigitSums"]
                    and r["prior_native_attempts"] == 0 and r["source_native_acceptance"] is None
                    for r in spec["targets"]),
            "Changed twelve full callers or Foundation-only dependency boundary")
    require([len(r["source_axiom_endpoints"]) for r in spec["targets"]] == [5, 1, 0, 2, 1, 2]
            and [r["source_axiom_query_status"] for r in spec["targets"]] == [
                "ALL_PUBLIC_ENDPOINTS_QUERIED", "ALL_PUBLIC_ENDPOINTS_QUERIED", "NOT_QUERIED",
                "ALL_PUBLIC_ENDPOINTS_QUERIED", "ALL_PUBLIC_ENDPOINTS_QUERIED",
                "ALL_PUBLIC_ENDPOINTS_QUERIED"]
            and pin(spec["targets"][2]["source"])["git_blob"] ==
                "13cff7498e699b8379dd68dfc85997aedac47ca5",
            "NG7 has no source query; its full imported audit remains mandatory")
    require(spec["counts"] == COUNTS, "Changed strict1/2 ->1/14 ->7/20 scope")
    foundation = spec["foundation"]
    require(foundation["module"] == "P196.Foundations.LychrelDigitSums"
            and pin(foundation["source"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and pin(foundation["object"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation_context"] == {
                foundation["context_source"]: foundation["source"],
                foundation["context_object"]: foundation["object"]},
            "Changed accepted Foundation source/object pair")
    control = spec["source_control"]
    require(control["handoff_record"]["git_blob"] == "58ab5948bcbe633fc32710d114a205a30e45b6f9"
            and control["target_metadata_record"]["git_blob"] == "94159b733d4316d908754d6967216cd95dc0f124"
            and control["witness_packet_record"]["git_blob"] == "53eb77e87f663594e820219588dc57d2d392fc6a"
            and control["witness_metadata_record"]["git_blob"] == "c34b4becf1ed4ba07fb1a42ce141cd050a9eaa8a"
            and control["no_whole25_or31_context_restoration"] is True
            and control["historical_compact_reference_only"] is True
            and control["empty_compile_query_means_not_queried"] is True
            and control["empty_compile_query_does_not_claim_axiom_free"] is True
            and control["ng7_imported_audit_and_same_object_replay_required"] is True
            and control["witness_last"] is True and control["witness_arity"] == [0, 0],
            "Wrong immutable source packets or observation policy")
    require(spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["prior_native_costs"] == {"attempts": 0, "wall_seconds": 0, "cpu_seconds": 0}
            and spec["limits"]["overall_wall_seconds"] == 1800
            and spec["limits"]["overall_cpu_seconds"] == 1800
            and spec["limits"]["virtual_memory_bytes"] == 8589934592
            and spec["limits"]["one_cpu"] is True and spec["limits"]["threads"] == 1
            and spec["limits"]["default_stack_unchanged"] is True,
            "Changed finite resource envelope")
    require(spec["exporter_limits"]["raw_export_max_files"] == 121
            and spec["exporter_limits"]["raw_export_chunk_bytes"] == 32768
            and spec["output_contract"]["success_raw_members"] == 121
            and spec["output_contract"]["native_stage_prefixes"] == [
                str(3 * module_index + phase_index + 1).zfill(2) + "-" + phase
                for module_index in range(6)
                for phase_index, phase in enumerate(("compile", "replay", "audit"))],
            "Changed bounded121 original export contract")
    require(spec["exact_runtime_zip_record"] == {
                "bytes": 563141676,
                "sha256": "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
                "git_blob": "8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"}
            and spec["foundation_copy_contract"]["schema"] ==
                "p196-foundation177-relaxed-witness-foundation-copy-v1",
            "Changed direct runtime or Foundation copy contract")
    require(spec["future_current_execution"] is None and spec["future_carrier_authority"] is None
            and spec["future_foundation_copy"] is None, "Fixed source invents future execution")
    return spec, raw


def validate_source_handoff(spec, handoff, metadata, original_metadata, witness_index):
    require(handoff["schema"] == "p196-foundation-full177-proposed-v2"
            and handoff["status"] == "PROPOSED_SOURCE_ONLY_UNCOMPILED_NOT_SELECTED"
            and handoff["scope"] == {
                "fresh_modules": 5, "public_endpoints": 10, "explicit_arguments": 177,
                "strict_stages": 15, "order": [r["module"] for r in spec["targets"][:5]],
                "accepted_dependencies_recompile": 0}
            and [m["module"] for m in handoff["modules"]] ==
                [r["module"] for r in spec["targets"][:5]]
            and all(value is None for value in handoff["native_bindings"].values()),
            "Changed original five-module177 source packet")
    require(handoff["context"] == [{
                "module": spec["foundation"]["module"],
                "selected_source": pin(spec["foundation"]["source"])["git_blob"],
                "accepted_object": pin(spec["foundation"]["object"])["git_blob"],
                "copy_authority": spec["foundation_authority"]["record"]["git_blob"]}],
            "Source handoff has a different accepted Foundation")
    require(metadata["schema"] == "p196-foundation177-relaxed-witness-exact-target-selection-v1"
            and metadata["status"] == "SOURCE_ONLY_NATIVE_UNRUN"
            and pin(metadata["source_packet"]) == pin(spec["source_control"]["handoff_record"])
            and pin(metadata["witness_packet"]) == pin(spec["source_control"]["witness_packet_record"])
            and pin(metadata["witness_metadata"]) == pin(spec["source_control"]["witness_metadata_record"])
            and metadata["counts"] == {
                "fresh_modules": 6, "full_endpoints": 12, "explicit_arguments": 177,
                "source_compiles": 6, "same_object_replays": 6, "full_audits": 6, "native_stages": 18}
            and metadata["current_execution"] is None and metadata["current_carrier"] is None
            and metadata["accepted_source_recompilations"] == 0
            and metadata["mathematical_source_changes"] == 0 and metadata["audit_changes"] == 0
            and metadata["source_review_reruns"] == 0
            and metadata["source_review_references"] == handoff["reviews"] ==
                spec["source_control"]["source_review_references"]
            and len(metadata["targets"]) == len(original_metadata) == 6,
            "Changed complete selected targets or preserved source-review references")
    witness_meta = original_metadata[5]
    require(witness_index["schema"] == "p196-root179-x-prefix-consumer-publication-index-v1"
            and witness_index["status"] == "SEALED_SOURCE_ONLY_EXPLICIT_RELAXED_WITNESS_AND_GLOBAL_BRIDGE_GAP"
            and witness_index["native_invocations"] == 0 and witness_index["native_admission"] is None
            and witness_meta["schema"] == "p196-root179-relaxed-nine-prefix-one-source-api-v1"
            and witness_meta["status"] == "SOURCE_ONLY_UNCOMPILED"
            and witness_meta["module"] == spec["targets"][5]["module"]
            and witness_meta["scope"] == {
                "new_modules": 1, "public_endpoints": 2, "explicit_arguments": 0,
                "imported_examples": 2, "source_axiom_queries": 2, "imported_axiom_queries": 2}
            and all(value is None for value in witness_meta["future_native_bindings"].values()),
            "Changed original relaxed-witness scope or invented native observations")
    for role in ("source", "audit"):
        require(pin(witness_index["selected"][role]) == pin(spec["targets"][5][role])
                and pin(witness_meta[role]) == pin(spec["targets"][5][role]),
                "Changed literal witness " + role)
    require(pin(witness_index["selected"]["endpoints"]) ==
                pin(spec["targets"][5]["source_metadata"])
            and witness_meta["not_claimed"] == {
                "actual196_orbit_membership": True, "first_hit_frame": True,
                "full_actual24_history": True, "whole_global_branch_exclusion": True,
                "global196_resolution": True},
            "Relaxed witness must not gain actual196 or global claims")
    originals = handoff["modules"] + [metadata["witness_original"]]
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
                and original_meta == json.loads(original["metadata"]["raw"]),
                "Selected scope does not preserve complete supplied metadata/source/audit bytes")
        require(row["source_query_namespace"] == row["module"]
                and [row["module"] + "." + token for token in row["source_query_tokens"]] ==
                    row["source_print_names"] == row["source_axiom_endpoints"]
                and row["audit_axiom_endpoints"] == row["endpoints"]
                and len(original["interfaces"]) == len(row["full_statements"]),
                "Raw short queries or complete imported endpoints differ")
        for statement, interface in zip(row["full_statements"], original["interfaces"]):
            expected_name = interface["name"] if "." in interface["name"] else (
                row["module"] + "." + interface["name"])
            require(statement["endpoint"] == expected_name
                    and statement["public_header"] == interface["header"].rstrip()
                    and statement["explicit_arguments"] == interface["arity"]
                    and statement["argument_names"] == interface["arguments"]
                    and statement["return_type"] == interface["return_type"]
                    and [item["name"] for item in statement["arguments"]] == interface["arguments"],
                    "Exact endpoint names, full binders or result type differ")
        require((row["source_axiom_endpoints"] == row["endpoints"]
                 and row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED")
                or (row["module"] == "P196.Direct196Nongrowth.NongrowingNineColumn"
                    and row["source_axiom_endpoints"] == []
                    and row["source_axiom_query_status"] == "NOT_QUERIED"),
                "An empty source query is not an empty theorem axiom set")
    for statement, endpoint in zip(spec["targets"][5]["full_statements"], witness_meta["endpoints"]):
        require(statement["endpoint"] == endpoint["fully_qualified_name"]
                and statement["public_header"] == endpoint["complete_header"]
                and statement["argument_names"] == endpoint["explicit_arguments"] == []
                and statement["explicit_arguments"] == endpoint["argument_count"] == 0,
                "Changed one of the two zero-argument witness endpoints")
    return originals

def check_binding(binding, spec):
    require(binding["schema"] == "p196-foundation177-relaxed-witness-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_177_RELAXED_WITNESS"
            and binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_177_AND_RELAXED_WITNESS",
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


class Foundation177AndRelaxedWitness(g.StandaloneGate):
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
        require(wall > 0, "Foundation177AndRelaxedWitness cumulative wall budget exhausted")
        require(cpu >= 1, "Foundation177AndRelaxedWitness cumulative CPU budget exhausted")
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
        handoff = authorities["authority/foundation177-handoff.original.json"]
        metadata = authorities["authority/foundation177-relaxed-targets.json"]
        original_metadata = [authorities[row["source_metadata"]["path"]] for row in s["targets"]]
        witness_index = authorities["authority/relaxed-witness-index.original.json"]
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
        originals = validate_source_handoff(s, handoff, metadata, original_metadata, witness_index)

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
                and copy["schema"] == "p196-foundation177-relaxed-witness-foundation-copy-v1"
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
            require((row["source_axiom_query_status"] == "NOT_QUERIED"
                     and row["source_axiom_endpoints"] == [] and row["source_query_tokens"] == []
                     and row["module"] == "P196.Direct196Nongrowth.NongrowingNineColumn")
                    or (row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED"
                        and row["source_axiom_endpoints"] == row["endpoints"]),
                    "An empty source query is not a theorem axiom-free claim")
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
                and len(initial) == 14 and len(self.objects) == 1,
                "Wrong strict initial1-object/14-file context")
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "foundation177-relaxed-foundation-validation.json", {
            "schema": "p196-foundation177-relaxed-witness-foundation-validation-v1",
            "status": "EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY",
            "foundation": f, "foundation_authority": s["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "current_carrier_record": self.carrier_record,
            "parent_context_epoch": self.parent_snapshot, "parent_object_epoch": self.parent_objects,
            "initial_context_records": initial, "retained_objects": 1, "retained_context_files": 2,
            "new_source_audit_files": 12, "other_parent_project_objects_installed": 0,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "accepted_dependency_audits": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False})
        self.export("required", "foundation177-relaxed-foundation-validation.json")
        self.status = "READY_FOR_FIVE177_TRIPLES_THEN_RELAXED_WITNESS"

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
        require(len(self.accepted) == 6 and len(self.objects) == 7 and len(final) == 20
                and len(self.stage_records) == 18 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete six-module Foundation177 and relaxed-witness scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "Accepted Foundation source/object epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "FOUNDATION177_AND_RELAXED_WITNESS_TWELVE_ENDPOINTS_ACCEPTED"
        receipt = {
            "schema": "p196-foundation177-relaxed-witness-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "foundation_authority": self.scope["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "fresh_modules": self.accepted, "fresh_module_count": 6, "fresh_full_endpoint_count": 12,
            "fresh_explicit_arguments": 177, "fresh_primary_explicit_arguments": 177,
            "fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 12,
            "fresh_source_compilations": 6, "fresh_same_object_replays": 6,
            "fresh_full_imported_audits": 6, "current_stage_records": self.stage_records,
            "retained_parent_objects": 1, "retained_parent_context_files": 2,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "other_parent_project_objects_installed": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "final_context_objects": 7, "final_context_files": 20,
            "compiler_observations": self.compiler_records, "whole_current_carrier": self.carrier_record,
            "canonical_replay_key": None, "canonical_ledger_written": False,
            "canonical_ledger_entries_added": 0, "trace_synthesized": False,
            "provider_requests_by_component": 0,
            "native_group_caps": self.scope["native_group_caps"],
            "prior_native_costs": self.scope["prior_native_costs"],
            "native_costs": self.measured_costs(),
            "claim_limit": "Only these twelve exact endpoints. The final relaxed witness does not claim actual196 orbit membership or a global P196 conclusion."}
        g.write_json(self.evidence / "foundation177-relaxed-acceptance.json", receipt)
        self.export("required", "foundation177-relaxed-acceptance.json")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Acceptance original failed bounded raw export")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-foundation177-relaxed-witness-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_177_RELAXED_WITNESS_ACCEPTANCE",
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
        print("FOUNDATION177_RELAXED_WITNESS_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 121,
                    "Successful native original export is not complete121")


def main():
    require(len(sys.argv) == 2, "Usage: foundation177_relaxed_witness.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(binding_raw, "Root-bound exact Foundation copy/current execution")
    check_binding(binding, spec)
    gate, failure = None, None
    try:
        gate = Foundation177AndRelaxedWitness(spec, spec_raw, binding, binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("FOUNDATION177_RELAXED_WITNESS_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
