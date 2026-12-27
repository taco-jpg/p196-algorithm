#!/usr/bin/env python3
"""Inactive uniform-center full12; one copied Foundation and one new full audit triple."""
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
SPEC = {"bytes":31969,"sha256":"d919ca29738f705bdf0dd113b114b192d8017d03ade5ebe1a687208fb83b5f39","git_blob":"75aadd47e1d36f5d790c9f450d8b5be10318a68a"}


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

g = local_module("p196_uniform_center_full12_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_uniform_center_full12_exporter", "helpers/export_stage_bytes.py", EXPORTER)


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


COUNTS = {"fresh_modules":1,"new_full_endpoints":1,"explicit_arguments":12,"source_compiles":1,"same_object_replays":1,"full_audit_files":1,"native_stages":3,"retained_parent_objects":1,"retained_parent_context_files":2,"new_fixed_source_audit_files":2,"initial_context_objects":1,"initial_context_files":4,"final_context_objects":2,"final_context_files":5,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":12,"supplemental_explicit_arguments":0,"full_audit_examples":1}


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed strict Foundation uniform full12 scope")
    require(spec["schema"] == "p196-uniform-center-full12-strict-foundation-spec-v1"
            and spec["infrastructure"] == [], "Wrong strict uniform full12 scope")
    require([r["module"] for r in spec["targets"]] == [
        "P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile"],
        "Changed the sole generic uniform-center module")
    require([[x["explicit_arguments"] for x in r["full_statements"]]
             for r in spec["targets"]] == [[12]]
            and [r["audit_example_arities"] for r in spec["targets"]] == [[12]]
            and [r["supplemental_statements"] for r in spec["targets"]] == [[]]
            and spec["targets"][0]["source_axiom_endpoints"] == []
            and spec["targets"][0]["source_axiom_query_status"] == "NOT_QUERIED",
            "Changed the complete full12 caller or source NOT_QUERIED policy")
    require(spec["counts"] == COUNTS, "Changed strict1/2 ->1/4 ->2/5 scope")
    foundation = spec["foundation"]
    require(foundation["module"] == "P196.Foundations.LychrelDigitSums"
            and pin(foundation["source"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and pin(foundation["object"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation_context"] == {
                foundation["context_source"]: foundation["source"],
                foundation["context_object"]: foundation["object"]},
            "Changed exact accepted Foundation source/object pair")
    require(spec["source_control"]["original_packet_record"]["git_blob"] ==
            "1e94fc2f6e197504d6a617019b5cfb17d7df0851"
            and spec["source_control"]["import_adapter_record"]["git_blob"] ==
            "4c9ba6176afb6a242722b4752116e28b54cd02ae"
            and spec["source_control"]["metadata_record"]["git_blob"] ==
            "17f5af028f08d9c7ce5ad88bbfb33cb279d5147c"
            and spec["targets"][0]["git_blob"] == "4a2326e2e4e784e724c4b5688ea2e4adccf5381d"
            and spec["targets"][0]["audit"]["git_blob"] == "1b7359bcc99fff345b52769e8be652fa9a78ce39"
            and spec["source_control"]["owner_final_handoff_record"]["git_blob"] ==
            "c4a5dfc03e4aa2d9f210ebc3ad3c6144930f7a15"
            and spec["source_control"]["narrow_import_peer_record"]["git_blob"] ==
            "41a9accf379e3b8934b777d089898435354b4468"
            and spec["source_control"]["narrow_import_peer_report"]["git_blob"] ==
            "5e313abe1c0501d278a2ae3eb1711eab799ba930"
            and spec["source_control"]["no_whole25_or31_context_restoration"] is True
            and spec["source_control"]["empty_compile_observation_is_not_empty_dependency_set"] is True
            and spec["source_control"]["imported_full12_audit_supplies_observed_axioms"] is True
            and spec["source_control"]["same_object_kernel_replay_required"] is True,
            "Wrong preserved full12 source/audit provenance or dependency-query policy")
    require(spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["prior_native_costs"] == {"attempts": 0, "wall_seconds": 0, "cpu_seconds": 0}
            and spec["limits"]["overall_wall_seconds"] == 1800
            and spec["limits"]["overall_cpu_seconds"] == 1800
            and spec["limits"]["virtual_memory_bytes"] == 8589934592
            and spec["limits"]["one_cpu"] is True and spec["limits"]["threads"] == 1
            and spec["limits"]["default_stack_unchanged"] is True,
            "Changed finite resource envelope")
    require(spec["exporter_limits"]["raw_export_max_files"] == 31
            and spec["exporter_limits"]["raw_export_chunk_bytes"] == 32768
            and spec["output_contract"]["success_raw_members"] == 31,
            "Changed bounded31 original export contract")
    require(spec["future_current_execution"] is None and spec["future_carrier_authority"] is None
            and spec["future_foundation_copy"] is None, "Fixed source invents future execution")
    return spec, raw


def check_binding(binding, spec):
    require(binding["schema"] == "p196-uniform-center-full12-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_UNIFORM_CENTER_FULL12"
            and binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_UNIFORM_CENTER_FULL12",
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


class UniformCenterFull12(g.StandaloneGate):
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
        require(wall > 0, "Uniform full12 cumulative wall budget exhausted")
        require(cpu >= 1, "Uniform full12 cumulative CPU budget exhausted")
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
        packet = authorities["authority/uniform-center-source-packet.original.json"]
        author = authorities["authority/uniform-center-author-review.original.json"]
        reproduction = authorities["authority/uniform-center-author-reproduction.original.json"]
        independent = authorities["authority/uniform-center-independent-reproduction.original.json"]
        adapter = authorities["authority/uniform-center-import-adapter.original.json"]
        metadata = authorities["authority/uniform-center-endpoints.original.json"]
        handoff = authorities["authority/uniform-center-final-handoff.original.json"]
        import_peer = authorities["authority/uniform-center-import-peer-reproduction.original.json"]
        import_report = authorities["authority/uniform-center-import-peer-report.original.json"]
        import_packet = authorities["authority/uniform-center-import-source-packet.original.json"]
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
        row = s["targets"][0]
        require(packet["schema"] == "p196-uniform-centered-future-source-packet-v1"
                and packet["module"] == row["module"]
                and packet["full_endpoints"] == 1 and packet["arguments"] == 12
                and packet["author_checks"] == 1593
                and pin(packet["source"]) == pin(adapter["original_source"]["record"])
                and pin(packet["audit"]) == pin(row["audit"]),
                "Original uniform-center source packet differs")
        require(author["schema"] == "p196-uniform-center-source-author-review-v1"
                and author["status"] == "AUTHOR_SOURCE_DATA_CHECKS_ONLY"
                and author["passed"] is True and len(author["checks"]) == 1593
                and pin(author["source"]) == pin(packet["source"])
                and pin(author["audit"]) == pin(row["audit"])
                and reproduction["schema"] == "p196-uniform-center-complete-reproduction-v1"
                and reproduction["performed"]["native"] is False,
                "Original1593 source evidence differs; it is not rerun")
        require(independent["schema"] == "p196-independent-uniform-centered-leaf-complete-reproduction-v1"
                and independent["status"] == "PASS_SOURCE_ONLY_UNCOMPILED"
                and independent["checks"] == 2917 and independent["full_public_arguments"] == 12
                and independent["full_endpoints"] == 1
                and independent["source_changes"] == 0 and independent["audit_changes"] == 0
                and pin(independent["candidate"]["source"]) == pin(packet["source"])
                and pin(independent["candidate"]["audit"]) == pin(row["audit"]),
                "Original2917 source evidence differs; it is not rerun")
        require(adapter["schema"] == "p196-uniform-center-native-import-adapter-v1"
                and adapter["exact_edit"] == {
                    "offset_utf16": 0,
                    "removed": "import P196.Direct196Nongrowth.Foundation\n",
                    "inserted": "import P196.Foundations.LychrelDigitSums\n"}
                and pin(adapter["candidate_source"]["record"]) == pin(row["source"])
                and adapter["audit_unchanged"] == row["audit"]["git_blob"]
                and pin(adapter["builder_foundation_source_record"]) == pin(f["source"])
                and adapter["accepted_foundation_object"] == f["object"]["git_blob"]
                and adapter["foundation_builder_body_equals_accepted_source"] is True
                and adapter["public_header_or_proof_body_changes"] == 0
                and adapter["actual_native_calls"] == 0,
                "Exact import-only repair or Foundation provenance differs")
        old_body, new_body = adapter["original_source"]["body"], adapter["candidate_source"]["body"]
        removed, inserted = adapter["exact_edit"]["removed"], adapter["exact_edit"]["inserted"]
        require(old_body.startswith(removed) and new_body == inserted + old_body[len(removed):]
                and pin(g.byte_identity(old_body.encode("utf-8"))) == pin(packet["source"])
                and pin(g.byte_identity(new_body.encode("utf-8"))) == pin(row["source"]),
                "Selected proof body differs beyond the sole import line")
        require(metadata["schema"] == "p196-source-endpoints-v1"
                and metadata["module"] == row["module"]
                and metadata["full_endpoints"] == 1
                and pin(metadata["source"]) == pin(row["source"])
                and pin(metadata["audit"]) == pin(row["audit"])
                and metadata["endpoints"][0]["arguments"] == 12
                and metadata["endpoints"][0]["fully_qualified_name"] == row["endpoints"][0]
                and metadata["endpoints"][0]["complete_type"] == row["full_statements"][0]["complete_type"]
                and metadata["endpoints"][0]["argument_names"] == row["full_statements"][0]["argument_names"],
                "Complete full12 type or binder metadata differs")
        require(handoff["schema"] == "p196-uniform-centered-profile-one-module-native-source-handoff-v1"
                and handoff["status"] == "INACTIVE_SOURCE_HANDOFF_CURRENT_RUNTIME_COPY_CONTROL_UNBOUND"
                and handoff["intended_native_owner"] == 179
                and handoff["scope"]["new_modules"] == 1
                and handoff["scope"]["full_endpoints"] == 1
                and handoff["scope"]["explicit_argument_total"] == 12
                and handoff["scope"]["arities_by_module"] == [[12]]
                and handoff["scope"]["maximum_compile_replay_audit_stages"] == 3
                and handoff["scope"]["old_native_stages"] == 0
                and len(handoff["modules"]) == 1,
                "Owner370 final handoff widens the single full12 component")
        original = handoff["modules"][0]
        endpoint = original["endpoints"][0]
        require(original["module"] == row["module"] and original["literal_imports"] == row["imports"]
                and original["source"]["raw"] == new_body
                and pin(original["source"]["pin"]) == pin(row["source"])
                and pin(original["imported_audit"]["pin"]) == pin(row["audit"])
                and endpoint["name"] == row["endpoints"][0]
                and endpoint["explicit_arguments"] == 12
                and endpoint["argument_names"] == row["full_statements"][0]["argument_names"]
                and endpoint["complete_public_header"].rstrip() == row["full_statements"][0]["public_header"]
                and endpoint["complete_public_type"] == row["full_statements"][0]["complete_type"]
                and endpoint["literal_imported_example"].rstrip() == row["full_statements"][0]["full_block"],
                "Complete owner source/audit/full12 interface differs")
        require(pin(handoff["foundation"]["source"]) == pin(f["source"])
                and pin(handoff["foundation"]["historical_accepted_object"]) == pin(f["object"])
                and handoff["foundation"]["accepted_dependency_native_stages"] == 0
                and handoff["foundation"]["current_copy_receipt"] is None
                and handoff["runtime"]["binding"] == "UNBOUND_PENDING_NATIVE179",
                "Owner handoff invents a current Foundation copy or runtime")
        require(import_peer["schema"] == "p196-independent-foundation-import-pair-complete-reproduction-v1"
                and import_peer["status"] == "PASS_FOCUSED_IMPORT_DELTA_SOURCE_ONLY_UNCOMPILED"
                and import_peer["verdict"]["checks"] == 121 and import_peer["verdict"]["findings"] == 14
                and import_peer["verdict"]["source_proof_changes"] == 0
                and import_peer["verdict"]["audit_changes"] == 0
                and import_peer["reused_uniform"]["replayed"] is False
                and import_peer["candidate_packets"]["uniform"]["git_blob"] ==
                    "760f98d7602888cb609d67c9005002f80dce507e"
                and import_report["schema"] == "p196-independent-foundation-import-pair-review-v1"
                and import_report["passed"] is True and import_report["checks_count"] == 121
                and import_report["findings_count"] == 14,
                "The separate focused import peer differs; no peer execution is performed")
        matched = [m for m in import_report["modules"] if m["module"] == row["module"]]
        require(len(matched) == 1 and pin(matched[0]["current_source"]) == pin(row["source"])
                and pin(matched[0]["old_source"]) == pin(packet["source"])
                and pin(matched[0]["audit"]) == pin(row["audit"])
                and import_packet["schema"] == "p196-source-import-repair-successor-v1"
                and import_packet["module"] == row["module"]
                and pin(import_packet["source"]) == pin(row["source"])
                and pin(import_packet["audit"]) == pin(row["audit"])
                and import_packet["full_endpoints"] == 1 and import_packet["arguments"] == [12],
                "Selected narrow import review or successor source differs")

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
        require(copy["schema"] == "p196-uniform-center-full12-foundation-copy-v1"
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
            source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                                   self.protected_inputs)
            audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                  self.protected_inputs)
            source_text, audit_text = source.decode("utf-8", errors="strict"), audit.decode("utf-8", errors="strict")
            require(source_text == adapter["candidate_source"]["body"]
                    and audit_text == original["imported_audit"]["raw"]
                    and pin(g.byte_identity(audit)) == pin(packet["audit"]),
                    "The selected exact mathematical source or original audit bytes changed")
            require(re.findall(r"(?m)^import (\S+)$", source_text) == row["imports"]
                    and re.findall(r"(?m)^import (\S+)$", audit_text) == [row["module"]],
                    "Exact sequential source or imported-audit dependencies differ")
            require(re.findall(r"(?m)^#print axioms (\S+)$", source_text) == row["source_print_names"]
                    and re.findall(r"(?m)^#print axioms (\S+)$", audit_text) == row["audit_axiom_endpoints"],
                    "Complete source/audit axiom queries differ")
            require(len(re.findall(r"(?m)^example(?:\s|$)", audit_text)) == 1
                    and row["source_axiom_endpoints"] == [] and row["source_print_names"] == []
                    and row["source_axiom_query_status"] == "NOT_QUERIED"
                    and row["endpoints"] == row["audit_axiom_endpoints"],
                    "The source must remain NOT_QUERIED and the sole full12 audit must query its endpoint")
            for statement in row["full_statements"]:
                require(source_text.count(statement["public_header"] + " := by") == 1
                        and audit_text.count(statement["full_block"]) == 1
                        and audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1
                        and audit_text.count(statement["full_call"]) == 1,
                        "Literal full12 quantified caller or exact imported application differs")
            require(row["supplemental_statements"] == [] and row["module"] not in self.objects,
                    "No supplemental endpoint or accepted object replacement is permitted")
            self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            parent = self.context / g.safe_relative(row["context_object"]).parent
            require(parent.is_dir() and not parent.is_symlink(), "Missing safe output parent")
        initial = self.context_snapshot()
        require(set(initial) == set(s["dependency_closure"]["initial_context_paths"])
                and len(initial) == 4 and len(self.objects) == 1,
                "Wrong strict initial1-object/4-file context")
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "uniform-center-full12-foundation-validation.json", {
            "schema": "p196-uniform-center-full12-foundation-validation-v1",
            "status": "EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY",
            "foundation": f, "foundation_authority": s["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "current_carrier_record": self.carrier_record,
            "parent_context_epoch": self.parent_snapshot, "parent_object_epoch": self.parent_objects,
            "initial_context_records": initial, "retained_objects": 1, "retained_context_files": 2,
            "new_source_audit_files": 2, "other_parent_project_objects_installed": 0,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "accepted_dependency_audits": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False})
        self.export("required", "uniform-center-full12-foundation-validation.json")
        self.status = "READY_FOR_ONE_FULL12_COMPILE_REPLAY_AUDIT_TRIPLE"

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
            require(observations["compile"] == {}
                    and row["source_axiom_query_status"] == "NOT_QUERIED"
                    and set(observations["audit"]) == set(row["endpoints"])
                    and set(self.objects) == {self.scope["foundation"]["module"], row["module"]},
                    "Source is NOT_QUERIED; observed axioms must come from the complete full12 audit after replay")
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
                "source_observed_axioms": None,
                "source_print_observations": observations["compile"],
                "dependency_observation_origin": "IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY",
                "observed_axioms": observations["audit"], "canonical_replay_key": None,
                "ledger_written": False, "trace": None}
        self.observed_compiler("after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        require(len(self.accepted) == 1 and len(self.objects) == 2 and len(final) == 5
                and len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete exact uniform-center full12 native scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "Accepted Foundation source/object epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "UNIFORM_CENTER_ONE_MODULE_ONE_FULL_ENDPOINT12_ACCEPTED"
        receipt = {
            "schema": "p196-uniform-center-full12-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "foundation_authority": self.scope["foundation_authority"],
            "current_copy_receipt_record": self.foundation_copy_record,
            "fresh_modules": self.accepted, "fresh_module_count": 1, "fresh_full_endpoint_count": 1,
            "fresh_explicit_arguments": 12, "fresh_primary_explicit_arguments": 12,
            "fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 1,
            "fresh_source_compilations": 1, "fresh_same_object_replays": 1,
            "fresh_full_imported_audits": 1, "current_stage_records": self.stage_records,
            "retained_parent_objects": 1, "retained_parent_context_files": 2,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "other_parent_project_objects_installed": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "final_context_objects": 2, "final_context_files": 5,
            "compiler_observations": self.compiler_records, "whole_current_carrier": self.carrier_record,
            "canonical_replay_key": None, "canonical_ledger_written": False,
            "canonical_ledger_entries_added": 0, "trace_synthesized": False,
            "provider_requests_by_component": 0,
            "native_group_caps": self.scope["native_group_caps"],
            "prior_native_costs": self.scope["prior_native_costs"],
            "native_costs": self.measured_costs(),
            "claim_limit": "Only this exact generic full12 endpoint; no actual196 occurrence or first-hit conclusion."}
        g.write_json(self.evidence / "uniform-center-full12-acceptance.json", receipt)
        self.export("required", "uniform-center-full12-acceptance.json")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Acceptance original failed bounded raw export")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-uniform-center-full12-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_UNIFORM_CENTER_FULL12_ACCEPTANCE",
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
        print("CRITICAL_UNIFORM_CENTER_FULL12_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 31,
                    "Successful native original export is not complete31")


def main():
    require(len(sys.argv) == 2, "Usage: uniform_center_full12.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(binding_raw, "Root-bound exact Foundation copy/current execution")
    check_binding(binding, spec)
    gate, failure = None, None
    try:
        gate = UniformCenterFull12(spec, spec_raw, binding, binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("CRITICAL_UNIFORM_CENTER_FULL12_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
