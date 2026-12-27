#!/usr/bin/env python3
"""Inactive local component: two existing Runtime36 object replays in exact R95."""
import base64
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
ENGINE = {"bytes": 47799, "git_blob": "c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
          "sha256": "bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e"}
EXPORTER = {"bytes": 7128, "git_blob": "690777b2d99c3ea6284581dbe5f4f1c423d58e91",
            "sha256": "2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6"}
SPEC = {"bytes":75176,"sha256":"95b08198d12743dbd0e1787a3651b8c5dc42533127ba853c32f473085167fd38","git_blob":"adaac70c5e7033e8f1205ea77e8afc17f5996043"}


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


g = local_module("p196_interop_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_interop_exporter", "helpers/export_stage_bytes.py", EXPORTER)


def pin(record):
    return {"bytes": record["bytes"], "sha256": record["sha256"],
            "git_blob": record.get("git_blob", record.get("computed_git_blob"))}


def checked_pin(record, label):
    require(isinstance(record, dict) and type(record.get("bytes")) is int
            and record["bytes"] >= 0 and isinstance(record.get("sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and isinstance(pin(record)["git_blob"], str)
            and re.fullmatch("[0-9a-f]{40}", pin(record)["git_blob"]), "Unbound byte identity: " + label)
    return pin(record)


def checked_archive(record, label):
    require(isinstance(record, dict) and type(record.get("bytes")) is int and record["bytes"] > 0
            and isinstance(record.get("sha256"), str) and re.fullmatch("[0-9a-f]{64}", record["sha256"]),
            "Unbound archive bytes/SHA256: " + label)
    if record.get("git_blob", record.get("computed_git_blob")) is not None:
        checked_pin(record, label)
    return record


def exact_paths(root):
    found = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in [*dirs, *names]:
            path = Path(directory) / name
            st = path.lstat()
            require(not path.is_symlink() and (stat.S_ISDIR(st.st_mode)
                    or stat.S_ISREG(st.st_mode)), "Nonregular context entry")
            if stat.S_ISREG(st.st_mode):
                found.add(path.relative_to(root).as_posix())
    return found


def load_spec():
    protected = {}
    raw = g.read_pinned(HERE, "interop-spec.json", SPEC, 8 * 1024 * 1024, protected)
    value = g.load_json(raw, "immutable interoperability specification")
    require(value["schema"] == "p196-runtime36-two-object-r95-interoperability-spec-v1",
            "Wrong interoperability specification")
    require([len(r["full_statements"]) for r in value["targets"]] == [3, 5]
            and [sum(s["explicit_arguments"] for s in r["full_statements"])
                 for r in value["targets"]] == [25, 43], "Changed complete caller scope")
    require(value["infrastructure"] == [] and value["mathematical_credit"] == 0,
            "Interoperability credit or infrastructure scope changed")
    return value, raw


def check_binding(b, spec):
    require(b["schema"] == "p196-runtime36-r95-two-object-run-binding-v1"
            and b["state"] == "ROOT_BOUND_SUCCESSFUL25_PARENT_FOR_INTEROPERABILITY",
            "Inactive: genuine successful25 authority is not bound")
    require(b["supplier_mode"] == "REPLAY_EXISTING_RUNTIME36_OBJECTS", "Wrong supplier mode")
    for field in ("source_commit", "base_commit", "root_input_review"):
        require(isinstance(b[field], str) and re.fullmatch("[0-9a-f]{40}", b[field]),
                "Unbound current " + field)
    require(type(b["run_id"]) is int and b["run_id"] > 0
            and type(b["job_id"]) is int and b["job_id"] > 0 and b["attempt"] == 1,
            "Unbound current execution identity")
    require(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
            and os.environ.get("GITHUB_SHA") == b["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(b["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
            and os.environ.get("GITHUB_WORKFLOW") == b["workflow_name"]
            and os.environ.get("GITHUB_JOB") == b["job_name"], "Current hosted identity differs")
    checked_pin(b["controller_record"], "current controller")
    require(checked_pin(b["component_spec"], "component spec") == SPEC,
            "Current binding selects another component")
    parent = b["parent"]
    require(parent["status"] == "ROOT_AND_INDEPENDENT_REVIEW_ADMITTED_SUCCESSFUL25",
            "No successful25 admission")
    for field in ("source_commit", "base_commit"):
        require(isinstance(parent[field], str) and re.fullmatch("[0-9a-f]{40}", parent[field]),
                "Unbound parent " + field)
    require(type(parent["run_id"]) is int and parent["run_id"] > 0
            and type(parent["job_id"]) is int and parent["job_id"] > 0 and parent["attempt"] == 1,
            "Unbound successful parent execution")
    require(type(parent["artifact_id"]) is int and parent["artifact_id"] > 0,
            "Missing future carrier identity")
    checked_archive(parent["carrier_record"], "parent carrier")
    for field in ("carrier_binding_record", "acceptance_record",
                  "root_admission_record", "independent_review_record"):
        checked_pin(parent[field], "parent " + field)
    require(parent == spec["admitted_parent"], "Actual317 parent authority changed")
    require(parent["source_commit"] != b["source_commit"], "Parent and current source conflated")
    require(b["provider_requests_by_component"] == 0
            and b["new_mathematical_credit"] == 0, "Unexpected provider or proof scope")


class Interoperability(g.StandaloneGate):
    def __init__(self, spec, spec_raw, binding, binding_raw):
        super().__init__(spec, spec_raw, binding, binding_raw)
        self.package = g.root_directory(str(HERE))
        self.parent_context = g.root_directory(binding["parent_context_root"])
        require(not self.parent_context.is_relative_to(self.work)
                and not self.work.is_relative_to(self.parent_context)
                and not self.parent_context.is_relative_to(self.runtime)
                and not self.runtime.is_relative_to(self.parent_context), "Parent context overlaps runtime/output")
        self.raw_exporter = x.RawStageExporter(g, self.evidence, spec["exporter_limits"])
        self.export_errors = []
        self.parent_receipt = None
        self.parent_reviews = {}
        self.parent_objects = {}
        self.parent_snapshot = {}
        self.fixed_raw = {}
        self.payloads = {}
        self.status = "AUTHENTICATING_INACTIVE_COMPONENT_INPUTS"

    def export(self, action, value):
        try:
            return getattr(self.raw_exporter, action)(value)
        except BaseException as error:
            self.export_errors.append({"action": action, "value": value,
                                       "type": type(error).__name__, "message": str(error)})
            return None

    def read_input(self, relative, expected):
        expected = checked_pin(expected, relative)
        raw = g.read_pinned(self.inputs, relative, expected, expected["bytes"], self.protected_inputs)
        g.write_new(self.evidence / "original-inputs" / g.safe_relative(relative), raw, True)
        return raw

    def validate_parent_receipt(self, receipt):
        p = self.scope["parent_contract"]
        b = self.binding["parent"]
        require(receipt["schema"] == p["acceptance_schema"]
                and receipt["status"] == p["acceptance_status"], "Parent is not a successful25 receipt")
        for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
            require(receipt[key] == b[key], "Parent execution join differs: " + key)
        require(receipt["fresh_module_count"] == 4 and receipt["fresh_full_endpoint_count"] == 5
                and receipt["fresh_explicit_arguments"] == 69
                and receipt["fresh_same_object_replays"] == 4, "Parent acceptance scope differs")
        for key in ("retained_prefix_recompilations", "retained_prefix_replays",
                    "retained_prefix_imported_audit_reruns", "canonical_ledger_entries_added",
                    "provider_requests_by_component", "infrastructure_new_mathematical_credit"):
            require(type(receipt[key]) is int and receipt[key] == 0, "Parent zero-count differs: " + key)
        require(receipt["whole_genuine_ledger_unchanged"] is True
                and receipt["whole_original295_and_R95_archives_retained_inside302"] is True
                and receipt["trace_synthesized"] is False, "Parent custody or ledger contract differs")
        checked_pin(receipt["whole_genuine_current295_ledger"], "whole historical ledger")
        g.require_identity(pin(receipt["whole_genuine_current295_ledger"]),
                           p["genuine_current295_ledger"], "genuine unchanged current295 ledger")
        stages = receipt["current_stage_records"]
        require([r["name"] for r in stages] == p["successful_stage_names"]
                and all(r["status"] == "PASS" for r in stages), "Incomplete successful parent stages")
        for row in stages:
            checked_pin(row["record"], "parent stage " + row["name"])
        require(set(receipt["compiler_observations"]) == {"before-native", "after-native"}
                and all(r["status"] == "EXACT_VERSION_PASSED"
                        for r in receipt["compiler_observations"].values()), "Parent compiler observations differ")
        before, after = receipt["current_object_epoch_before"], receipt["current_object_epoch_after"]
        require(set(before) == set(p["known21_objects"]) and set(after) == set(p["modules"]),
                "Parent21/25 object set differs")
        require(all(after[m] == before[m] for m in before), "Parent changed a retained object epoch")
        for module, expected in p["known21_objects"].items():
            g.require_identity(pin(before[module]), expected, "known R95 object " + module)
        require(set(receipt["fresh_modules"]) == set(p["fresh4_modules"]), "Wrong four parent additions")
        for module, row in receipt["fresh_modules"].items():
            require(row["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
                    and row["object"] == after[module]
                    and row["canonical_replay_key"] is None and row["ledger_written"] is False
                    and row["trace"] is None, "Parent module acceptance differs")
            g.require_identity(pin(row["source"]), p["fresh4_sources"][module], module)
        final = receipt["final_context_records"]
        expected = set(p["exact_text_files"]) | {m.replace(".", "/") + ".olean" for m in p["modules"]}
        require(len(expected) == 60 and set(final) == expected, "Parent complete60 context differs")
        for relative, expected_pin in p["exact_text_files"].items():
            g.require_identity(pin(final[relative]), expected_pin, relative)
        for module, record in after.items():
            checked_pin(record, module)
            require(final[module.replace(".", "/") + ".olean"] == record, "Parent object/context join differs")
        return final

    def prepare(self):
        p = self.scope["parent_contract"]
        b = self.binding["parent"]
        for relative, field in (("parent/continuation-acceptance.json", "acceptance_record"),
                                ("parent/root-admission.json", "root_admission_record"),
                                ("parent/independent-review.json", "independent_review_record")):
            raw = self.read_input(relative, b[field])
            if field == "acceptance_record":
                self.parent_receipt = g.load_json(raw, "genuine successful25 receipt")
            else:
                self.parent_reviews[field] = g.load_json(raw, "pinned actual317 review")
        binding_raw = self.read_input("parent/carrier-binding.json", b["carrier_binding_record"])
        require(binding_raw, "Empty parent carrier binding")
        historical = self.validate_parent_receipt(self.parent_receipt)
        root_review = self.parent_reviews["root_admission_record"]
        peer_review = self.parent_reviews["independent_review_record"]
        require(root_review["schema"] == p["root_admission_schema"]
                and root_review["status"] == p["root_admission_status"]
                and peer_review["schema"] == p["independent_review_schema"]
                and peer_review["status"] == p["independent_review_status"],
                "Actual317 scoped review status differs")
        for field in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
            require(root_review[field] == b[field]
                    and peer_review["original_execution"][field] == b[field],
                    "Actual317 review/execution join differs")
        require(pin(root_review["original_acceptance"]) == pin(b["acceptance_record"])
                and pin(peer_review["original_acceptance_record"]) == pin(b["acceptance_record"])
                and root_review["native_peer"]["index"] == p["root_native_peer_index"],
                "Actual317 review/raw receipt join differs")
        require({name: pin(rec) for name, rec in historical.items()} == root_review["retained_context"]
                and {name: pin(rec) for name, rec in historical.items()} == peer_review["final60_context"],
                "Actual317 full60 review/context join differs")
        self.carrier_path = Path(self.binding["whole_current_carrier_custody"])
        require(self.carrier_path.is_absolute(), "Whole future carrier must be an absolute local path")
        self.carrier_path = g.regular_path(g.root_directory(str(self.carrier_path.parent)),
                                           self.carrier_path.name)
        self.carrier_record = g.file_record(self.carrier_path, b["carrier_record"]["bytes"])
        g.require_identity(self.carrier_record, b["carrier_record"], "whole future carrier")
        require(not self.carrier_path.is_relative_to(self.work), "Whole carrier overlaps output")
        self.runtime_records, runtime_raw, runtime_record = g.runtime_inventory(self.scope, self.runtime)
        g.write_new(self.evidence / "runtime-manifest.original.json", runtime_raw, True)
        require(exact_paths(self.parent_context) == set(historical), "Physical parent60 context differs")
        for relative, record in historical.items():
            raw = g.read_pinned(self.parent_context, relative, pin(record), record["bytes"], self.protected_inputs)
            installed = self.install(relative, raw)
            if relative.endswith(".olean"):
                self.objects[relative[:-6].replace("/", ".")] = installed
            else:
                self.context_fixed[relative] = installed
        for row in self.scope["fixed_input_files"]:
            raw = g.read_pinned(self.package, row["path"], row["record"], row["record"]["bytes"],
                                self.protected_inputs)
            self.fixed_raw[row["path"]] = raw
            g.write_new(self.evidence / "original-component" / g.safe_relative(row["path"]), raw, True)
        for row in self.scope["targets"]:
            source = self.fixed_raw[row["source"]["path"]].decode("utf-8", errors="strict")
            audit = self.fixed_raw[row["audit"]["path"]].decode("utf-8", errors="strict")
            for statement in row["full_statements"]:
                require(source.count(statement["public_header"]) == 1
                        and audit.count(statement["full_header"] + ":= by") == 1,
                        "Literal complete source/audit interface differs")
            capsule = g.load_json(self.fixed_raw[row["capsule"]["path"]], "complete Runtime36 capsule")
            require(capsule["schema"] == "manager82.source35.actual-stage-capsule.v1",
                    "Wrong original Runtime36 capsule")
            entries = capsule["files"]
            require(isinstance(entries, list) and len({r["path"] for r in entries}) == len(entries),
                    "Duplicate capsule member")
            members = {str(g.safe_relative(r["path"])): r for r in entries}
            for member in row["payload_members"]:
                original = members[member["path"]]
                require(original["encoding"] == "base64", "Unexpected capsule payload encoding")
                raw = base64.b64decode(original["content"], validate=True)
                require(base64.b64encode(raw).decode("ascii") == original["content"],
                        "Noncanonical original object payload")
                actual = g.byte_identity(raw)
                g.require_identity(actual, original["identity"], "capsule embedded object identity")
                g.require_identity(actual, member["identity"], "accepted Runtime36 object")
                self.payloads[member["path"]] = raw
        require(len(self.objects) == 25 and len(self.payloads) == 4, "Wrong initial object/payload count")
        self.parent_objects = dict(self.objects)
        self.parent_snapshot = self.context_snapshot()
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "parent25-validation.json", {
            "schema": "p196-r95-parent25-input-validation-v1", "status": "EXACT_PARENT25_AND_RUNTIME_AUTHENTICATED",
            "parent": b, "parent_acceptance_raw_record": b["acceptance_record"],
            "whole_carrier_record": self.carrier_record, "runtime_manifest": runtime_record,
            "historical_context_records": historical, "restored_context_records": self.parent_snapshot,
            "candidate_payloads": {p: g.byte_identity(raw) for p, raw in self.payloads.items()},
            "different_restoration_stat_epoch_expected": True, "runtime36_dependency_substitution": False,
            "provider_requests_by_component": 0, "new_mathematical_credit": 0})

    def install_candidate(self, row):
        require(row["module"] not in self.objects, "Candidate would replace an existing R95 object")
        self.direct_dependencies(row)
        for relative, raw in ((row["context_source"], self.fixed_raw[row["source"]["path"]]),
                              (row["context_audit"], self.fixed_raw[row["audit"]["path"]]),
                              (row["context_ilean"], self.payloads["objects/" + row["context_ilean"]])):
            self.context_fixed[relative] = self.install(relative, raw)
        self.objects[row["module"]] = self.install(
            row["context_object"], self.payloads["objects/" + row["context_object"]])
        self.context_snapshot()

    def interop_stage(self, number, kind, row):
        require(kind in ("replay", "audit"), "No source compilation is supported")
        self.remaining()
        self.protected_unchanged()
        before = self.context_snapshot()
        direct = self.direct_dependencies(row)
        command = ([str(self.checker), "-v", row["module"]] if kind == "replay"
                   else [str(self.lean), *g.FLAGS, "--root=" + str(self.context), row["context_audit"]])
        cap = (self.limits["overall_wall_seconds"] if kind == "replay"
               else self.limits["per_audit_wall_seconds"])
        name = str(number).zfill(2) + "-" + kind
        g.write_json(self.evidence / "stage-inputs" / (name + ".json"), {
            "module": row["module"], "kind": kind, "classification": self.scope["classification"],
            "context_before": before, "direct_dependency_objects": direct,
            "source": row["source"], "audit": row["audit"], "original_capsule": row["capsule"],
            "original_payload_members": row["payload_members"], "full_statements": row["full_statements"],
            "new_mathematical_credit": 0, "source_compilation": False})
        proc, after, axioms, error = None, None, None, None
        try:
            stdout, stderr, proc = self.process(name, command, cap)
            after = self.context_snapshot()
            require(after == before, "Replay/full audit changed any context byte or stat")
            if kind == "audit":
                axioms = g.observed_axioms(stdout + b"\n" + stderr, row["endpoints"], self.scope["allowed_axioms"])
                require(axioms == row["expected_axioms"], "R95 audit axioms differ from actual Runtime36 audit")
            self.protected_unchanged()
            self.remaining()
        except BaseException as failure:
            error = {"type": type(failure).__name__, "message": str(failure)}
        rec = {"schema": "p196-runtime36-r95-object-interoperability-stage-v1",
               "status": "PASS" if error is None else "FAILED", "module": row["module"], "kind": kind,
               "command": command, "process": proc, "context_before": before, "context_after": after,
               "direct_dependency_objects": direct, "observed_axioms": axioms, "error": error,
               "original_Runtime36_capsule": row["capsule"], "new_mathematical_credit": 0,
               "source_compiles": 0, "canonical_replay_key": None, "ledger_written": False, "trace": None}
        path = self.evidence / "stage-results" / (name + ".json")
        g.write_json(path, rec)
        self.stage_records.append({"name": name, "module": row["module"], "kind": kind,
                                   "status": rec["status"], "record": g.file_record(path)})
        self.export("stage", name)
        require(error is None, "R95 interoperability failed; original payloads and raw streams retained: " + name)
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Incomplete mandatory native raw export")
        return axioms

    def run(self):
        self.prepare()
        self.compiler_observation("before-native")
        self.export("process", "compiler-before-native")
        number = 0
        for row in self.scope["targets"]:
            self.install_candidate(row)
            number += 1
            self.interop_stage(number, "replay", row)
            number += 1
            axioms = self.interop_stage(number, "audit", row)
            self.accepted[row["module"]] = {
                "status": "EXISTING_RUNTIME36_OBJECT_REPLAY_AND_FULL_AUDIT_PASSED_IN_R95",
                "source": row["source"], "original_capsule": row["capsule"],
                "original_payloads": row["payload_members"], "object": self.objects[row["module"]],
                "ilean": self.context_fixed[row["context_ilean"]], "audit": row["audit"],
                "full_statements": row["full_statements"], "observed_axioms": axioms,
                "new_mathematical_credit": 0, "canonical_replay_key": None, "ledger_written": False, "trace": None}
        self.compiler_observation("after-native")
        self.export("process", "compiler-after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        require(number == 4 and len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 68,
                "Incomplete two-object/full8/68 interoperability scope")
        require(all(final[p] == r for p, r in self.parent_snapshot.items()),
                "A retained25 context member changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Incomplete mandatory raw native diagnostics")
        self.remaining()
        self.status = "TWO_EXISTING_RUNTIME36_OBJECTS_REPLAYED_AND_FULL8_68_AUDITED_IN_EXACT_R95"
        result = {
            "schema": "p196-runtime36-two-object-r95-interoperability-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "parent_authority": self.binding["parent"], "parent_acceptance_record": self.binding["parent"]["acceptance_record"],
            "runtime_manifest_sha256": self.scope["runtime"]["manifest_sha256"],
            "candidate_modules": self.accepted, "stage_records": self.stage_records,
            "compiler_observations": self.compiler_records, "retained25_objects": self.parent_objects,
            "final27_objects": self.objects, "final68_context_records": final,
            "source_compiles": 0, "object_replays": 2, "full_audit_files": 2, "full_endpoints": 8,
            "explicit_arguments": 68, "new_mathematical_credit": 0, "parent_replays": 0,
            "canonical_keys": None, "canonical_ledger_written": False, "trace_synthesized": False,
            "whole_carrier_retained": self.carrier_record, "whole_genuine_ledger_changed": False,
            "provider_requests_by_component": 0, "aggregate_wall_seconds": time.monotonic() - self.started}
        g.write_json(self.evidence / "interoperability-acceptance.json", result)
        self.export("emit", "interoperability-acceptance.json")
        require(not self.export_errors, "Complete acceptance raw export failed")
        self.remaining()
        return result

    def close_receipt(self, failure):
        result = {"schema": "p196-runtime36-r95-interoperability-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_COMPLETE_INTEROPERABILITY_ACCEPTANCE",
                  "failure": failure, "last_started_stage": self.current_stage,
                  "stage_records": self.stage_records, "completed_candidate_modules": self.accepted,
                  "parent25_validation_completed": bool(self.parent_objects),
                  "raw_export_errors": self.export_errors, "present_objects_are_not_acceptance": True,
                  "source_compiles": 0, "new_mathematical_credit": 0,
                  "provider_requests_by_component": 0, "canonical_ledger_written": False,
                  "aggregate_wall_seconds": time.monotonic() - self.started}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("emit", "attempt-result.json")
        self.export("emit", "parent25-validation.json")
        try:
            self.raw_exporter.collect_existing()
        except BaseException as error:
            self.export_errors.append({"action": "collect_existing", "type": type(error).__name__, "message": str(error)})
        g.write_json(self.evidence / "raw-export-summary.json", {
            "files": self.raw_exporter.completed, "errors": self.export_errors,
            "missing_expected_files": sorted(self.raw_exporter.missing_members),
            "originals_retained": True, "native_acceptance_claimed_by_exporter": False})


def main():
    spec, spec_raw = load_spec()
    if len(sys.argv) == 1 or sys.argv[1:] == ["plan"]:
        print(json.dumps({"state": spec["status"], "counts": spec["counts"],
                          "admitted_parent": spec["admitted_parent"], "future_current": spec["future_current_execution"], "native_ready": False}, sort_keys=True))
        return 0
    require(len(sys.argv) == 3 and sys.argv[1] == "run", "Use plan, or run with a reviewed actual binding file")
    path = Path(sys.argv[2])
    require(path.is_absolute(), "Current binding path must be absolute")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    binding_record, binding_raw = g.file_record(path, spec["limits"]["small_input_bytes"], True)
    binding = g.load_json(binding_raw, "actual Root input binding")
    check_binding(binding, spec)
    controller_path = g.regular_path(HERE, "interoperability.py")
    controller_record = g.file_record(controller_path, spec["limits"]["small_input_bytes"])
    g.require_identity(controller_record, binding["controller_record"], "current component controller")
    spec_path = g.regular_path(HERE, "interop-spec.json")
    spec_record = g.file_record(spec_path, spec["limits"]["small_input_bytes"])
    g.require_identity(spec_record, SPEC, "current immutable component spec")
    gate = Interoperability(spec, spec_raw, binding, binding_raw)
    gate.protected_inputs.update({str(path): binding_record, str(controller_path): controller_record,
                                  str(spec_path): spec_record})
    failure = None
    try:
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        gate.close_receipt(failure)
    require(failure is None and not gate.export_errors, "Interoperability attempt failed; retained evidence is complete")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
