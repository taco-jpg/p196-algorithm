#!/usr/bin/env python3
"""Exact accepted39 source/object restoration and one full13/full12 consumer triple.
No provider calls. No accepted dependency native work. Current binding is external.
"""
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import stat
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ENGINE = {"bytes":47799,"sha256":"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e","git_blob":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"}
EXPORTER = {"bytes":7128,"sha256":"2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6","git_blob":"690777b2d99c3ea6284581dbe5f4f1c423d58e91"}
SPEC = {"bytes":94988,"sha256":"5cb28a7f7ec9f50b01a181386633ec408cb2646a1cdb55dfdaaca95012c6e0c5","git_blob":"27536e0efefdad42b9f2862750c263f943280f0e"}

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

g = local_module("p196_a0_consumer25_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_a0_consumer25_exporter", "helpers/export_stage_bytes.py", EXPORTER)
COUNTS = {"accepted_pairs":39,"accepted_context_objects":39,"accepted_context_files":78,"accepted_sidecar_files":38,"new_source_audit_files":2,"initial_context_objects":39,"initial_context_files":80,"final_context_objects":40,"final_context_files":81,"new_modules":1,"new_endpoints":2,"explicit_arguments":25,"native_stages":3,"accepted_dependency_native_calls":0}
BINDING_KEYS = ["schema","state","supplier_mode","controller_record","scope_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_source_review","current_host_source_review","input_root","runtime_root","host_input_validation_record","physical_transport_record","custody_files","provider_requests_by_component","accepted_dependency_native_calls","current_native_prior_attempts"]
VALIDATION_KEYS = ["schema","status","current_execution","root_host_source_review","accepted38_manifest_record","accepted38_admission_record","accepted38_publication_record","generic399_admission_record","accepted_context_identity","accepted_sidecar_identity","runtime_manifest_record","runtime_core_records","checker_source_commit","all_direct_inputs_authenticated","accepted_source_object_pairs","sidecars_outside_native_context","physical_transport_record","protected_custody_files","accepted_dependency_native_calls","provider_requests_by_component","current_native_attempts","native_acceptance_claimed"]


def pin(record):
    require(isinstance(record, dict), "Missing complete identity")
    git = record.get("git_blob", record.get("computed_git_blob"))
    require(type(record.get("bytes")) is int and record["bytes"] >= 0
            and isinstance(record.get("sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and isinstance(git, str) and re.fullmatch("[0-9a-f]{40}", git),
            "Malformed complete byte identity")
    require("git_blob" not in record or "computed_git_blob" not in record
            or record["git_blob"] == record["computed_git_blob"], "Conflicting Git identity aliases")
    return {"bytes": record["bytes"], "sha256": record["sha256"], "git_blob": git}


def project(records):
    return {path: pin(value) for path, value in records.items()}


def exact_files(root):
    result = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in [*dirs, *names]:
            path = Path(directory) / name
            mode = path.lstat().st_mode
            require(not path.is_symlink() and (stat.S_ISREG(mode) or stat.S_ISDIR(mode)),
                    "Nonregular input or link")
            if stat.S_ISREG(mode):
                result.add(path.relative_to(root).as_posix())
    return result


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 ** 2, {})
    s = g.load_json(raw, "exact fixed consumer25 scope")
    require(s["schema"] == "p196-a0-twelfth-growing-ray-consumer25-native-scope-v1"
            and s["status"] == "INACTIVE_SOURCE_ONLY_ACCEPTED39_IDENTITIES_CURRENT_INPUT_UNBOUND",
            "Wrong consumer25 scope schema/state")
    require(s["counts"] == COUNTS and s["infrastructure"] == []
            and len(s["targets"]) == 1 and len(s["accepted_pairs"]) == 39
            and len(s["accepted_context"]) == 78
            and sum(p.endswith(".olean") for p in s["accepted_context"]) == 39
            and len(s["accepted_sidecar_custody"]) == 38
            and s["direct_input_count"] == 117 and len(s["direct_input_paths"]) == 117,
            "Changed exact39 pair/context/sidecar scope")
    row = s["targets"][0]
    require(row["module"] == "P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion"
            and row["namespace"] == "Direct196Overflow.AZeroTwelfthGrowingRayExclusion"
            and row["endpoints"] == [
                "Direct196Overflow.AZeroTwelfthGrowingRayExclusion.twelfth_front_nongrowing",
                "Direct196Overflow.AZeroTwelfthGrowingRayExclusion.actual_nongrowing_twelfth_from_eleventh"]
            and row["audit_example_arities"] == [13, 12]
            and [f["explicit_arguments"] for f in row["full_statements"]] == [13, 12]
            and row["primary_explicit_arguments"] == 25
            and row["supplemental_statements"] == []
            and row["source_native_acceptance"] is None
            and row["selected_source_native_attempts"] == 0,
            "Changed literal complete full13/full12 statements")
    require(pin(row["source"])["git_blob"] == "83c8c006dca051780069838832fac7f66665802c"
            and pin(row["audit"])["git_blob"] == "3ba9f2c02d782c0d1fa148f42fe5a8f139ee2896",
            "Changed selected source/audit")
    require(s["stage_order"] == [
                {"name": "01_compile_consumer", "kind": "compile", "original_kind": "source"},
                {"name": "02_full13_full12_audit", "kind": "audit", "original_kind": "audit"},
                {"name": "03_default_official_replay", "kind": "replay", "original_kind": "replay"}],
            "Changed plan compile/audit/official-replay order")
    limits = s["limits"]
    require(limits["aggregate_active_seconds"] == 180
            and limits["active_stop_headroom_seconds"] == 0.2
            and limits["sampled_rss_bytes"] == 3 * 1024 ** 3
            and limits["virtual_memory_bytes"] == 8 * 1024 ** 3
            and limits["cleanup_wall_seconds"] == 5
            and limits["sample_interval_seconds"] == 0.05
            and limits["overall_wall_seconds"] == 180 and limits["overall_cpu_seconds"] == 180
            and limits["one_cpu"] is True and limits["threads"] == 1
            and limits["default_stack_unchanged"] is True,
            "Changed original finite active/RSS/AS/cleanup limits")
    require(s["prior_native_costs"] == {"attempts": 0, "active_seconds": 0}
            and s["extra_native_processes"] == 0 and s["compiler_version_processes"] == 0
            and s["support_calls"] == 0 and s["history_calls"] == 0,
            "No accepted native work or extra compiler processes")
    require(s["output_contract"]["success_raw_members"] == 24
            and s["exporter_limits"]["raw_export_max_files"] == 24
            and s["exporter_limits"]["raw_export_chunk_bytes"] == 32768,
            "Changed complete24 original export")
    require(s["binding_keys"] == BINDING_KEYS
            and s["host_input_validation"]["required_fields"] == VALIDATION_KEYS,
            "Changed external binding/input-validation interface")
    for key in ("future_current_execution", "future_physical_transport",
                "future_runtime_authority", "future_native_result", "future_native_acceptance"):
        require(s[key] is None, "Fixed source invents current execution or transport")
    return s, raw


def check_binding(binding, scope):
    require(set(binding) == set(BINDING_KEYS)
            and binding["schema"] == "p196-a0-consumer25-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_EXACT39_AND_RUNTIME_FOR_A0_CONSUMER25"
            and binding["supplier_mode"] == "COPY_EXACT39_NO_ACCEPTED_NATIVE_WORK",
            "Inactive or wrong consumer25 run binding")
    for key in ("source_commit", "base_commit", "root_source_review", "current_host_source_review"):
        require(isinstance(binding.get(key), str) and re.fullmatch("[0-9a-f]{40}", binding[key]),
                "Unbound current " + key)
    require(type(binding["run_id"]) is int and binding["run_id"] > 0
            and type(binding["job_id"]) is int and binding["job_id"] > 0
            and binding["attempt"] == 1
            and os.environ.get("GITHUB_REPOSITORY") == scope["repository"]
            and os.environ.get("GITHUB_SHA") == binding["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "Current native execution/environment differs")
    for key, env in (("workflow_name", "GITHUB_WORKFLOW"), ("job_name", "GITHUB_JOB")):
        require(isinstance(binding[key], str) and binding[key]
                and os.environ.get(env) == binding[key], "Unbound workflow/job")
    require(pin(binding["scope_record"]) == SPEC
            and pin(binding["controller_record"]) == pin(g.file_record(Path(__file__), 2 * 1024 ** 2)),
            "Current selected source identities differ")
    for key in ("input_root", "runtime_root"):
        require(isinstance(binding[key], str) and Path(binding[key]).is_absolute(),
                "Unbound absolute local path")
    require(pin(binding["host_input_validation_record"])["bytes"] > 0
            and pin(binding["physical_transport_record"])["bytes"] > 0,
            "Missing genuine current input/physical-transport authority")
    require(isinstance(binding["custody_files"], list) and len(binding["custody_files"]) <= 8,
            "Unbounded local whole-file custody list")
    require(binding["provider_requests_by_component"] == 0
            and binding["accepted_dependency_native_calls"] == 0
            and binding["current_native_prior_attempts"] == 0,
            "Provider, accepted dependency or prior consumer work not authorized")


class A0TwelfthGrowingConsumer25(g.StandaloneGate):
    def __init__(self, scope, scope_raw, binding, binding_raw):
        check_binding(binding, scope)
        g.WORK_NAME = scope["paths"]["work_directory"]
        super().__init__(scope, scope_raw, binding, binding_raw)
        self.env["NO_COLOR"] = "1"
        self.active_seconds = 0.0
        self.attempted_native_calls = 0
        self.process_records = []
        self.parent_snapshot, self.parent_objects = {}, {}
        self.auxiliary_records = {}
        self.raw_exporter = x.RawStageExporter(g, self.evidence, scope["exporter_limits"])
        self.export_errors = []
        self.input_validation_record = None
        self.runtime_manifest_record = None
        self.status = "AUTHENTICATING_EXACT39_WITH_SEPARATE_SIDECARS"

    def remaining(self):
        left = self.limits["aggregate_active_seconds"] - self.active_seconds
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_used = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        cpu_left = self.limits["overall_cpu_seconds"] - cpu_used
        require(left > self.limits["active_stop_headroom_seconds"],
                "Consumer aggregate active budget exhausted")
        require(cpu_left >= 1, "Consumer measured child CPU envelope exhausted")
        return left, cpu_left

    def export(self, action, member):
        try:
            getattr(self.raw_exporter, action)(member)
        except BaseException as error:
            self.export_errors.append({"action": action, "member": member,
                                      "type": type(error).__name__, "message": str(error)})

    def fixed_authorities(self):
        values = {}
        for role, item in self.scope["authorities"].items():
            raw = g.read_pinned(HERE, item["path"], item, self.limits["small_input_bytes"],
                                self.protected_inputs)
            g.write_new(self.evidence / "fixed-authorities" / (role + ".original.json"), raw, True)
            values[role] = g.load_json(raw, "fixed authority " + role)
        return values

    def prepare(self):
        s = self.scope
        require(exact_files(self.inputs) == set(s["direct_input_paths"]),
                "Direct input files differ from exact117")
        authority = self.fixed_authorities()
        old = authority["accepted38_manifest"]
        require(old["source_count"] == 38 and old["object_file_count"] == 76
                and len(old["records"]) == 38, "Wrong accepted38 manifest")
        approved38, sidecars = {}, {}
        for row in old["records"]:
            base = row["module"].replace(".", "/")
            approved38[base + ".lean"] = pin(row["source"])
            for product in row["objects"]:
                if product["path"].endswith(".olean"):
                    approved38[base + ".olean"] = pin(product)
                else:
                    require(product["path"].endswith(".ilean"), "Unexpected old product")
                    sidecars[base + ".ilean"] = pin(product)
        require(len(approved38) == 76 and len(sidecars) == 38,
                "Exact38 source/object pairs and38 separate sidecars required")
        publication = authority["accepted38_publication_index"]
        require(publication["schema"] == "p196-exact38-data-recovery-publication-v1"
                and publication["selection"]["manifest"] == s["authorities"]["accepted38_manifest"]["git_blob"]
                and publication["selection"]["modules"] == 38
                and publication["selection"]["files"] == 114
                and publication["selection"]["matched_each_size_sha256_and_git_blob"] is True
                and publication["verification"]["native_calls"] == 0
                and publication["verification"]["new_lean_acceptance"] is False,
                "Exact38 data-only publication authority differs")
        for row in publication["selection"]["records"]:
            path = row["module"].replace(".", "/") + "." + row["extension"]
            expected = sidecars[path] if row["extension"] == "ilean" else approved38[path]
            require(expected == {"bytes": row["bytes"], "sha256": row["sha256"],
                                 "git_blob": row["git_blob_identity"]},
                    "Exact38 publication/member identity mismatch")
        require(authority["accepted38_admission"]["schema"] ==
                "ROOT365_A0_LATE_ELEVENTH_TWELFTH_ACTUAL_ADMISSION"
                and authority["accepted38_admission"]["global_resolution"] is False,
                "Wrong fixed historical scoped admission")
        generic = authority["adoption399"]
        gm = "P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"
        gb = gm.replace(".", "/")
        require(generic["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"
                and gm in generic["accepted_modules"], "Missing genuine generic399 admission")
        approved = dict(approved38)
        approved[gb + ".lean"] = pin(generic["accepted_context"][gb + ".lean"])
        approved[gb + ".olean"] = pin(generic["accepted_context"][gb + ".olean"])
        require(approved[gb + ".lean"]["git_blob"] == "1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"
                and approved[gb + ".olean"]["git_blob"] == "c8b6795efb31e5be4b10d73fafafc27c185ab55f"
                and project(s["accepted_context"]) == approved
                and project(s["accepted_sidecar_custody"]) == sidecars,
                "Exact accepted39 or separate sidecar selection differs")
        plan = authority["plan"]
        require(plan["source_calls"] == plan["audit_calls"] == plan["official_replays"] == 1
                and plan["support_calls"] == plan["history_calls"] == plan["actual_calls"] == 0
                and plan["public_arities"] == [13, 12]
                and [r["id"] for r in plan["jobs"]] == [r["name"] for r in s["stage_order"]],
                "Original consumer-only plan differs")
        validation_raw = g.read_pinned(self.inputs, "authority/host-input-validation.json",
                                      self.binding["host_input_validation_record"],
                                      self.limits["small_input_bytes"], self.protected_inputs)
        validation = g.load_json(validation_raw, "current exact39 input validation")
        require(set(validation) == set(VALIDATION_KEYS)
                and validation["schema"] == s["host_input_validation"]["schema"]
                and validation["status"] == s["host_input_validation"]["status"],
                "Unbound physical input validation")
        execution = {k: self.binding[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt")}
        require(validation["current_execution"] == execution
                and validation["root_host_source_review"] == self.binding["current_host_source_review"],
                "Current input validation execution/source differs")
        for field, role in (("accepted38_manifest_record", "accepted38_manifest"),
                            ("accepted38_admission_record", "accepted38_admission"),
                            ("accepted38_publication_record", "accepted38_publication_index"),
                            ("generic399_admission_record", "adoption399")):
            require(pin(validation[field]) == pin(s["authorities"][role]),
                    "Current copy authority differs: " + field)
        require(project(validation["accepted_context_identity"]) == approved
                and project(validation["accepted_sidecar_identity"]) == sidecars
                and validation["accepted_source_object_pairs"] == 39
                and validation["sidecars_outside_native_context"] == 38
                and validation["all_direct_inputs_authenticated"] is True
                and validation["accepted_dependency_native_calls"] == 0
                and validation["provider_requests_by_component"] == 0
                and validation["current_native_attempts"] == 0
                and validation["native_acceptance_claimed"] is False,
                "Current copy scope or no-native qualification differs")
        require(pin(validation["physical_transport_record"]) == pin(self.binding["physical_transport_record"])
                and validation["protected_custody_files"] == self.binding["custody_files"],
                "Physical transport identity/custody differs")
        for item in self.binding["custody_files"]:
            require(set(item) == {"path", "record", "role"}
                    and isinstance(item["path"], str) and Path(item["path"]).is_absolute()
                    and isinstance(item["role"], str) and item["role"], "Malformed local custody file")
            proposed = Path(item["path"])
            path = g.regular_path(g.root_directory(str(proposed.parent)), proposed.name)
            require(not path.is_relative_to(self.work)
                    and not self.work.is_relative_to(path)
                    and 0 < pin(item["record"])["bytes"] <= self.limits["carrier_max_bytes"],
                    "Whole custody file overlaps native work or exceeds bound")
            observed = g.file_record(path, self.limits["carrier_max_bytes"])
            g.require_identity(observed, pin(item["record"]), "whole externally authorized custody")
            self.protected_inputs[str(path)] = observed
        self.runtime_records, runtime_raw, runtime_id = g.runtime_inventory(s, self.runtime, full=True)
        g.write_new(self.evidence / "runtime-manifest.original.json", runtime_raw, True)
        require(pin(validation["runtime_manifest_record"]) == pin(runtime_id)
                and validation["checker_source_commit"] == s["runtime"]["checker_commit"],
                "Current approved runtime manifest/checker authority differs")
        cores = {}
        for core in s["runtime"]["required_original_core"]:
            actual = self.runtime_records[core["relative_path"]]
            g.require_identity(actual, pin(core), "exact original runtime core " + core["role"])
            cores[core["role"]] = pin(actual)
        require(project(validation["runtime_core_records"]) == cores,
                "Current exact original runtime core identities differ")
        self.runtime_manifest_record = runtime_id
        runtime_receipt = {"schema": "p196-a0-consumer25-original-runtime-validation-v1",
                           "status": "EXACT_R95_TREE_AND_ORIGINAL_RUNTIME36_CORE_BYTES_AUTHENTICATED",
                           "manifest_record": runtime_id, "core_records": cores,
                           "checker_source_commit": s["runtime"]["checker_commit"],
                           "compiler_version_processes": 0, "tool_builds": 0,
                           "compatibility_inferred": False}
        g.write_json(self.evidence / "runtime-original-validation.json", runtime_receipt)
        self.export("required", "runtime-original-validation.json")
        for path, expected in approved.items():
            raw = g.read_pinned(self.inputs, "context/" + path, expected,
                                self.limits["per_output_file_bytes"], self.protected_inputs)
            installed = self.install(path, raw)
            g.require_identity(installed, expected, "exact accepted pair copy " + path)
            if path.endswith(".olean"):
                self.objects[path[:-6].replace("/", ".")] = installed
            else:
                self.context_fixed[path] = installed
        for path, expected in sidecars.items():
            raw = g.read_pinned(self.inputs, "sidecars/" + path, expected,
                                self.limits["per_output_file_bytes"], self.protected_inputs)
            copied = self.evidence / "accepted-sidecars" / g.safe_relative(path)
            g.write_new(copied, raw, True)
            self.protected_inputs[str(copied)] = g.file_record(copied)
        self.parent_snapshot = self.context_snapshot()
        self.parent_objects = dict(self.objects)
        require(len(self.parent_snapshot) == 78 and len(self.objects) == 39,
                "Accepted39/78 restoration differs")
        row = s["targets"][0]
        for key, destination in (("source", row["context_source"]), ("audit", row["context_audit"])):
            raw = g.read_pinned(HERE, row[key]["path"], row[key], self.limits["small_input_bytes"],
                                self.protected_inputs)
            text = raw.decode("utf-8", errors="strict")
            require("sorry" not in text and re.search(r"(?m)^\s*(axiom|unsafe)\b", text) is None,
                    "Unapproved selected source placeholder")
            self.context_fixed[destination] = self.install(destination, raw)
        source_text = (self.context / row["context_source"]).read_text(encoding="utf-8")
        audit_text = (self.context / row["context_audit"]).read_text(encoding="utf-8")
        require(re.findall(r"(?m)^import (.+)$", source_text) == row["imports"]
                and re.findall(r"(?m)^import (.+)$", audit_text) == [row["module"]]
                and re.findall(r"(?m)^#print axioms (.+)$", source_text) == row["source_query_tokens"]
                and re.findall(r"(?m)^#print axioms (.+)$", audit_text) == row["audit_query_tokens"],
                "Source/audit import or query text differs")
        for statement in row["full_statements"]:
            require(source_text.count(statement["public_header"] + " := by") == 1
                    and audit_text.count(statement["full_block"]) == 1,
                    "Complete exact public type or imported full caller differs")
        initial = self.context_snapshot()
        require(len(initial) == 80 and len(self.objects) == 39, "Initial39/80 differs")
        self.input_validation_record = g.byte_identity(validation_raw)
        self.protected_unchanged(full=True)
        receipt = {"schema": "p196-a0-consumer25-exact39-parent-validation-v1",
                   "status": "EXACT39_PAIRS_AND38_SEPARATE_SIDECARS_RESTORED",
                   "current_execution": execution, "input_validation_record": self.input_validation_record,
                   "accepted38_manifest_record": s["authorities"]["accepted38_manifest"],
                   "accepted38_admission_record": s["authorities"]["accepted38_admission"],
                   "accepted38_publication_record": s["authorities"]["accepted38_publication_index"],
                   "generic399_admission_record": s["authorities"]["adoption399"],
                   "accepted_context_identity": approved, "accepted_sidecar_identity": sidecars,
                   "restored_context_epoch": self.parent_snapshot,
                   "restored_object_epoch": self.parent_objects, "initial_context_epoch": initial,
                   "runtime_manifest_record": runtime_id, "runtime_core_records": cores,
                   "accepted_dependency_native_calls": 0, "sidecar_context_installations": 0,
                   "provider_requests_by_component": 0, "physical_transport_record": validation["physical_transport_record"],
                   "canonical_ledger_written": False}
        g.write_json(self.evidence / "a0-consumer25-parent-validation.json", receipt)
        self.export("required", "a0-consumer25-parent-validation.json")
        self.before_context = initial
        self.status = "PREPARED_EXACT39"

    def sample_owned_group_rss(self, pgid):
        total = 0
        entries = list(Path("/proc").iterdir())
        require(len(entries) <= self.limits["process_scan_max_entries"],
                "Process table exceeds bounded RSS sampler")
        page = os.sysconf("SC_PAGE_SIZE")
        require(type(page) is int and page > 0, "Missing page size for actual RSS sampler")
        for path in entries:
            if not path.name.isdecimal():
                continue
            try:
                raw = (path / "stat").read_text(encoding="ascii", errors="strict")
            except (FileNotFoundError, ProcessLookupError):
                continue
            close = raw.rfind(")")
            require(close >= 0, "Malformed process stat record")
            fields = raw[close + 2:].split()
            require(len(fields) > 21, "Truncated process stat record")
            if int(fields[2]) == pgid:
                pages = int(fields[21])
                require(pages >= 0, "Negative RSS page count")
                total += pages * page
        return total

    def process(self, name, command, stage_limit):
        wall, cpu = self.remaining()
        timeout = min(wall - self.limits["active_stop_headroom_seconds"], stage_limit)
        require(timeout > 0, "No active budget left for current call")
        self.attempted_native_calls += 1
        stage = self.evidence / "stages" / name
        stage.mkdir(parents=True, exist_ok=False)
        out_path, err_path = stage / "stdout.bin", stage / "stderr.bin"
        started = time.monotonic()
        previous = {}
        proc = None
        timed = False
        interrupted = None
        overflow = False
        returncode = None
        failure = None
        cleanup_error = None
        residual_group = False
        rss_exceeded = False
        sampled_rss_peak = 0
        rss_samples = 0
        cleanup_started = None
        self.current_stage = name
        start = {"schema": "p196-original18-owned-stage-start-v1", "status": "STARTED",
                 "name": name, "command": command, "cwd": str(self.context),
                 "environment": self.env, "timeout_seconds": timeout,
                 "overall_remaining_seconds": wall, "cpu_remaining_seconds": cpu,
                 "cpu_affinity": [self.cpu], "virtual_memory_bytes": self.limits["virtual_memory_bytes"],
                 "default_stack_unchanged": True, "source_commit": self.binding["source_commit"],
                 "raw_stdout": "stdout.bin", "raw_stderr": "stderr.bin",
                 "aggregate_active_seconds_before": self.active_seconds,
                 "aggregate_active_limit_seconds": self.limits["aggregate_active_seconds"],
                 "active_stop_headroom_seconds": self.limits["active_stop_headroom_seconds"],
                 "sampled_rss_limit_bytes": self.limits["sampled_rss_bytes"],
                 "rss_sample_interval_seconds": self.limits["sample_interval_seconds"],
                 "cleanup_limit_seconds": self.limits["cleanup_wall_seconds"]}
        g.write_json(stage / "started.json", start)

        def group_alive():
            if proc is None:
                return False
            try:
                os.killpg(proc.pid, 0)
                return True
            except ProcessLookupError:
                return False

        def kill_group():
            if proc is not None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

        def interrupt(signum, frame):
            nonlocal interrupted
            interrupted = signum
            kill_group()
            raise RuntimeError("Owned native group interrupted by signal " + str(signum))

        try:
            previous = {s: signal.getsignal(s) for s in (signal.SIGINT, signal.SIGTERM)}
            for sig in previous:
                signal.signal(sig, interrupt)
            with out_path.open("xb") as stdout, err_path.open("xb") as stderr:
                try:
                    inherited_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                    try:
                        proc = subprocess.Popen(command, cwd=self.context, env=self.env,
                                                stdout=stdout, stderr=stderr, start_new_session=True,
                                                preexec_fn=lambda: self.child_limits(cpu, inherited_mask))
                    finally:
                        # Any pending signal is delivered only after the owned PID is available.
                        signal.pthread_sigmask(signal.SIG_SETMASK, inherited_mask)
                    while proc.poll() is None:
                        sampled = self.sample_owned_group_rss(proc.pid)
                        sampled_rss_peak = max(sampled_rss_peak, sampled)
                        rss_samples += 1
                        if sampled > self.limits["sampled_rss_bytes"]:
                            rss_exceeded = True
                            kill_group()
                            break
                        left = timeout - (time.monotonic() - started)
                        if left <= 0:
                            timed = True
                            kill_group()
                            break
                        if stdout.tell() > self.limits["per_stream_bytes"] or stderr.tell() > self.limits["per_stream_bytes"]:
                            overflow = True
                            kill_group()
                            break
                        time.sleep(min(self.limits["sample_interval_seconds"], left))
                    if proc.poll() is not None and group_alive():
                        residual_group = True
                finally:
                    cleanup_started = time.monotonic()
                    # Cleanup is unconditional even if the process leader has already exited.
                    for sig in previous:
                        signal.signal(sig, signal.SIG_IGN)
                    kill_group()
                    deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]
                    if proc is not None:
                        try:
                            proc.wait(timeout=max(0.01, deadline - time.monotonic()))
                            returncode = proc.returncode
                        except subprocess.TimeoutExpired:
                            cleanup_error = "Owned process did not reap within cleanup bound"
                    while group_alive() and time.monotonic() < deadline:
                        kill_group()
                        time.sleep(0.02)
                    if group_alive():
                        cleanup_error = "Owned process group survived cleanup"
                    stdout.flush()
                    stderr.flush()
                    os.fsync(stdout.fileno())
                    os.fsync(stderr.fileno())
        except BaseException as error:
            failure = {"type": type(error).__name__, "message": str(error)}
        finally:
            kill_group()
            for sig, handler in previous.items():
                signal.signal(sig, handler)
        stopped = cleanup_started if cleanup_started is not None else time.monotonic()
        active_elapsed = stopped - started
        self.active_seconds += active_elapsed
        cleanup_elapsed = time.monotonic() - stopped
        if self.active_seconds > self.limits["aggregate_active_seconds"]:
            timed = True
        if cleanup_elapsed > self.limits["cleanup_wall_seconds"]:
            cleanup_error = "Owned cleanup exceeded exact plan bound"
        if out_path.exists() and out_path.stat().st_size > self.limits["per_stream_bytes"]:
            overflow = True
        if err_path.exists() and err_path.stat().st_size > self.limits["per_stream_bytes"]:
            overflow = True
        stdout_record = g.file_record(out_path, self.limits["per_output_file_bytes"]) if out_path.exists() else None
        stderr_record = g.file_record(err_path, self.limits["per_output_file_bytes"]) if err_path.exists() else None
        complete = not timed and interrupted is None and not overflow and not rss_exceeded and cleanup_error is None
        raw_out = out_path.read_bytes() if complete and out_path.exists() else b""
        raw_err = err_path.read_bytes() if complete and err_path.exists() else b""
        warning = False
        if complete:
            combined = raw_out.decode("utf-8", errors="replace") + "\n" + raw_err.decode("utf-8", errors="replace")
            warning = bool(re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry", combined))
        passed = returncode == 0 and complete and failure is None and not warning and not residual_group
        rec = {**start, "schema": "p196-original18-owned-stage-result-v1",
               "status": "PASS" if passed else "FAILED",
               "returncode": returncode, "timed_out": timed, "interrupted_signal": interrupted,
               "stream_limit_exceeded": overflow, "raw_streams_complete": complete,
               "residual_group_after_leader_exit": residual_group,
               "cleanup_error": cleanup_error, "failure": failure, "warning_seen": warning,
               "stdout": stdout_record, "stderr": stderr_record,
               "elapsed_seconds": time.monotonic() - started,
               "aggregate_wall_seconds": time.monotonic() - self.started,
               "active_seconds": active_elapsed, "cleanup_seconds": cleanup_elapsed,
               "aggregate_active_seconds": self.active_seconds,
               "sampled_rss_peak_bytes": sampled_rss_peak, "rss_samples": rss_samples,
               "rss_limit_exceeded": rss_exceeded, "native_process_started": proc is not None}
        self.process_records.append(rec)
        g.write_json(stage / "process-result.json", rec)
        print("A0_CONSUMER25_PROCESS " + json.dumps({"name": name, "status": rec["status"],
                                                "returncode": returncode,
                                                "stdout": stdout_record, "stderr": stderr_record}), flush=True)
        require(passed, "Native process failed; exact raw/partial streams are retained: " + name)
        return raw_out, raw_err, rec


    def auxiliary_products(self, kind, stage_name):
        if kind == "replay":
            return {}
        auxiliary = self.scope["auxiliary_products"]
        names = (("consumer_ilean", auxiliary["compile_ilean"]),) if kind == "compile" else (
            ("audit_olean", auxiliary["audit_olean"]), ("audit_ilean", auxiliary["audit_ilean"]))
        records = {}
        for role, relative in names:
            path = self.evidence / g.safe_relative(relative)
            records[role] = g.file_record(path, self.limits["per_output_file_bytes"]) if path.exists() else None
        receipt = {"schema": "p196-a0-consumer25-auxiliary-products-v1", "stage": stage_name,
                   "products": records, "native_context_installations": 0,
                   "mathematical_acceptance_claimed": False}
        g.write_json(self.evidence / "auxiliary-products" / (stage_name + ".json"), receipt)
        self.auxiliary_records[stage_name] = receipt
        return records

    def stage(self, number, kind, row, classification):
        self.remaining()
        self.protected_unchanged()
        declared = self.scope["stage_order"][number - 1]
        require(kind == declared["kind"] and classification == "NEW_SOURCE"
                and row == self.scope["targets"][0], "Only the exact consumer triple is allowed")
        name = declared["name"]
        before = self.context_snapshot()
        module = row["module"]
        direct = self.direct_dependencies(row)
        aux = self.scope["auxiliary_products"]
        if kind == "compile":
            require(module not in self.objects, "Refusing to compile any existing object")
            sidecar = self.evidence / g.safe_relative(aux["compile_ilean"])
            sidecar.parent.mkdir(parents=True, exist_ok=False)
            command = [str(self.lean), "-DwarningAsError=true", "-DElab.async=false",
                       "-o", str(self.context / row["context_object"]), "-i", str(sidecar),
                       row["context_source"]]
        elif kind == "audit":
            require(module in self.objects and len(self.stage_records) == 1
                    and self.stage_records[0]["status"] == "PASS",
                    "Imported full audit requires the exact completed consumer compile")
            object_path = self.evidence / g.safe_relative(aux["audit_olean"])
            sidecar = self.evidence / g.safe_relative(aux["audit_ilean"])
            object_path.parent.mkdir(parents=True, exist_ok=False)
            command = [str(self.lean), "-DwarningAsError=true", "-DElab.async=false",
                       "-o", str(object_path), "-i", str(sidecar), row["context_audit"]]
        else:
            require(kind == "replay" and module in self.objects
                    and len(self.stage_records) == 2
                    and all(r["status"] == "PASS" for r in self.stage_records),
                    "Official replay requires the exact completed compile/full audit")
            command = [str(self.checker), "--verbose", module]
        g.write_json(self.evidence / "stage-inputs" / (name + ".json"), {
            "module": module, "classification": classification, "kind": kind,
            "original_plan_job": name, "context_before": before,
            "direct_dependency_objects": direct, "source": self.context_fixed[row["context_source"]],
            "full_interface_count": 2 if kind == "audit" else None,
            "new_mathematical_credit": None})
        stdout, stderr, process_receipt = b"", b"", None
        after, axioms, failure, aux_records = None, None, None, {}
        try:
            stdout, stderr, process_receipt = self.process(name, command, self.limits["aggregate_active_seconds"])
            after = self.context_snapshot(module if kind == "compile" else None)
            require(all(after[path] == old for path, old in before.items()),
                    "Existing source/object epoch changed during consumer stage")
            if kind == "compile":
                path = self.context / g.safe_relative(row["context_object"])
                require(after[row["context_object"]]["bytes"] > 0, "Consumer object absent or empty")
                axioms = g.observed_axioms(stdout + b"\n" + stderr, row["source_axiom_endpoints"],
                                          self.scope["allowed_axioms"])
                path.chmod(0o444)
                self.objects[module] = g.file_record(path)
                after = self.context_snapshot()
            elif kind == "audit":
                axioms = g.observed_axioms(stdout + b"\n" + stderr, row["audit_axiom_endpoints"],
                                          self.scope["allowed_axioms"])
                require(after == before, "Imported audit changed the strict source/object context")
            else:
                require(after == before, "Official replay changed its object or dependencies")
            if kind != "replay":
                expected = ([aux["compile_ilean"]] if kind == "compile"
                            else [aux["audit_olean"], aux["audit_ilean"]])
                actual_products = exact_files(self.evidence / "auxiliary-products" / name)
                expected_products = {Path(p).relative_to(Path("auxiliary-products") / name).as_posix()
                                     for p in expected}
                require(actual_products == expected_products, "Auxiliary product set differs")
                for relative in expected:
                    path = self.evidence / g.safe_relative(relative)
                    require(g.file_record(path)["bytes"] > 0, "Empty required auxiliary product")
                    path.chmod(0o444)
                    self.protected_inputs[str(path)] = g.file_record(path)
            self.protected_unchanged()
        except BaseException as error:
            failure = {"type": type(error).__name__, "message": str(error)}
        finally:
            if kind != "replay":
                try:
                    aux_records = self.auxiliary_products(kind, name)
                except BaseException as error:
                    if failure is None:
                        failure = {"type": type(error).__name__, "message": str(error)}
        receipt = {"schema": "p196-a0-consumer25-native-stage-v1",
                   "status": "PASS" if failure is None else "FAILED",
                   "module": module, "classification": classification, "kind": kind,
                   "original_plan_job": name, "command": command, "process": process_receipt,
                   "context_before": before, "context_after": after,
                   "direct_dependency_objects": direct, "observed_axioms": axioms,
                   "auxiliary_products": aux_records, "error": failure,
                   "canonical_replay_key": None, "ledger_written": False,
                   "trace_synthesized": False, "accepted_dependency_native_calls": 0}
        path = self.evidence / "stage-results" / (name + ".json")
        g.write_json(path, receipt)
        self.stage_records.append({"name": name, "module": module, "kind": kind,
                                   "classification": classification, "status": receipt["status"],
                                   "record": g.file_record(path)})
        require(failure is None, "Consumer stage rejected; complete original/partial evidence retained: " + name)
        return axioms

    def measured_costs(self):
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        return {"aggregate_active_seconds": self.active_seconds,
                "aggregate_measured_child_cpu_seconds": cpu,
                "active_cap_seconds": self.limits["aggregate_active_seconds"],
                "sampled_rss_limit_bytes": self.limits["sampled_rss_bytes"],
                "address_space_limit_bytes": self.limits["virtual_memory_bytes"],
                "cleanup_limit_seconds_per_call": self.limits["cleanup_wall_seconds"],
                "attempted_consumer_calls": self.attempted_native_calls,
                "prior_consumer_attempts": 0, "accepted_dependency_native_calls": 0}

    def run(self):
        self.prepare()
        row = self.scope["targets"][0]
        observed = {}
        for number, declared in enumerate(self.scope["stage_order"], 1):
            try:
                observed[declared["kind"]] = self.stage(number, declared["kind"], row, "NEW_SOURCE")
            finally:
                self.export("stage", declared["name"])
                if declared["kind"] != "replay":
                    self.export("required", "auxiliary-products/" + declared["name"] + ".json")
        require(observed["compile"] == observed["audit"], "Complete source/full-audit axiom maps differ")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        require(len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records)
                and self.attempted_native_calls == 3 and len(self.objects) == 40 and len(final) == 81,
                "Incomplete exact consumer full13/full12 triple or strict40/81 context")
        require(all(final[path] == old for path, old in self.parent_snapshot.items())
                and all(self.objects[module] == old for module, old in self.parent_objects.items()),
                "Accepted39 context/object epoch changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Original export is incomplete")
        require(self.active_seconds <= 180, "Aggregate active consumer budget exceeded")
        require(self.measured_costs()["aggregate_measured_child_cpu_seconds"] <= 180,
                "Conservative one-CPU consumer envelope exceeded")
        self.accepted[row["module"]] = {
            "status": "EXACT_SOURCE_FULL13_FULL12_AUDIT_SAME_OBJECT_OFFICIAL_REPLAY_ACCEPTED",
            "source": pin(row["source"]), "object": self.objects[row["module"]],
            "endpoints": row["endpoints"], "full_statements": row["full_statements"],
            "full_audit_example_count": 2, "explicit_arguments": 25,
            "source_observed_axioms": observed["compile"], "observed_axioms": observed["audit"],
            "canonical_replay_key": None, "ledger_written": False}
        self.status = "A0_CONSUMER25_COMPLETE_TWO_ENDPOINTS_ACCEPTED"
        receipt = {"schema": "p196-a0-consumer25-scoped-acceptance-v1", "status": self.status,
                   "current_execution": {k: self.binding[k] for k in
                                         ("source_commit", "base_commit", "run_id", "job_id", "attempt")},
                   "controller_record": self.binding["controller_record"], "scope_record": SPEC,
                   "input_validation_record": self.input_validation_record,
                   "physical_transport_record": self.binding["physical_transport_record"],
                   "accepted_parent_objects": self.parent_objects,
                   "accepted_parent_context": self.parent_snapshot,
                   "initial_context": self.before_context, "final_context": final,
                   "accepted_fresh_modules": self.accepted, "completed_stage_records": self.stage_records,
                   "auxiliary_records": self.auxiliary_records, "runtime_manifest_record": self.runtime_manifest_record,
                   "counts": COUNTS, "stage_order": self.scope["stage_order"],
                   "native_costs": self.measured_costs(), "source_namespace": row["namespace"],
                   "source_and_audit_bytes_unchanged": True, "accepted_dependency_native_calls": 0,
                   "compiler_version_processes": 0, "provider_requests_by_component": 0,
                   "canonical_ledger_written": False, "new_global_resolution": False}
        g.write_json(self.evidence / "a0-consumer25-acceptance.json", receipt)
        self.export("required", "a0-consumer25-acceptance.json")
        return receipt

    def close_receipt(self, failure):
        present = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists():
                try:
                    present[row["module"]] = g.file_record(path, self.limits["per_output_file_bytes"])
                except BaseException as error:
                    present[row["module"]] = {"unverified_partial": True,
                                             "error": type(error).__name__ + ": " + str(error)}
        status = self.status if failure is None else "FAILED_NO_A0_CONSUMER25_ACCEPTANCE"
        result = {"schema": "p196-a0-consumer25-attempt-v1", "status": status,
                  "current_execution": {k: self.binding[k] for k in
                                        ("source_commit", "base_commit", "run_id", "job_id", "attempt")},
                  "last_started_stage": self.current_stage, "failure": failure,
                  "counts": COUNTS, "accepted_fresh_modules": self.accepted,
                  "present_fresh_objects": present, "completed_stage_records": self.stage_records,
                  "process_records": self.process_records, "auxiliary_records": self.auxiliary_records,
                  "input_validation_record": self.input_validation_record,
                  "native_costs": self.measured_costs(), "accepted_dependency_native_calls": 0,
                  "compiler_version_processes": 0, "provider_requests_by_component": 0,
                  "raw_export_errors": list(self.export_errors),
                  "completed_prefix_requires_separate_root_and_peer_admission": True,
                  "partial_objects_are_not_acceptance": True, "canonical_ledger_written": False}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("required", "attempt-result.json")
        summary = self.raw_exporter.collect_existing()
        g.write_json(self.evidence / "raw-export-summary.json", summary)
        print("A0_CONSUMER25_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "aggregate_active_seconds": self.active_seconds,
            "accepted_dependency_native_calls": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)
        if failure is None:
            require(not self.export_errors and not self.raw_exporter.missing_members
                    and len(self.raw_exporter.completed) == 24,
                    "Successful consumer original export is not complete24")


def main():
    require(len(sys.argv) == 2, "Usage: a0_twelfth_consumer25.py /absolute/root-bound-binding.json")
    scope, scope_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, raw = g.file_record(path, 1024 ** 2, True)
    binding = g.load_json(raw, "Root-bound exact39 consumer execution")
    check_binding(binding, scope)
    gate, failure = None, None
    try:
        gate = A0TwelfthGrowingConsumer25(scope, scope_raw, binding, raw)
        g.write_new(gate.evidence / "binding.root.original.json", raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            try:
                gate.close_receipt(failure)
            except BaseException as error:
                if failure is None:
                    failure = {"type": type(error).__name__, "message": str(error)}
                print("A0_CONSUMER25_CLOSE_FAILURE " + json.dumps({
                    "type": type(error).__name__, "message": str(error)}, sort_keys=True), flush=True)
    if failure is not None:
        print("A0_CONSUMER25_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
