#!/usr/bin/env python3
"""Inactive audit-only completion of the exact original356 Oldest source and replay."""
import hashlib
from decimal import Decimal, ROUND_CEILING
import resource
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import time
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ENGINE = {"bytes":47799,"sha256":"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e","git_blob":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"}
EXPORTER = {"bytes":7128,"sha256":"2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6","git_blob":"690777b2d99c3ea6284581dbe5f4f1c423d58e91"}
RUNTIME_HELPER = {"bytes":63641,"sha256":"ecd676641210abc33ee21981c1dfbf8a614ca1e5c703d9b765788466def6a250","git_blob":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"}
SPEC = {"bytes":132418,"sha256":"1e567dd472fd4f9c997776778d8a875dba2e4dd9abe1bc0003f7e9256b7add85","git_blob":"164b834247ad4e7163eb16ce0d80c6c763670dd0"}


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

g = local_module("p196_original18_oldest_audit_resume_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_original18_oldest_audit_resume_exporter", "helpers/export_stage_bytes.py", EXPORTER)
h = local_module("p196_original18_oldest_audit_resume_runtime", "helpers/exact_r95.py", RUNTIME_HELPER)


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


g.WORK_NAME = "p196-original18-oldest-audit-resume"


def projection(records):
    return {name: pin(record) for name, record in records.items()}


def process_pass(record, name, source):
    require(record["schema"] == "p196-original18-owned-stage-result-v1"
            and record["name"] == name and record["source_commit"] == source
            and record["status"] == "PASS" and record["returncode"] == 0,
            "Original native process did not pass")
    for flag in ("timed_out", "stream_limit_exceeded", "residual_group_after_leader_exit", "warning_seen"):
        require(record[flag] is False, "Original process flag differs: " + flag)
    require(record["raw_streams_complete"] is True
            and record["interrupted_signal"] is None and record["cleanup_error"] is None
            and record["failure"] is None, "Incomplete original process")


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    scope = g.load_json(raw, "fixed original356 audit-only scope")
    require(scope["schema"] == "p196-original18-oldest-audit-resume-spec-v1"
            and len(scope["targets"]) == 1 and scope["infrastructure"] == [],
            "Wrong audit-only scope")
    row = scope["targets"][0]
    require(row["module"] == "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile"
            and len(row["full_statements"]) == 1
            and row["full_statements"][0]["explicit_arguments"] == 18,
            "Changed complete Oldest endpoint")
    require(row["source"]["git_blob"] == "9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"
            and row["audit"]["git_blob"] == "6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea"
            and scope["original356"]["failed_audit"]["git_blob"] ==
                "f8550ed8b47a98f846aef6e4bf49f6e6763fd44a",
            "Changed source or two-open audit repair")
    require(scope["counts"] == {
        "pending_audit_modules": 1, "full_endpoints": 1, "explicit_arguments": 18,
        "source_compiles": 0, "same_object_replays": 0, "full_imported_audits": 1,
        "native_stages": 1, "restored_objects": 34, "restored_context_files": 89,
        "prior_fully_accepted_objects": 33, "compiled_replayed_audit_pending_objects": 1,
        "new_object_files": 0, "audit_file_replacements": 1, "source_file_replacements": 0,
        "final_context_objects": 34, "final_context_files": 89,
        "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
        "accepted_dependency_audit_reruns": 0, "canonical_ledger_entries_added": 0},
        "Changed exact audit-only counts")
    require(scope["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and scope["prior_native_costs"] == {"wall_seconds": 1000, "cpu_seconds": 894}
            and scope["limits"]["overall_wall_seconds"] == 1800
            and scope["limits"]["overall_cpu_seconds"] == 1800,
            "Changed cumulative original group budget")
    require(len(scope["original_context_projection"]) == 89
            and sum(p.endswith(".olean") for p in scope["original_context_projection"]) == 34
            and len(scope["original_files"]) == 64
            and len({r["member"] for r in scope["original_files"]}) == 64,
            "Incomplete original context or original64")
    expected = dict(scope["original_context_projection"])
    expected[row["context_audit"]] = pin(row["audit"])
    require(expected == scope["revised_context_projection"],
            "Only the audit is permitted to change in the restored epoch")
    return scope, raw


def check_binding(binding, scope):
    require(binding["schema"] == "p196-original18-oldest-audit-resume-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT356_AUDIT_ONLY"
            and binding["supplier_mode"] == "RESTORE34_CURRENT356_RUN_ONLY_CORRECTED_FULL18_AUDIT",
            "Inactive: current execution and parent authority must be bound")
    for field in ("source_commit", "base_commit", "root_input_review"):
        require(isinstance(binding[field], str) and re.fullmatch("[0-9a-f]{40}", binding[field]),
                "Unbound current " + field)
    require(type(binding["run_id"]) is int and binding["run_id"] > 0
            and type(binding["job_id"]) is int and binding["job_id"] > 0
            and binding["attempt"] == 1, "Unbound current run/job")
    require(os.environ.get("GITHUB_REPOSITORY") == scope["repository"]
            and os.environ.get("GITHUB_SHA") == binding["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
            and os.environ.get("GITHUB_WORKFLOW") == binding["workflow_name"]
            and os.environ.get("GITHUB_JOB") == binding["job_name"],
            "Current hosted identity differs")
    require(valid_pin(binding["scope_record"], "scope") == SPEC
            and pin(g.file_record(HERE / "original18_oldest_audit_resume.py", 256 * 1024)) ==
                valid_pin(binding["controller_record"], "controller"), "Current control binding differs")
    require(binding["parent_execution"] == scope["original356"]["execution"]
            and binding["parent_artifact_id"] == scope["original356"]["artifact_id"]
            and binding["parent_archive_record"] == scope["original356"]["archive_record"],
            "Original356 authority differs")
    require(binding["parent_authority_status"] ==
            "ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING",
            "Missing original356 prefix/compiled-replayed qualification")
    for field in ("parent_root_admission_record", "parent_independent_review_record",
                  "host_parent_validation_record"):
        valid_pin(binding[field], field)
    require(binding["provider_requests_by_component"] == 0
            and binding["accepted_native_reruns"] == 0, "Unexpected operation authority")
    tmp = g.root_directory(os.environ["RUNNER_TEMP"])
    roots = [g.root_directory(binding[field]) for field in ("input_root", "runtime_root")]
    require(all(p != tmp and p.is_relative_to(tmp) for p in roots)
            and not roots[0].is_relative_to(roots[1])
            and not roots[1].is_relative_to(roots[0]), "Direct input/runtime roots overlap")
    path = Path(binding["whole_current_carrier_custody"])
    require(path.is_absolute() and path.is_relative_to(tmp)
            and not any(path.is_relative_to(p) for p in roots),
            "Whole current356 must remain outside direct input/runtime roots")
    g.regular_path(g.root_directory(str(path.parent)), path.name)


class Original18OldestAuditResume(g.StandaloneGate):
    def __init__(self, scope, scope_raw, binding, binding_raw):
        super().__init__(scope, scope_raw, binding, binding_raw)
        self.raw_exporter = x.RawStageExporter(g, self.evidence, scope["exporter_limits"])
        self.export_errors = []
        self.original_raw = {}
        self.original_epoch = None
        self.initial_context = None
        self.initial_objects = None
        self.original_compile_axioms = None
        self.prior_cost_validation = None
        self.status = "AUTHENTICATING_ORIGINAL356_AUDIT_ONLY_INPUTS"

    def remaining(self):
        wall, cpu = super().remaining()
        caps, prior = self.scope["native_group_caps"], self.scope["prior_native_costs"]
        wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))
        cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))
        wall -= prior["wall_seconds"]
        cpu -= prior["cpu_seconds"]
        require(wall > 0, "Original cumulative1200 wall budget exhausted")
        require(cpu >= 1, "Original cumulative1200 child CPU budget exhausted")
        return wall, cpu

    def export(self, action, member):
        try:
            return getattr(self.raw_exporter, action)(member)
        except BaseException as error:
            self.export_errors.append({"action": action, "member": member,
                                       "type": type(error).__name__, "message": str(error)})
            return None

    def original(self, member):
        return g.load_json(self.original_raw[member], "original356 " + member)

    def validate_originals(self):
        s, p, row = self.scope, self.scope["original356"], self.scope["targets"][0]
        original_execution = p["execution"]
        attempt = self.original("attempt-result.json")
        require(attempt["status"] == "FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"
                and attempt["schema"] == "p196-original18-remaining3-after352-attempt-v1",
                "Original356 attempt is not the pinned failed remaining3 attempt")
        for key, value in original_execution.items():
            require(attempt[key] == value, "Original356 execution join differs: " + key)
        require(attempt["last_started_stage"] == "09-audit"
                and attempt["failure"] is not None
                and attempt["canonical_ledger_written"] is False
                and attempt["provider_requests_by_component"] == 0
                and attempt["retained_prefix_native_runs"] == 0
                and attempt["raw_export_errors"] == [], "Original attempt qualification differs")
        expected_names = ["01-compile", "02-replay", "03-audit", "04-compile", "05-replay",
                          "06-audit", "07-compile", "08-replay", "09-audit"]
        records = attempt["completed_stage_records"]
        require([r["name"] for r in records] == expected_names
                and [r["status"] for r in records] == ["PASS"] * 8 + ["FAILED"],
                "Original stage disposition differs")
        for r in records:
            g.require_identity(pin(r["record"]),
                               g.byte_identity(self.original_raw["stage-results/" + r["name"] + ".json"]),
                               "original stage receipt")
        expected_prefix = {
            "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate",
            "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn"}
        require(set(attempt["accepted_fresh_modules"]) == expected_prefix
                and row["module"] not in attempt["accepted_fresh_modules"],
                "Original failed audit must remain unaccepted")
        compile_rec = self.original("stage-results/07-compile.json")
        replay_rec = self.original("stage-results/08-replay.json")
        failed_rec = self.original("stage-results/09-audit.json")
        for name, kind, receipt in (("07-compile", "compile", compile_rec),
                                    ("08-replay", "replay", replay_rec)):
            process = self.original("stages/" + name + "/process-result.json")
            start = self.original("stages/" + name + "/started.json")
            inputs = self.original("stage-inputs/" + name + ".json")
            process_pass(process, name, original_execution["source_commit"])
            require(receipt["status"] == "PASS" and receipt["error"] is None
                    and receipt["kind"] == kind and receipt["module"] == row["module"]
                    and receipt["classification"] == "NEW_SOURCE"
                    and receipt["process"] == process and receipt["command"] == process["command"]
                    and inputs["context_before"] == receipt["context_before"],
                    "Original source/replay record join differs")
            for key, value in start.items():
                if key not in ("schema", "status"):
                    require(process[key] == value, "Original process start/result join differs")
            for stream in ("stdout", "stderr"):
                g.require_identity(pin(process[stream]),
                                   g.byte_identity(self.original_raw["stages/" + name + "/" + stream + ".bin"]),
                                   "original process stream")
            require(receipt["canonical_replay_key"] is None
                    and receipt["ledger_written"] is False and receipt["trace_synthesized"] is False,
                    "Original source/replay ledger qualification differs")
        require(compile_rec["context_after"] == replay_rec["context_before"]
                and replay_rec["context_before"] == replay_rec["context_after"]
                and replay_rec["context_after"] == failed_rec["context_before"],
                "Original compile/replay/failed-audit context chain differs")
        require(set(compile_rec["context_after"]) ==
                set(compile_rec["context_before"]) | {row["context_object"]}
                and all(compile_rec["context_after"][name] == old
                        for name, old in compile_rec["context_before"].items()),
                "Original compile changed more than its one object")
        self.original_epoch = replay_rec["context_after"]
        require(projection(self.original_epoch) == s["original_context_projection"],
                "Original34/89 complete byte authority differs")
        require(pin(self.original_epoch[row["context_object"]]) == p["compiled_replayed_object"]
                and pin(self.original_epoch[row["context_source"]]) == pin(row["source"])
                and pin(self.original_epoch[row["context_audit"]]) == p["failed_audit"],
                "Original exact source/object/audit differs")
        require(compile_rec["command"][-3:] ==
                ["-o", row["context_object"], row["context_source"]]
                and replay_rec["command"][-2:] == ["-v", row["module"]],
                "Original official compile/replay command differs")
        observed = g.observed_axioms(
            self.original_raw["stages/07-compile/stdout.bin"] + b"\n" +
            self.original_raw["stages/07-compile/stderr.bin"],
            row["source_axiom_endpoints"], s["allowed_axioms"])
        require(observed == compile_rec["observed_axioms"] == p["compile_observed_axioms"],
                "Original source axiom observation differs")
        self.original_compile_axioms = observed
        require(failed_rec["status"] == "FAILED" and failed_rec["kind"] == "audit"
                and failed_rec["module"] == row["module"] and failed_rec["process"] is None
                and failed_rec["context_after"] is None and failed_rec["observed_axioms"] is None,
                "Failed09 NULL evidence must remain exact")
        failed_process = self.original("stages/09-audit/process-result.json")
        require(failed_process["returncode"] == 1 and failed_process["status"] == "FAILED"
                and failed_process["timed_out"] is False
                and failed_process["raw_streams_complete"] is True
                and failed_process["name"] == "09-audit"
                and failed_process["source_commit"] == original_execution["source_commit"],
                "Original failed audit process differs")
        for stream in ("stdout", "stderr"):
            g.require_identity(pin(failed_process[stream]),
                               g.byte_identity(self.original_raw["stages/09-audit/" + stream + ".bin"]),
                               "original failed audit stream")
        compiler = self.original("compiler-before-native.json")
        require(compiler["status"] == "EXACT_VERSION_PASSED"
                and compiler["version"] == s["runtime"]["expected_version"]
                and compiler["phase"] == "before-native", "Original compiler identity differs")
        require("compiler-after-native.json" not in self.original_raw
                and "original18-remaining3-acceptance.json" not in self.original_raw,
                "Absent successful original completion was invented")
        exact_attempt = json.loads(self.original_raw["attempt-result.json"].decode("utf-8"),
                                   parse_float=Decimal)
        costs = exact_attempt["retry_cumulative_costs"]
        require(costs["conservative_prior_debit"] == p["previous_debit"],
                "Original356 prior352 charge differs")
        for key, text in p["observed_cost_decimal_literals"].items():
            require(str(costs[key]) == text, "Original356 decimal cost differs: " + key)
        require(int(costs["cumulative_charged_wall_seconds"].to_integral_value(rounding=ROUND_CEILING))
                == s["prior_native_costs"]["wall_seconds"]
                and int(costs["cumulative_charged_cpu_seconds"].to_integral_value(rounding=ROUND_CEILING))
                == s["prior_native_costs"]["cpu_seconds"],
                "Original356 measured cumulative ceiling differs")
        self.prior_cost_validation = {
            "schema": "p196-original18-oldest-audit-original356-cost-validation-v1",
            "status": "EXACT_OBSERVED_COSTS_CONSERVATIVE_CEILINGS1000_894",
            "original_execution": original_execution, "original_attempt": p["original_attempt"],
            "observed_decimal_literals": p["observed_cost_decimal_literals"],
            "previous_debit": p["previous_debit"],
            "conservative_prior_debit": s["prior_native_costs"],
            "prior_cpu_is_measured": True, "prior_debit_is_measurement": False,
            "unchanged_nominal_caps": {"wall_seconds": 1800, "cpu_seconds": 1800},
            "cumulative_group_caps": s["native_group_caps"]}

    def prepare(self):
        self.remaining()
        s, row, paths = self.scope, self.scope["targets"][0], self.scope["paths"]
        expected_paths = {paths["context"] + "/" + name for name in s["original_context_projection"]}
        expected_paths |= {r["path"] for r in s["original_files"]}
        expected_paths |= {paths["root_admission"], paths["independent_review"],
                           paths["host_validation"]}
        require(len(expected_paths) == 156 and exact_paths(self.inputs) == expected_paths,
                "Direct original356 input set differs")
        for r in s["original_files"]:
            raw = g.read_pinned(self.inputs, r["path"], r["record"], r["record"]["bytes"],
                                self.protected_inputs)
            self.original_raw[r["member"]] = raw
            g.write_new(self.evidence / "original356" / "native" /
                        g.safe_relative(r["member"]), raw, True)
        self.validate_originals()
        authorities = {}
        for label, path_key, binding_key in (
                ("root-admission", "root_admission", "parent_root_admission_record"),
                ("independent-review", "independent_review", "parent_independent_review_record"),
                ("host-parent-validation", "host_validation", "host_parent_validation_record")):
            expected = valid_pin(self.binding[binding_key], binding_key)
            require(expected["bytes"] <= self.limits["small_input_bytes"],
                    "Authority document exceeds unchanged small-input bound")
            raw = g.read_pinned(self.inputs, paths[path_key], expected, expected["bytes"],
                                self.protected_inputs)
            g.write_new(self.evidence / "original356" / "authority" / (label + ".json"), raw, True)
            authorities[label] = g.load_json(raw, label)
        host = authorities["host-parent-validation"]
        require(host["schema"] == s["host_parent_validation_contract"]["schema"],
                "Host parent validation schema differs")
        for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
            require(host[key] == self.binding[key], "Current host/native execution differs: " + key)
        require(host["parent_execution"] == s["original356"]["execution"]
                and host["parent_artifact_id"] == s["original356"]["artifact_id"]
                and host["parent_archive_record"] == s["original356"]["archive_record"],
                "Authenticated host parent differs")
        require(host["original_context_projection"] == s["original_context_projection"]
                and host["original_member_records"] ==
                    {r["member"]: r["record"] for r in s["original_files"]},
                "Host original context/raw membership differs")
        require(pin(host["root_admission_record"]) ==
                    valid_pin(self.binding["parent_root_admission_record"], "Root admission")
                and pin(host["independent_review_record"]) ==
                    valid_pin(self.binding["parent_independent_review_record"], "independent review")
                and host["all_original_members_authenticated"] is True
                and host["failed_stage09_context_after_is_null"] is True
                and host["failed_stage09_process_is_null"] is True
                and host["provider_requests_by_native_component"] == 0,
                "Host custody or failed-stage qualification differs")
        runtime_zip = valid_pin(host["exact_runtime_zip_record"], "current retained R95 ZIP")
        require(runtime_zip["sha256"] == s["runtime"]["zip_sha256"]
                and 0 < runtime_zip["bytes"] <= s["runtime"]["zip_max_bytes"],
                "Retained exact runtime ZIP identity differs")
        self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime, True)
        g.write_new(self.evidence / "runtime-manifest.original.json", runtime_raw, True)
        carrier = Path(self.binding["whole_current_carrier_custody"])
        self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)), carrier.name)
        self.carrier_record = g.file_record(self.carrier_path, s["original356"]["archive_record"]["bytes"])
        g.require_identity(self.carrier_record, s["original356"]["archive_record"], "whole current356")
        for helper in s["helper_files"]:
            g.read_pinned(HERE, helper["path"], helper["record"], helper["record"]["bytes"],
                          self.protected_inputs)
        g.read_pinned(HERE, "scope.json", SPEC, SPEC["bytes"], self.protected_inputs)
        g.read_pinned(HERE, "original18_oldest_audit_resume.py", self.binding["controller_record"],
                      self.binding["controller_record"]["bytes"], self.protected_inputs)
        source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                               self.protected_inputs)
        revised_audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                      self.protected_inputs)
        source_text, audit_text = source.decode("utf-8"), revised_audit.decode("utf-8")
        require(re.findall(r"(?m)^import (\S+)$", source_text) == row["imports"]
                and re.findall(r"(?m)^import (\S+)$", audit_text) == [row["module"]],
                "Frozen source/audit imports differ")
        require(re.findall(r"(?m)^#print axioms (\S+)$", audit_text) == row["endpoints"]
                and len(re.findall(r"(?m)^example(?:\s|$)", audit_text)) == 1,
                "Complete full18 audit query or example differs")
        st = row["full_statements"][0]
        require(source_text.count(st["public_header"] + " := by") == 1
                and audit_text.count(st["full_header"] + st["header_delimiter"]) == 1
                and audit_text.count(st["full_call"]) == 1, "Complete literal full18 caller differs")
        for name, expected in s["original_context_projection"].items():
            raw = g.read_pinned(self.inputs, paths["context"] + "/" + name, expected, expected["bytes"],
                                self.protected_inputs)
            if name == row["context_source"]:
                require(raw == source, "Original compiled source bytes changed")
            if name == row["context_audit"]:
                fixed = raw
                for short in ("ZeroGapGrowingNineCorridorFirstDeparture",
                              "ZeroGapGrowingNineMirrorTailForcesHighCut"):
                    old = ("open " + short + "\n").encode("utf-8")
                    new = ("open P196.Actual196NongrowthAdjacency." + short + "\n").encode("utf-8")
                    require(fixed.count(old) == 1, "Audit repair does not have one exact open span")
                    fixed = fixed.replace(old, new)
                require(fixed == revised_audit, "Audit repair changed more than the two opens")
                installed = self.install(name, revised_audit)
            else:
                installed = self.install(name, raw)
            if name.endswith(".olean"):
                self.objects[name[:-6].replace("/", ".")] = installed
            else:
                self.context_fixed[name] = installed
        self.initial_context = self.context_snapshot()
        self.initial_objects = dict(self.objects)
        require(len(self.objects) == 34 and len(self.initial_context) == 89
                and projection(self.initial_context) == s["revised_context_projection"],
                "Restored34/89 epoch differs")
        self.protected_unchanged()
        self.remaining()
        validation = {
            "schema": "p196-original18-oldest-audit-resume-parent-validation-v1",
            "status": "EXACT_ORIGINAL34_89_RESTORED_WITH_ONLY_TWO_OPEN_AUDIT_REPAIR",
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "original_execution": s["original356"]["execution"],
            "original_stage08_record": s["original356"]["original_replay"],
            "original_stage08_context": self.original_epoch,
            "original_failed_stage09_context_after": None, "original_failed_stage09_process": None,
            "original_context_projection": s["original_context_projection"],
            "restored_context_records": self.initial_context,
            "revised_context_projection": s["revised_context_projection"],
            "restored_objects": 34, "restored_context_files": 89,
            "root_admission_record": self.binding["parent_root_admission_record"],
            "independent_review_record": self.binding["parent_independent_review_record"],
            "host_validation_record": self.binding["host_parent_validation_record"],
            "whole_current356_record": self.carrier_record,
            "audit_replacement": {"before": s["original356"]["failed_audit"],
                                  "after": pin(row["audit"]), "public_type_changed": False,
                                  "compiled_source_changed": False},
            "prior_original356_cost_validation": self.prior_cost_validation,
            "source_compiles": 0, "same_object_replays": 0, "new_object_files": 0,
            "accepted_native_reruns": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False}
        g.write_json(self.evidence / "oldest-audit-resume-parent-validation.json", validation)
        self.export("required", "oldest-audit-resume-parent-validation.json")
        self.status = "READY_FOR_ONLY_CORRECTED_FULL18_AUDIT"

    def observed_compiler(self, phase):
        try:
            return self.compiler_observation(phase)
        finally:
            self.export("process", "compiler-" + phase)
            self.export("emit", "compiler-" + phase + ".json")

    def cumulative_costs(self):
        now = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu = now.ru_utime + now.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        wall = time.monotonic() - self.started
        prior = self.scope["prior_native_costs"]
        return {
            "schema": "p196-original18-oldest-audit-original356-cumulative-cost-v1",
            "original_execution": self.scope["original356"]["execution"],
            "original_attempt": self.scope["original356"]["original_attempt"],
            "prior_observed_decimal_literals": self.scope["original356"]["observed_cost_decimal_literals"],
            "conservative_prior_debit": prior, "prior_debit_is_measurement": False,
            "prior_completed_child_cpu_is_measured": True,
            "current_attempt_wall_seconds": wall, "current_measured_child_cpu_seconds": cpu,
            "cumulative_charged_wall_seconds": prior["wall_seconds"] + wall,
            "cumulative_charged_cpu_seconds": prior["cpu_seconds"] + cpu,
            "unchanged_aggregate_caps": {"wall_seconds": 1800, "cpu_seconds": 1800},
            "cumulative_group_caps": self.scope["native_group_caps"]}

    def run(self):
        self.prepare()
        self.observed_compiler("before-native")
        row = self.scope["targets"][0]
        try:
            observed = self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")
        finally:
            self.export("stage", "01-audit")
        require(observed == self.original_compile_axioms,
                "Current full18 audit axioms differ from the genuine original source compilation")
        self.observed_compiler("after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        require(final == self.initial_context and self.objects == self.initial_objects
                and len(final) == 89 and len(self.objects) == 34,
                "Current audit changed source, object, audit or restored context")
        require(len(self.stage_records) == 1 and self.stage_records[0]["name"] == "01-audit"
                and self.stage_records[0]["status"] == "PASS"
                and set(self.compiler_records) == {"before-native", "after-native"},
                "Audit-only current evidence incomplete")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Current original export incomplete")
        self.remaining()
        self.accepted[row["module"]] = {
            "status": "ORIGINAL356_SOURCE_REPLAY_AND_CURRENT_FULL18_AUDIT_COMPLETED",
            "source": pin(row["source"]), "object": self.objects[row["module"]],
            "original_object": self.scope["original356"]["compiled_replayed_object"],
            "original_compile_record": self.scope["original356"]["original_compile"],
            "original_replay_record": self.scope["original356"]["original_replay"],
            "current_audit_record": self.stage_records[0]["record"],
            "audit": pin(row["audit"]), "full_statements": row["full_statements"],
            "endpoints": row["endpoints"], "observed_axioms": observed,
            "source_compilations_in_current_run": 0, "official_replays_in_current_run": 0,
            "current_full_imported_audits": 1, "canonical_replay_key": None,
            "ledger_written": False, "trace": None}
        self.status = "OLDEST_ONE_FULL18_AUDIT_ONLY_COMPLETION_ACCEPTED"
        receipt = {
            "schema": "p196-original18-oldest-audit-resume-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "original_execution": self.scope["original356"]["execution"],
            "completed_modules": self.accepted, "completed_module_count": 1,
            "completed_full_endpoint_count": 1, "completed_explicit_arguments": 18,
            "current_source_compilations": 0, "current_same_object_replays": 0,
            "current_full_imported_audits": 1, "current_stage_records": self.stage_records,
            "compiler_observations": self.compiler_records,
            "context_before_current_audit": self.initial_context, "final_context_records": final,
            "final_context_objects": 34, "final_context_files": 89,
            "original_stage08_record": self.scope["original356"]["original_replay"],
            "original_failed_stage09_record": self.scope["original356"]["original_failed_audit"],
            "original_batch_failure_preserved": True,
            "prior_original356_cost_validation": self.prior_cost_validation,
            "retry_cumulative_costs": self.cumulative_costs(),
            "accepted_source_recompilations": 0, "accepted_same_object_replays": 0,
            "accepted_full_audit_reruns": 0, "new_object_files": 0,
            "canonical_ledger_written": False, "canonical_ledger_entries_added": 0,
            "canonical_replay_key": None, "trace_synthesized": False,
            "provider_requests_by_component": 0, "whole_current356_record": self.carrier_record}
        g.write_json(self.evidence / "oldest-audit-resume-acceptance.json", receipt)
        self.export("required", "oldest-audit-resume-acceptance.json")
        return receipt

    def close_receipt(self, failure):
        result = {
            "schema": "p196-original18-oldest-audit-resume-attempt-v1",
            "status": self.status if failure is None else "FAILED_NO_CURRENT_AUDIT_COMPLETION",
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "failure": failure, "last_started_stage": self.current_stage,
            "completed_stage_records": self.stage_records, "completed_modules": self.accepted,
            "prior_original356_cost_validation": self.prior_cost_validation,
            "retry_cumulative_costs": self.cumulative_costs(),
            "restored_context_before_audit": self.initial_context,
            "failed_stage_context_after_is_not_inferred": True,
            "partial_object_presence_is_not_new_acceptance": True,
            "source_compilations": 0, "official_same_object_replays": 0,
            "accepted_native_reruns": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "raw_export_errors": self.export_errors}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("required", "attempt-result.json")
        summary = self.raw_exporter.collect_existing()
        g.write_json(self.evidence / "raw-export-summary.json", summary)
        print("OLDEST_AUDIT_RESUME_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "completed_modules": sorted(self.accepted), "failure": failure,
            "source_compilations": 0, "same_object_replays": 0,
            "provider_requests_by_component": 0}, sort_keys=True), flush=True)


def main():
    require(len(sys.argv) == 2, "Usage: original18_oldest_audit_resume.py /absolute/root-bound-binding.json")
    scope, scope_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, original_binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(original_binding_raw, "Root-bound audit-only execution")
    check_binding(binding, scope)
    gate, failure = None, None
    try:
        gate = Original18OldestAuditResume(scope, scope_raw, binding, original_binding_raw)
        g.write_new(gate.evidence / "binding.root.original.json", original_binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("OLDEST_AUDIT_RESUME_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
