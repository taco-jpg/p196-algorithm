#!/usr/bin/env python3
"""Inactive original332 retry: repaired N4, unchanged spatial, and cumulative326/332 costs."""
import hashlib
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
SPEC = {"bytes":82188,"sha256":"66039be0aa5e96fe83acf663dfcb82141efb15cf0ceef1c2aa068895cf583814","git_blob":"259cd60bcf60c736259c926106f3693d5326ac8b"}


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

g = local_module("p196_fresh2_engine", "helpers/standalone_gate.py", ENGINE)
x = local_module("p196_fresh2_exporter", "helpers/export_stage_bytes.py", EXPORTER)
h = local_module("p196_fresh2_runtime", "helpers/exact_r95.py", RUNTIME_HELPER)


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


def load_spec():
    raw = g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})
    spec = g.load_json(raw, "fixed fresh2 scope")
    require(spec["schema"] == "p196-compact25-two-fresh-modules-spec-v1"
            and len(spec["targets"]) == 2 and spec["infrastructure"] == [], "Wrong two-source scope")
    require([r["full_statements"][0]["explicit_arguments"] for r in spec["targets"]] == [7, 9]
            and all(len(r["full_statements"]) == 1 for r in spec["targets"]), "Changed full7/full9 callers")
    require(all(r["stage_limits"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
                and r["module_limits"] == {"native_wall_seconds": 1190,
                    "native_cpu_seconds": 1190, "cleanup_wall_seconds": 3}
                for r in spec["targets"]), "Changed owner stage/module ceilings")
    require(spec["limits"]["cleanup_wall_seconds"] == 3,
            "Changed inherited cleanup allowance")
    require(spec["targets"][0]["auxiliary_ilean"] == {
                "evidence_path": "auxiliary-products/ZeroGapOneSixHighThirdFourthBound.ilean",
                "maximum_bytes": spec["limits"]["per_output_file_bytes"],
                "required_after_compile": True, "part_of_strict_context": False}
            and spec["targets"][1]["auxiliary_ilean"] is None,
            "Wrong bounded N4 auxiliary compiler output policy")
    require(all(r["imports"] == ["P196.Foundations.LychrelDigitSums"] for r in spec["targets"])
            and len(spec["dependency_closure"]) == 1, "Changed Foundation-only leaf cone")
    require(spec["counts"]["native_stages"] == 6 and spec["counts"]["final_context_objects"] == 27
            and spec["counts"]["final_context_files"] == 66, "Changed fixed six-stage scope")
    require(spec["future_compact_authority"] is None and spec["future_current_execution"] is None,
            "Future runtime authority must be supplied by the separately bound input")
    require(spec["retry_budget"]["schema"] == "p196-n4-spatial-original326-and332-prior-debit-v1"
            and spec["retry_budget"]["aggregate_debit"] == {"wall_seconds": 25, "cpu_seconds": 25}
            and spec["retry_budget"]["aggregate_cpu_exact_measurement"] is None
            and spec["retry_budget"]["aggregate_cpu_debit_is_nonmeasurement"] is True,
            "Cumulative326/332 aggregate debit or CPU qualification changed")
    debits = spec["retry_budget"]["per_module_debits"]
    require(debits == [
                {"module": spec["targets"][0]["module"], "wall_seconds": 6, "cpu_seconds": 3},
                {"module": spec["targets"][1]["module"], "wall_seconds": 0, "cpu_seconds": 0}]
            and all(row["prior_native_debit"] == debit
                    for row, debit in zip(spec["targets"], debits)),
            "Cumulative326/332 module debit changed")
    history = spec["retry_history"]
    require(history["original_outcome"]["accepted_fresh_modules"] == 0
            and history["original_outcome"]["spatial_started"] is False
            and history["historical326"]["original_outcome"]["accepted_fresh_modules"] == 0
            and history["historical326"]["original_outcome"]["spatial_started"] is False
            and history["historical326_budget"]["aggregate_debit"] == {"wall_seconds": 10, "cpu_seconds": 1}
            and spec["retry_budget"]["earlier_spatial_minus_nine_charge_reset"] is False
            and history["historical326"]["prior_spatial_failure"]["local_owner_charge_reset"] is False,
            "Historical failed-run or owner-charge status changed")
    return spec, raw


def check_binding(binding, spec):
    require(binding["schema"] == "p196-compact25-two-fresh-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_TWO_FRESH",
            "Inactive: future compact carrier and current execution remain unbound")
    require(binding["supplier_mode"] == "RESTORE_ACCEPTED25_BUILD_TWO_NEW"
            and binding["provider_requests_by_component"] == 0, "Wrong component mode")
    for name in ("source_commit", "base_commit", "root_input_review"):
        require(isinstance(binding[name], str) and re.fullmatch("[0-9a-f]{40}", binding[name]),
                "Unbound current " + name)
    require(type(binding["run_id"]) is int and binding["run_id"] > 0
            and type(binding["job_id"]) is int and binding["job_id"] > 0
            and binding["attempt"] == 1, "Unbound current run/job")
    require(os.environ.get("GITHUB_REPOSITORY") == spec["repository"]
            and os.environ.get("GITHUB_SHA") == binding["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
            and os.environ.get("GITHUB_WORKFLOW") == binding["workflow_name"]
            and os.environ.get("GITHUB_JOB") == binding["job_name"], "Current hosted identity differs")
    require(valid_pin(binding["scope_record"], "scope") == SPEC, "Bound scope differs")
    own = g.file_record(HERE / "fresh2.py", 256 * 1024)
    require(pin(own) == valid_pin(binding["controller_record"], "controller"), "Bound controller differs")
    require(binding["parent"] == spec["admitted_parent"], "Historical native317 authority changed")
    c = binding["compact_parent"]
    require(c["status"] == "ROOT_AUTHENTICATED_COMPACT25_CUSTODY"
            and type(c["artifact_id"]) is int and c["artifact_id"] > 0
            and type(c["run_id"]) is int and c["run_id"] > 0
            and type(c["job_id"]) is int and c["job_id"] > 0 and c["attempt"] == 1,
            "Future compact custody is not observed and bound")
    for name in ("source_commit", "base_commit", "root_custody_review"):
        require(isinstance(c[name], str) and re.fullmatch("[0-9a-f]{40}", c[name]),
                "Unbound compact " + name)
    sha_record(c["archive_record"], "compact archive")
    require(c["selection_identity_mode"] == spec["compact_producer"]["selection_identity_resolution"],
            "Selection identity must resolve from its fixed authenticated compact member")
    if c["selection_record"] is not None:
        valid_pin(c["selection_record"], "observed selection record")
    valid_pin(c["primary_binding_record"], "primary binding record")
    require(type(c["selected_files"]) is int
            and 0 < c["selected_files"] < spec["preparation_limits"]["selected_file_limit"]
            and c["archive_files"] == c["selected_files"] + 1,
            "Unbound compact selected/member counts")
    require(c["artifact_id"] != binding["parent"]["artifact_id"]
            and c["source_commit"] != binding["source_commit"], "Compact and native ancestry conflated")
    require(type(c["primary_artifact_id"]) is int and c["primary_artifact_id"] > 0
            and c["primary_artifact_id"] != c["artifact_id"], "Missing separate full-custody artifact")
    sha_record(c["primary_archive_record"], "complete producer artifact")
    require(c["source_compiles_claimed"] == 0 and c["new_mathematical_credit"] == 0
            and c["interoperability_success_required"] is False, "Compact25 is not an interoperability result")


class CompactInput:
    def __init__(self, spec, binding):
        self.spec, self.binding = spec, binding
        self.started = time.monotonic()
        self.limits = spec["preparation_limits"]
        self.tmp = g.root_directory(os.environ["RUNNER_TEMP"])
        self.root = self.tmp / spec["paths"]["input_directory"]
        self.runtime = self.tmp / spec["paths"]["runtime_directory"]
        for path in (self.root, self.runtime, self.tmp / g.WORK_NAME):
            require(not path.exists() and not path.is_symlink(), "Existing owned preparation path")
        self.root.mkdir(mode=0o700)
        self.archive = Path(binding["whole_compact_carrier_custody"])
        require(self.archive.is_absolute(), "Compact carrier needs an absolute local path")
        self.archive = g.regular_path(g.root_directory(str(self.archive.parent)), self.archive.name)
        require(self.archive.is_relative_to(self.tmp) and not self.archive.is_relative_to(self.root),
                "Compact carrier is outside owned runner storage")
        self.records, self.kept = {}, {}
        self.archive_record = None

    def remaining(self):
        require(time.monotonic() - self.started < self.limits["wall_seconds"],
                "Compact input preparation deadline exhausted")

    def stream_file(self, path, maximum):
        before = path.lstat()
        require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
                and 0 <= before.st_size <= maximum, "Wrong whole compact file")
        size = 0
        sha = hashlib.sha256()
        git = hashlib.sha1(("blob " + str(before.st_size) + "\0").encode("ascii"))
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            while True:
                self.remaining()
                block = stream.read(self.limits["chunk_bytes"])
                if not block:
                    break
                size += len(block)
                require(size <= before.st_size, "Whole compact file grew")
                sha.update(block)
                git.update(block)
        require(g.stat_tuple(path.lstat()) == g.stat_tuple(before) and size == before.st_size,
                "Whole compact file changed")
        return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

    def archive_members(self, archive):
        infos = archive.infolist()
        require(0 < len(infos) <= self.limits["zip_member_limit"], "Compact ZIP entry limit")
        members, directories = {}, set()
        total = 0
        for info in infos:
            self.remaining()
            name = info.filename[:-1] if info.is_dir() and info.filename.endswith("/") else info.filename
            relative = g.safe_relative(name)
            require(info.orig_filename == info.filename and not info.flag_bits & 1
                    and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG, stat.S_IFDIR),
                    "Encrypted, special, or redirected compact member")
            require(name not in members and name not in directories, "Duplicate compact member")
            if info.is_dir():
                require(info.file_size == 0, "Nonempty compact directory member")
                directories.add(name)
            else:
                require(info.file_size <= self.limits["member_cap_bytes"], "Oversize compact member")
                total += info.file_size
                require(total <= self.limits["archive_cap_bytes"], "Expanded compact exceeds 1.5 GiB")
                members[name] = info
        parents = {p.as_posix() for name in members for p in Path(name).parents if str(p) != "."}
        require(not (set(members) & parents) and directories <= parents, "Compact leaf/directory collision")
        return members

    def small_member(self, archive, info, expected):
        self.remaining()
        require(0 <= info.file_size <= self.limits["small_json_bytes"],
                "Wrong bounded compact metadata size")
        if expected is not None:
            require(info.file_size == expected["bytes"], "Observed selection size differs")
        with archive.open(info, "r") as stream:
            raw = stream.read(info.file_size + 1)
        require(len(raw) == info.file_size, "Incomplete fixed compact metadata member")
        if expected is not None:
            g.require_identity(g.byte_identity(raw), expected, info.filename)
        return raw

    def copy_member(self, archive, info, relative, expected):
        self.remaining()
        require(info.file_size == expected["bytes"], "Compact member size differs")
        path = self.root / g.safe_relative(relative)
        path.parent.mkdir(parents=True, exist_ok=True)
        for parent in [path.parent, *path.parent.parents]:
            if parent == self.root.parent:
                break
            require(parent.is_dir() and not parent.is_symlink(), "Redirected compact destination")
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        count = 0
        sha = hashlib.sha256()
        git = hashlib.sha1(("blob " + str(expected["bytes"]) + "\0").encode("ascii"))
        try:
            with archive.open(info, "r") as source, os.fdopen(fd, "wb", closefd=False) as output:
                while True:
                    self.remaining()
                    block = source.read(self.limits["chunk_bytes"])
                    if not block:
                        break
                    count += len(block)
                    require(count <= expected["bytes"], "Expanded compact member grew")
                    output.write(block)
                    sha.update(block)
                    git.update(block)
                output.flush()
                os.fsync(output.fileno())
        finally:
            os.close(fd)
        observed = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
        g.require_identity(observed, expected, relative)
        path.chmod(0o444)
        self.records[relative] = observed
        return path

    def read_json(self, relative):
        path = g.regular_path(self.root, relative)
        rec, raw = g.file_record(path, self.limits["small_json_bytes"], True)
        g.require_identity(rec, self.records[relative], relative)
        return g.load_json(raw, relative), raw, rec

    def authenticate(self):
        s, b = self.spec, self.binding["compact_parent"]
        p, paths = s["compact_producer"], s["paths"]
        require(b["archive_record"]["bytes"] <= self.limits["archive_cap_bytes"],
                "Observed compact archive exceeds its fixed cap")
        self.archive_record = self.stream_file(self.archive, b["archive_record"]["bytes"])
        g.require_identity(self.archive_record, b["archive_record"], "whole future compact ZIP")
        prefix, selection_name = p["output_prefix"], p["selection_member"]
        require(prefix.endswith("/") and str(g.safe_relative(prefix[:-1])) + "/" == prefix,
                "Invalid fixed compact prefix")
        with zipfile.ZipFile(self.archive, "r") as archive:
            members = self.archive_members(archive)
            require(selection_name in members and len(members) == b["archive_files"],
                    "Wrong complete compact file inventory")
            selection_raw = self.small_member(archive, members[selection_name], b["selection_record"])
            selection = g.load_json(selection_raw, "genuine compact selection")
            require(selection["schema"] == p["selection_schema"] and selection["status"] == p["selection_status"]
                    and selection["failure"] is None, "Companion was omitted or not selected")
            require(selection["source_commit"] == b["source_commit"]
                    and selection["run_id"] == str(b["run_id"]) and selection["attempt"] == "1",
                    "Compact producer execution differs")
            require(selection["parent_artifact"] == p["native317_artifact"]
                    and pin(selection["parent_binding_record"]) == pin(p["native317_binding"])
                    and pin(selection["root_admission"]) == pin(s["admitted_parent"]["root_admission_record"]),
                    "Compact selection points at another native ancestry")
            require(selection["parent_context_objects"] == 25 and selection["parent_context_files"] == 60
                    and selection["primary_contains_whole317"] is True
                    and selection["compact_contains_nested_history"] is False
                    and selection["interoperability_success_claimed"] is False,
                    "Compact preservation scope differs")
            for key in ("new_mathematical_credit", "copies", "hardlinks", "provider_requests", "native_processes"):
                require(type(selection[key]) is int and selection[key] == 0,
                        "Compact selection falsely claims work: " + key)
            rows = selection["selected_original_files"]
            require(isinstance(rows, dict) and len(rows) == b["selected_files"] == selection["file_count"]
                    and set(members) == set(rows) | {selection_name}, "Missing or extra compact ZIP member")
            relative_rows = {}
            allowed_roots = tuple(x + "/" for x in p["allowed_selected_roots"])
            for name, expected in rows.items():
                valid_pin(expected, name)
                require(name.startswith(prefix), "Wrong fixed compact upload root")
                relative = name[len(prefix):]
                g.safe_relative(relative)
                require(relative.startswith(allowed_roots) or relative in p["selected_single_files"],
                        "Unselected compact leaf")
                require(relative not in relative_rows and not relative.startswith(("original/", "child/")),
                        "Nested history or new interoperability object in parent25 selection")
                relative_rows[relative] = expected
            for root, count in p["required_fixed_counts"].items():
                require(sum(n.startswith(root + "/") for n in relative_rows) == count,
                        "Incomplete compact fixed view: " + root)
            wanted = {paths["runtime_zip"], paths["genuine_ledger"], paths["primary_binding"],
                      paths["parent_validation"], paths["parent_acceptance"], paths["root_admission"],
                      paths["independent_review"], paths["native317_binding"], "receipts/source-preflight.json"}
            require(wanted <= set(relative_rows), "Compact lacks required raw authority/runtime")
            total = sum(r["bytes"] for r in rows.values())
            require(total == selection["selected_byte_total"] and selection["cap_bytes"] == self.limits["archive_cap_bytes"]
                    and total + len(selection_raw) <= self.limits["archive_cap_bytes"],
                    "Wrong complete compact byte accounting")
            for relative, expected in sorted(relative_rows.items()):
                self.copy_member(archive, members[prefix + relative], relative, expected)
            g.write_new(self.root / "selection.original.json", selection_raw, True)
            self.records["selection.original.json"] = g.byte_identity(selection_raw)
        require(exact_paths(self.root) == set(self.records), "Physical compact input closure differs")
        primary, _, primary_record = self.read_json(paths["primary_binding"])
        g.require_identity(primary_record, b["primary_binding_record"], "actual complete primary binding")
        require(primary["schema"] == p["binding_schema"] and primary["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and primary["source_commit"] == b["source_commit"] and primary["run_id"] == str(b["run_id"])
                and primary["attempt"] == "1" and primary["whole317_verified"] is True
                and primary["custody_errors"] == [] and primary["unverified_diagnostic_files"] == {}
                and primary["request_counts_known"] is True, "Primary custody is incomplete")
        require(primary["parent_artifact"] == p["native317_artifact"]
                and primary["request_counts"] == {"current_job_metadata_requests": 1,
                    "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1}
                and primary["old_artifact_requests"] == 0 and primary["nested_history_zip_copies"] == 0
                and primary["native_acceptance_claimed_by_collector"] is False,
                "Wrong primary single-carrier provenance")
        expected_selection = {name for name in primary["files"] if name.startswith(allowed_roots)}
        expected_selection.add(paths["primary_binding"])
        require(expected_selection == set(relative_rows), "Compact omitted a selected primary member")
        for relative, expected in relative_rows.items():
            if relative != paths["primary_binding"]:
                require(pin(primary["files"][relative]) == pin(expected),
                        "Primary binding/compact byte join differs: " + relative)
        source, _, _ = self.read_json("receipts/source-preflight.json")
        require(source["schema"] == "p196-retained317-r95-interop-source-gate-v1"
                and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_commit"] == b["source_commit"] and source["base_commit"] == b["base_commit"]
                and str(source["run_id"]) == str(b["run_id"]) and source["attempt"] == 1,
                "Compact source gate/execution differs")
        require(pin(source["source_records"][p["controller_path"]]) == p["controller_record"]
                and pin(source["source_records"][p["spec_path"]]) == p["spec_record"],
                "Compact producer is not the reviewed exact host")
        validation, _, _ = self.read_json(paths["parent_validation"])
        require(validation["schema"] == p["parent_validation_schema"]
                and validation["status"] == p["parent_validation_status"]
                and validation["parent"] == s["admitted_parent"]
                and validation["current_source"] == b["source_commit"]
                and str(validation["current_run_id"]) == str(b["run_id"])
                and validation["current_job_id"] == b["job_id"],
                "Compact parent25 validation/source/job differs")
        require(validation["parent25_objects"] == 25 and validation["parent60_context_files"] == 60
                and validation["parent86_raw_native_files"] == 86 and validation["parent13_source_files"] == 13
                and validation["all_payloads"] == 812 and validation["all_regular_files"] == 813
                and validation["parent_source_compiles"] == 0 and validation["parent_replays"] == 0
                and validation["new_mathematical_credit"] == 0
                and validation["canonical_ledger_written"] is False and validation["trace_synthesized"] is False,
                "Compact validator scope differs")
        require(pin(validation["original_binding_record"]) == pin(p["native317_binding"])
                and pin(validation["root_admission"]) == pin(s["admitted_parent"]["root_admission_record"])
                and pin(validation["independent_review"]) == pin(s["admitted_parent"]["independent_review_record"]),
                "Compact validator native317 authority joins differ")
        expected_context = {paths["parent_context"] + "/" + name: rec for name, rec in s["parent_context"].items()}
        require({name: pin(rec) for name, rec in self.records.items() if name.startswith(paths["parent_context"] + "/")}
                == expected_context, "Compact exact25/60 context differs")
        g.require_identity(self.records[paths["native317_binding"]], s["admitted_parent"]["carrier_binding_record"],
                           "original317 raw carrier binding")
        g.require_identity(self.records[paths["genuine_ledger"]], s["parent_contract"]["genuine_current295_ledger"],
                           "complete genuine inherited ledger")
        self.selection, self.primary, self.validation = selection, primary, validation
        self.remaining()
        return self

    def materialize_runtime(self):
        runtime_path = g.regular_path(self.root, self.spec["paths"]["runtime_zip"])
        runtime_record = self.records[self.spec["paths"]["runtime_zip"]]
        require(runtime_record["sha256"] == self.spec["runtime"]["zip_sha256"]
                and runtime_record["bytes"] <= self.spec["runtime"]["zip_max_bytes"], "Wrong carried exact R95 archive")
        adapter = object.__new__(h.RuntimeBootstrap)
        adapter.spec = {"runtime": self.spec["runtime"], "limits": self.limits}
        adapter.runtime, adapter.scope, adapter.g = self.runtime, self.spec, g
        adapter.archive_record = runtime_record
        adapter.out = self.root / "current-runtime-preparation"
        adapter.out.mkdir(mode=0o700)
        adapter.counts = {"runtime_archive_endpoint_request_attempts": 0}
        adapter.remaining = self.remaining
        adapter.event = lambda state, **fields: None
        adapter.extract_runtime(runtime_path)
        self.remaining()
        return self

class FreshTwo(g.StandaloneGate):
    def __init__(self, spec, spec_raw, binding, binding_raw, prepared):
        super().__init__(spec, spec_raw, binding, binding_raw)
        self.prepared = prepared
        self.raw_exporter = x.RawStageExporter(g, self.evidence, spec["exporter_limits"])
        self.export_errors = []
        self.parent_snapshot, self.parent_objects = {}, {}
        self.status = "AUTHENTICATING_COMPACT25_INPUTS"
        self.active_candidate_limits = None
        self.active_module_limits = None
        self.active_module_debit = None
        self.module_budget_observations = {}
        self.active_ilean_target = None
        self.auxiliary_outputs = {}

    def remaining(self):
        wall, cpu = super().remaining()
        prior = self.scope["retry_budget"]["aggregate_debit"]
        wall -= prior["wall_seconds"]
        cpu -= prior["cpu_seconds"]
        require(wall > 0, "Original326/332 plus current aggregate wall budget exhausted")
        require(cpu >= 1, "Original326/332 plus current aggregate CPU budget exhausted")
        module = getattr(self, "active_module_limits", None)
        if module is not None:
            prior_module = self.active_module_debit
            module_wall = (module["native_wall_seconds"] - prior_module["wall_seconds"]
                           - (time.monotonic() - self.module_started))
            used = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)
            used_cpu = (used.ru_utime + used.ru_stime
                        - self.module_cpu_start.ru_utime - self.module_cpu_start.ru_stime)
            module_cpu = module["native_cpu_seconds"] - prior_module["cpu_seconds"] - used_cpu
            require(module_wall > 0, "Cumulative module native wall budget exhausted")
            require(module_cpu >= 1, "Cumulative module measured child CPU budget exhausted")
            wall, cpu = min(wall, module_wall), min(cpu, module_cpu)
        active = getattr(self, "active_candidate_limits", None)
        if active is not None:
            wall = min(wall, active["wall_seconds"])
            cpu = min(cpu, active["cpu_seconds"])
        return wall, cpu

    def auxiliary_unchanged(self):
        directory = self.evidence / "auxiliary-products"
        require(directory.is_dir() and not directory.is_symlink(), "Unsafe auxiliary output directory")
        expected = {Path(row["evidence_path"]).name for row in self.auxiliary_outputs.values()}
        require(exact_paths(directory) == expected, "Unexpected or missing auxiliary compiler output")
        for saved in self.auxiliary_outputs.values():
            actual = g.file_record(g.regular_path(self.evidence, saved["evidence_path"]),
                                   saved["maximum_bytes"])
            require(actual == saved["record"], "Auxiliary compiler output changed")
        return dict(self.auxiliary_outputs)

    def process(self, name, command, stage_limit):
        row = self.active_ilean_target
        if row is None:
            return super().process(name, command, stage_limit)
        expected = [str(self.lean), *g.FLAGS, "--root=" + str(self.context),
                    "-o", row["context_object"], row["context_source"]]
        require(name.endswith("-compile") and command == expected,
                "Auxiliary output is restricted to the exact N4 compile command")
        policy = row["auxiliary_ilean"]
        path = self.evidence / g.safe_relative(policy["evidence_path"])
        require(path.parent == self.evidence / "auxiliary-products"
                and path.parent.is_dir() and not path.parent.is_symlink()
                and not path.exists() and not path.is_symlink(),
                "Auxiliary output path is not fresh and owned")
        command[-1:-1] = ["-i", str(path)]
        failure = None
        record = None
        status = "FAILED_OR_PARTIAL_COMPILER_OUTPUT"
        try:
            result = super().process(name, command, stage_limit)
            record = g.file_record(path, policy["maximum_bytes"])
            require(record["bytes"] > 0, "N4 compiler produced an empty ilean")
            path.chmod(0o444)
            record = g.file_record(path, policy["maximum_bytes"])
            self.auxiliary_outputs[row["module"]] = {
                "evidence_path": policy["evidence_path"], "record": record,
                "maximum_bytes": policy["maximum_bytes"], "source": g.source_pin(row),
                "compile_stage": name, "command": list(command),
                "part_of_strict_context": False, "separate_mathematical_credit": 0}
            status = "COMPILER_OUTPUT_PRESENT_REPLAY_AND_FULL_AUDIT_STILL_REQUIRED"
            return result
        except BaseException as error:
            failure = {"type": type(error).__name__, "message": str(error)}
            raise
        finally:
            partial_error = None
            if record is None and (path.exists() or path.is_symlink()):
                try:
                    record = g.file_record(path, policy["maximum_bytes"])
                except BaseException as error:
                    partial_error = {"type": type(error).__name__, "message": str(error)}
            receipt = {"schema": "p196-n4-auxiliary-ilean-original-v1", "status": status,
                       "module": row["module"], "source": g.source_pin(row),
                       "compile_stage": name, "command": list(command),
                       "evidence_path": policy["evidence_path"], "record": record,
                       "maximum_bytes": policy["maximum_bytes"],
                       "os_file_size_limit_bytes": self.limits["per_output_file_bytes"],
                       "failure": failure, "partial_record_error": partial_error,
                       "part_of_strict_context": False, "separate_mathematical_credit": 0,
                       "Foundation_ilean_created": False}
            g.write_json(self.evidence / "n4-ilean-original.json", receipt)
            self.export("required", "n4-ilean-original.json")

    def export(self, action, member):
        try:
            return getattr(self.raw_exporter, action)(member)
        except BaseException as error:
            self.export_errors.append({"action": action, "member": member,
                                       "type": type(error).__name__, "message": str(error)})
            return None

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
        s, paths, parent = self.scope, self.scope["paths"], self.binding["parent"]
        for relative, expected in self.prepared.records.items():
            record = g.file_record(g.regular_path(self.inputs, relative), max(g.MAX_OBJECT, expected["bytes"]))
            g.require_identity(record, expected, "protected compact input " + relative)
            self.protected_inputs[str(self.inputs / relative)] = record
        def raw_json(relative, expected):
            raw = g.read_pinned(self.inputs, relative, expected, expected["bytes"], self.protected_inputs)
            g.write_new(self.evidence / "original-parent" / g.safe_relative(relative), raw, True)
            return g.load_json(raw, relative)
        receipt = raw_json(paths["parent_acceptance"], parent["acceptance_record"])
        root_review = raw_json(paths["root_admission"], parent["root_admission_record"])
        peer_review = raw_json(paths["independent_review"], parent["independent_review_record"])
        historical = self.validate_parent_receipt(receipt)
        p = s["parent_contract"]
        require(root_review["schema"] == p["root_admission_schema"]
                and root_review["status"] == p["root_admission_status"]
                and peer_review["schema"] == p["independent_review_schema"]
                and peer_review["status"] == p["independent_review_status"],
                "Actual317 source admission or independent review differs")
        for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
            require(root_review[key] == parent[key]
                    and peer_review["original_execution"][key] == parent[key],
                    "Native317 review/execution join differs: " + key)
        require(pin(root_review["original_acceptance"]) == pin(parent["acceptance_record"])
                and pin(peer_review["original_acceptance_record"]) == pin(parent["acceptance_record"])
                and root_review["native_peer"]["index"] == p["root_native_peer_index"],
                "Native317 review/raw receipt join differs")
        require({name: pin(rec) for name, rec in historical.items()} == s["parent_context"]
                and root_review["retained_context"] == s["parent_context"]
                and peer_review["final60_context"] == s["parent_context"],
                "Complete actual317 context authority differs")
        self.carrier_path = self.prepared.archive
        self.carrier_record = g.file_record(self.carrier_path, self.binding["compact_parent"]["archive_record"]["bytes"])
        g.require_identity(self.carrier_record, self.binding["compact_parent"]["archive_record"], "whole compact custody")
        self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)
        g.write_new(self.evidence / "runtime-manifest.original.json", runtime_raw, True)
        for relative, expected in s["parent_context"].items():
            raw = g.read_pinned(self.inputs, paths["parent_context"] + "/" + relative,
                                expected, expected["bytes"], self.protected_inputs)
            installed = self.install(relative, raw)
            if relative.endswith(".olean"):
                self.objects[relative[:-6].replace("/", ".")] = installed
            else:
                self.context_fixed[relative] = installed
        require(len(self.objects) == 25 and len(self.context_fixed) == 35,
                "Wrong restored parent object/text count")
        self.parent_snapshot = self.context_snapshot()
        self.parent_objects = dict(self.objects)
        require(len(self.parent_snapshot) == 60, "Incomplete restored parent epoch")
        for helper in s["helpers"]:
            g.read_pinned(HERE, helper["path"], helper["record"], helper["record"]["bytes"], self.protected_inputs)
        g.read_pinned(HERE, "scope.json", SPEC, SPEC["bytes"], self.protected_inputs)
        g.read_pinned(HERE, "fresh2.py", self.binding["controller_record"],
                      self.binding["controller_record"]["bytes"], self.protected_inputs)
        for row in s["targets"]:
            source = g.read_pinned(HERE, row["source"]["path"], row["source"], row["source"]["bytes"],
                                   self.protected_inputs)
            audit = g.read_pinned(HERE, row["audit"]["path"], row["audit"], row["audit"]["bytes"],
                                  self.protected_inputs)
            source_text, audit_text = source.decode("utf-8", errors="strict"), audit.decode("utf-8", errors="strict")
            require(re.findall(r"(?m)^import (\S+)$", source_text) == row["imports"],
                    "New source import list differs")
            for statement in row["full_statements"]:
                require(source_text.count(statement["public_header"] + " := by") == 1
                        and audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1
                        and audit_text.count(statement["full_call"]) == 1,
                        "Literal complete new source/audit caller differs")
            require(row["module"] not in self.objects and row["module"] not in p["modules"],
                    "New target would replace an admitted object")
            self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            object_parent = self.context / g.safe_relative(row["context_object"]).parent
            require(object_parent.is_dir() and not object_parent.is_symlink(),
                    "Missing or redirected output parent")
        require(len(self.context_snapshot()) == 64, "Wrong initial complete parent/new-source context")
        (self.evidence / "auxiliary-products").mkdir(exist_ok=False)
        self.auxiliary_unchanged()
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence / "compact25-validation.json", {
            "schema": "p196-compact25-two-fresh-parent-validation-v1",
            "status": "EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED",
            "native_parent": parent, "compact_carrier": self.binding["compact_parent"],
            "whole_compact_record": self.carrier_record,
            "parent_context_epoch": self.parent_snapshot, "parent_object_epoch": self.parent_objects,
            "whole_genuine_ledger": p["genuine_current295_ledger"],
            "retained_objects": 25, "retained_context_files": 60,
            "new_source_audit_files": 4, "new_source_compilations": 0,
            "accepted_object_recompilations": 0, "accepted_object_replays": 0,
            "runtime_provider_requests": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False, "trace_synthesized": False})
        self.export("required", "compact25-validation.json")
        self.status = "READY_FOR_TWO_NEW_MODULES"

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
            self.active_module_limits = row["module_limits"]
            self.active_module_debit = row["prior_native_debit"]
            self.module_started = time.monotonic()
            self.module_cpu_start = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)
            self.module_budget_observations[row["module"]] = {
                "status": "STARTED", "module_limits": row["module_limits"],
                "stage_limits": row["stage_limits"],
                "prior_native_debit": dict(self.active_module_debit),
                "prior_original326_attempt": self.scope["retry_history"]["historical326"]["original_attempt_record"],
                "prior_original332_attempt": self.scope["retry_history"]["original_attempt_record"],
                "start_aggregate_wall_seconds": self.module_started - self.started,
                "start_child_user_seconds": self.module_cpu_start.ru_utime,
                "start_child_system_seconds": self.module_cpu_start.ru_stime,
                "budget_reset_between_native_stages": False,
                "historical_owner_charges_changed": False}
            try:
                observations = {}
                for kind in ("compile", "replay", "audit"):
                    number += 1
                    name = str(number).zfill(2) + "-" + kind
                    self.active_candidate_limits = row["stage_limits"]
                    self.active_ilean_target = row if kind == "compile" and row["auxiliary_ilean"] is not None else None
                    self.auxiliary_unchanged()
                    try:
                        observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")
                        self.auxiliary_unchanged()
                    finally:
                        self.active_ilean_target = None
                        self.active_candidate_limits = None
                        self.export("stage", name)
                require(observations["compile"] == observations["audit"],
                        "Fresh source/full imported audit axiom observations differ")
                self.remaining()
                self.accepted[row["module"]] = {
                    "status": "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED",
                    "source": g.source_pin(row), "object": self.objects[row["module"]],
                    "endpoints": row["endpoints"], "full_statements": row["full_statements"],
                    "observed_axioms": observations["audit"], "canonical_replay_key": None,
                    "ledger_written": False, "trace": None,
                    "auxiliary_ilean": self.auxiliary_outputs.get(row["module"])}
            finally:
                used = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)
                wall_elapsed = time.monotonic() - self.module_started
                cpu_elapsed = (used.ru_utime + used.ru_stime
                               - self.module_cpu_start.ru_utime - self.module_cpu_start.ru_stime)
                self.module_budget_observations[row["module"]].update({
                    "status": "ALL_THREE_STAGES_PASSED" if row["module"] in self.accepted
                              else "FAILED_NO_MODULE_COMPLETION",
                    "wall_elapsed_including_stage_evidence_seconds": wall_elapsed,
                    "measured_child_cpu_seconds": cpu_elapsed,
                    "charged_native_wall_seconds": self.active_module_debit["wall_seconds"] + wall_elapsed,
                    "charged_native_cpu_seconds": self.active_module_debit["cpu_seconds"] + cpu_elapsed,
                    "final_process_cleanup_ceiling_seconds": self.limits["cleanup_wall_seconds"]})
                self.active_candidate_limits = None
                self.active_module_limits = None
                self.active_module_debit = None
        self.observed_compiler("after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        auxiliary = self.auxiliary_unchanged()
        require(set(auxiliary) == {self.scope["targets"][0]["module"]},
                "Missing exact N4 auxiliary output at final acceptance")
        require(len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 66
                and len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete exact two-module native scope")
        require(all(self.objects[m] == old for m, old in self.parent_objects.items())
                and all(final[p] == old for p, old in self.parent_snapshot.items()),
                "An accepted parent object/source/audit changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Native originals remain retained but raw export did not complete")
        self.remaining()
        self.status = "TWO_NEW_MODULES_TWO_FULL_ENDPOINTS16_ACCEPTED"
        receipt = {
            "schema": "p196-compact25-two-fresh-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "native_parent": self.binding["parent"], "compact_carrier": self.binding["compact_parent"],
            "fresh_modules": self.accepted, "fresh_module_count": 2, "fresh_full_endpoint_count": 2,
            "fresh_explicit_arguments": 16, "fresh_source_compilations": 2, "fresh_same_object_replays": 2,
            "module_budget_observations": self.module_budget_observations,
            "prior_native_history": self.scope["retry_history"],
            "prior_native_budget_debits": self.scope["retry_budget"],
            "auxiliary_compiler_outputs": auxiliary, "auxiliary_ilean_count": 1,
            "auxiliary_outputs_in_strict_context": False, "Foundation_ilean_created": False,
            "fresh_full_imported_audits": 2, "current_stage_records": self.stage_records,
            "retained_parent_objects": 25, "retained_parent_context_files": 60,
            "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
            "retained_prefix_audit_reruns": 0, "infrastructure_new_mathematical_credit": 0,
            "parent_context_epoch": self.parent_snapshot, "final_context_records": final,
            "final_context_objects": 27, "final_context_files": 66,
            "compiler_observations": self.compiler_records,
            "whole_genuine_current295_ledger": self.scope["parent_contract"]["genuine_current295_ledger"],
            "whole_genuine_ledger_unchanged": True, "canonical_replay_key": None,
            "canonical_ledger_written": False, "canonical_ledger_entries_added": 0,
            "trace_synthesized": False, "provider_requests_by_component": 0,
            "whole_compact_preserved": self.carrier_record,
            "historical_full_custody_relocated_or_relabelled": False,
            "aggregate_native_wall_seconds": time.monotonic() - self.started}
        g.write_json(self.evidence / "fresh2-acceptance.json", receipt)
        self.export("required", "fresh2-acceptance.json")
        return receipt

    def close_receipt(self, failure):
        partial = {}
        for row in self.scope["targets"]:
            path = self.context / g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = g.file_record(path)
        result = {"schema": "p196-compact25-two-fresh-attempt-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE",
                  "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
                  "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
                  "failure": failure, "last_started_stage": self.current_stage,
                  "completed_stage_records": self.stage_records, "accepted_fresh_modules": self.accepted,
                  "module_budget_observations": self.module_budget_observations,
                  "prior_native_history": self.scope["retry_history"],
                  "prior_native_budget_debits": self.scope["retry_budget"],
                  "auxiliary_compiler_outputs": self.auxiliary_outputs,
                  "auxiliary_output_original_receipt": "n4-ilean-original.json",
                  "present_fresh_objects": partial, "partial_object_presence_is_not_acceptance": True,
                  "retained_prefix_native_runs": 0, "provider_requests_by_component": 0,
                  "canonical_ledger_written": False, "raw_export_errors": self.export_errors,
                  "aggregate_native_wall_seconds": time.monotonic() - self.started}
        g.write_json(self.evidence / "attempt-result.json", result)
        self.export("required", "attempt-result.json")
        summary = self.raw_exporter.collect_existing()
        g.write_json(self.evidence / "raw-export-summary.json", summary)
        print("COMPACT25_FRESH2_ATTEMPT " + json.dumps({
            "status": result["status"], "stages": len(self.stage_records),
            "accepted_fresh_modules": sorted(self.accepted), "failure": failure,
            "retained_prefix_native_runs": 0, "provider_requests_by_component": 0}, sort_keys=True), flush=True)


def main():
    require(len(sys.argv) == 2, "Usage: fresh2.py /absolute/root-bound-run-binding.json")
    spec, spec_raw = load_spec()
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)), path.name)
    _, original_binding_raw = g.file_record(path, 1024 * 1024, True)
    binding = g.load_json(original_binding_raw, "Root-bound future compact/current execution")
    check_binding(binding, spec)
    prepared, gate, failure = None, None, None
    try:
        prepared = CompactInput(spec, binding)
        prepared.authenticate().materialize_runtime()
        binding = dict(binding)
        binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),
                       whole_current_carrier_custody=str(prepared.archive))
        binding_raw = (json.dumps(binding, indent=2, sort_keys=True) + "\n").encode("utf-8")
        gate = FreshTwo(spec, spec_raw, binding, binding_raw, prepared)
        g.write_new(gate.evidence / "binding.root.original.json", original_binding_raw, True)
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
        if gate is None and prepared is not None:
            g.write_json(prepared.root / "component-preparation-failure.json", {
                "schema": "p196-compact25-two-fresh-preparation-failure-v1",
                "status": "FAILED_BEFORE_NATIVE", "failure": failure,
                "native_processes": 0, "provider_requests_by_component": 0,
                "whole_compact_remains_at": str(prepared.archive)})
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("COMPACT25_FRESH2_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
