#!/usr/bin/env python3
"""One future six companion; exact retained core25 and unchanged repaired A0 native component."""
from pathlib import Path
import ast
import base64
import importlib.util
import json
import os
import re
import stat
import sys
import time
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "daf6d0ab57aab490ca1a65a8c306265e4ca9493c"
FUTURE_SIX_ADAPTER_IMPLEMENTED = True
TRANSPORT = {"bytes":80530,"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","sha256":"1d0908a8bb77914fab811c0dc7954345f9b13844c4b0d734df4f7c4896b2f12f"}

def verified_module(path, expected, name):
    import hashlib
    for parent in reversed([path.parent, *path.parent.parents]):
        before = parent.lstat()
        if not stat.S_ISDIR(before.st_mode) or parent.is_symlink():
            raise RuntimeError("Unsafe local source parent")
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != expected["bytes"]:
        raise RuntimeError("Wrong exact helper type or size")
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "computed_git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()}
    fields = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink")
    after = path.lstat()
    if actual != {k: expected[k] for k in actual} or any(getattr(before, k) != getattr(after, k) for k in fields):
        raise RuntimeError("Local helper identity or epoch changed")
    ast.parse(raw.decode("utf-8", errors="strict"), filename=str(path))
    info = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(info)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "a0_retry_six_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-a0-core14-retry-future-six-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact inactive A0 retry specification")
    require(spec["component"]["controller"]["computed_git_blob"] == "78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"
            and spec["component"]["spec"]["computed_git_blob"] == "8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94"
            and spec["component"]["binding_template"]["computed_git_blob"] == "0ba3763dbfa8a46de455ca1cf765dcee6a49374b",
            "Frozen repaired A0 component changed")
    require(spec["counts"] == {"parent_objects":25,"parent_context_files":60,"new_source_compiles":1,"new_object_replays":1,"new_full_audits":1,"new_full_endpoints":2,"explicit_arguments":14,"native_stages":3,"initial_context_files":62,"final_objects":26,"final_context_files":63,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"current_job_metadata_requests":1,"compact_archive_endpoint_requests":1,"compact_storage_transfers":1,"historical_archive_requests":0} and len(spec["source_files"]) == 9
            and spec["native_component_unchanged"] is True and spec["recursive_history_copies"] == 0,
            "Wrong one-target A0 scope or complete source closure")
    require(spec["component"]["prior_A0_native_attempts"] == 1
            and spec["component"]["prior_budget"]["aggregate_debit"] == {"wall_seconds": 11, "cpu_seconds": 11}
            and spec["component"]["prior_budget"]["aggregate_cpu_debit_is_nonmeasurement"] is True
            and spec["component"]["prior_budget"]["cumulative_native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800,
            "Original336 debit or unchanged finite ceilings differ")
    require(spec["compact_parent"]["artifact"]["id"] == 17951617177
            and spec["compact_parent"]["selection_record"] is None
            and spec["compact_parent"]["selection_identity_mode"] == "FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP",
            "Historical compact320 is only a carried local input")
    return spec, raw


def complete_record(record, label):
    require(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
            and type(record["bytes"]) is int and record["bytes"] >= 0
            and type(record["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and type(record["computed_git_blob"]) is str
            and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]),
            "Unbound or incomplete byte record: " + label)
    return record


def require_future_parent_ready(spec):
    """Complete parameterized logic; no request is permitted with unobserved authority."""
    require(FUTURE_SIX_ADAPTER_IMPLEMENTED is True
            and spec["skeleton"]["adapter_logic_complete"] is True
            and spec["skeleton"]["actual_parent_authority_bound"] is True,
            "The future six carrier has not been observed and bound by Root")
    p, ref = spec["parent"], spec["producer_reference"]
    for name in ("source_commit", "base_commit", "root_custody_review"):
        require(type(p[name]) is str and re.fullmatch("[0-9a-f]{40}", p[name]),
                "Unbound actual parent " + name)
    for name in ("run_id", "job_id", "selected_existing_files", "regular_files",
                 "total_uncompressed_bytes", "primary_payload_files"):
        require(type(p[name]) is int and p[name] > 0, "Unbound actual parent " + name)
    require(type(p["attempt"]) is int and p["attempt"] == 1
            and p["regular_files"] == p["selected_existing_files"] + 1
            and p["regular_files"] <= 1024 and p["primary_payload_files"] <= 4096
            and p["total_uncompressed_bytes"] <= 1610612736,
            "Wrong observed parent counts or finite expansion bound")
    for name in ("artifact", "primary_artifact"):
        art = p[name]
        require(type(art) is dict and set(art) == {"id", "bytes", "sha256"}
                and type(art["id"]) is int and art["id"] > 0
                and art["id"] not in spec["forbidden_artifact_ids"]
                and type(art["bytes"]) is int and art["bytes"] > 0
                and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", art["sha256"]),
                "Unbound actual parent " + name)
    require(p["artifact"]["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and p["artifact"]["id"] != p["primary_artifact"]["id"],
            "Wrong sole companion versus preserved primary authority")
    for name in ("manifest_record", "primary_binding_record", "actual_selector_record",
                 "actual_producer_controller_record", "actual_producer_spec_record",
                 "actual_producer_workflow_record"):
        complete_record(p[name], name)
        require(0 < p[name]["bytes"] <= spec["limits"]["small_json_bytes"], "Oversized fixed parent record")
    for actual, known in (("actual_selector_record", "selector"),
                          ("actual_producer_controller_record", "host"),
                          ("actual_producer_spec_record", "spec"),
                          ("actual_producer_workflow_record", "inactive_workflow")):
        expected_record(p[actual], ref[known], "Root-bound actual producer " + actual)
    success = p["observed_host_status"] == "SIX_NEW_MODULES_EIGHT_FULL_ENDPOINTS114_ACCEPTED"
    require(success or p["observed_host_status"] == "FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE",
            "A real success or failure outcome must be bound")
    for present, record, status in (
            ("observed_attempt_present", "observed_native_attempt_record", "observed_attempt_status"),
            ("observed_acceptance_present", "observed_acceptance_record", "observed_acceptance_status")):
        require(type(p[present]) is bool, "Unknown receipt presence is not observed absence")
        if p[present]:
            complete_record(p[record], record)
            require(0 < p[record]["bytes"] <= spec["limits"]["small_json_bytes"]
                    and type(p[status]) is str and 0 < len(p[status]) <= 128,
                    "Unbound genuine optional receipt/status")
        else:
            require(p[record] is None and p[status] is None, "Absent receipt has fabricated identity/status")
    require(not success or (p["observed_attempt_present"] and p["observed_acceptance_present"]
            and p["observed_attempt_status"] == p["observed_host_status"]
            and p["observed_acceptance_status"] == p["observed_host_status"]),
            "Successful parent requires actual full attempt and acceptance evidence")


def validate_a0_input_contract(spec, scope):
    selected = spec["strict_input_selection"]
    modules = sorted(name[:-6].replace("/", ".") for name in scope["parent_context"] if name.endswith(".olean"))
    require(modules == selected["base_modules"] and len(modules) == 25
            and sorted(scope["parent_context"]) == selected["base_context_paths"]
            and len(scope["parent_context"]) == 60
            and selected["base_objects"] == 25 and selected["base_files"] == 60
            and selected["extra_supplier_objects_installed"] == selected["six_objects_installed"]
                == selected["failed336_objects_installed"] == 0
            and selected["no_object_selected_from_parent_six_context"] is True,
            "Only the literal admitted25/core60 context may enter repaired A0")
    require(scope["retry_budget"] == spec["component"]["prior_budget"]
            and scope["retry_budget"]["aggregate_debit"] == {"wall_seconds": 11, "cpu_seconds": 11}
            and scope["retry_budget"]["cumulative_native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200},
            "The original336 conservative debit cannot be reset")

def source_preflight(spec, raw):
    require_future_parent_ready(spec)
    workspace, tmp = root_directory(os.environ["GITHUB_WORKSPACE"]), root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["packet_directory"]), "Wrong exact host directory")
    source = h.current_environment(spec)
    activation, _, arec = read_json(workspace / w["activation_path"], 65536)
    fields = {"schema", "state", "repository", "branch", "workflow_name", "job_key", "job_name",
              "workflow_path", "workflow_git_blob", "spec_git_blob", "controller_git_blob",
              "parent_artifact_id", "base_commit", "root_host_review", "fresh_carrier_clearance",
              "selector_git_blob"}
    require(set(activation) == fields
            and activation["schema"] == "p196-a0-core14-retry-future-six-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_SIX_COMPANION_FOR_A0_RETRY_CORE14",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "a0_retry_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="a0_retry_host.py")
    selector_record, selector_raw = file_record(workspace / w["companion_path"], 256 * 1024, True)
    require(selector_record["computed_git_blob"] == activation["selector_git_blob"], "Wrong companion source")
    ast.parse(selector_raw.decode("utf-8"), filename="compact_companion.py")
    inactive_record, inactive = file_record(workspace / w["inactive_path"], 256 * 1024, True)
    active_record, active = file_record(workspace / w["active_path"], 256 * 1024, True)
    require(active == inactive and active_record == inactive_record
            and active_record["computed_git_blob"] == activation["workflow_git_blob"],
            "Active workflow differs from its reviewed inactive body")
    require(h.git(workspace, ["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
            == [source["source_commit"], activation["base_commit"]], "Wrong sole clean base")
    delta = h.git(workspace, ["diff", "--name-status", "-z", activation["base_commit"],
                              source["source_commit"]]).decode("utf-8").split("\0")
    require(delta[-1] == "" and len(delta) == 5, "Activation must change exactly two paths")
    changed = {delta[j + 1]: delta[j] for j in (0, 2)}
    require(changed == {w["active_path"]: "A", w["activation_path"]: "M"}, "Unexpected activation path")
    require(h.git(workspace, ["status", "--porcelain=v1", "--untracked-files=all"]) == b"", "Dirty source checkout")
    template = dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None,
                    root_host_review=None, fresh_carrier_clearance=None)
    require(json.loads(h.git(workspace, ["show", activation["base_commit"] + ":" + w["activation_path"]])) == template,
            "Clean base lacks the exact inactive activation")
    records = {w["controller_path"]: own, w["spec_path"]: identity(raw), w["inactive_path"]: inactive_record,
               w["companion_path"]: selector_record}
    for row in spec["source_files"]:
        path = workspace / safe_relative(row["path"])
        actual, body = file_record(path, 16 * 1024 * 1024, True)
        expected_record(actual, projected(row), row["path"])
        if path.suffix == ".py":
            ast.parse(body.decode("utf-8"), filename=str(path))
        records[row["path"]] = actual
    for path, rec in records.items():
        require(identity(h.git(workspace, ["show", activation["base_commit"] + ":" + path])) == rec,
                "Reviewed source changed after the clean base")
    directory = workspace / safe_relative(spec["component"]["directory"])
    component = verified_module(directory / "a0_core14.py", spec["component"]["controller"],
                                "compact25_a0_core14_component")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["limits"] == spec["native_limits"]
            and component_spec["preparation_limits"] == spec["preparation_limits"]
            and component_spec["counts"]["native_stages"] == 3
            and component_spec["counts"]["explicit_arguments"] == 14,
            "Frozen A0 core14 scope or finite limits changed")
    validate_a0_input_contract(spec, component_spec)
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-a0-core14-retry-future-six-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class AZeroHost(h.RemainingFourHost):
    """Five reviewed request methods and three bounded local ZIP methods are inherited."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.parent_validated, self.component_started = False, False
        self.future_six_authenticated = False
        self.compact_record = self.parent_manifest_record = self.parent_binding_record = None
        self.parent_member_records = {}
        self.status, self.native_failure = "STARTED_NO_NATIVE_ACCEPTANCE", None
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "retained", "metadata", "receipts", "source"):
            (self.out / name).mkdir(mode=0o700)
        for relative in ("materialized_input_directory", "runtime_directory", "child_work_directory"):
            target = tmp / spec["paths"][relative]
            require(not target.exists() and not target.is_symlink(), "Existing owned component output")
        new_json(self.out / "receipts/source-preflight.json", source, self.out)
        for relative, rec in source["source_records"].items():
            actual, data = file_record(workspace / safe_relative(relative), rec["bytes"], True)
            expected_record(actual, rec, relative)
            new_bytes(self.out / "source" / safe_relative(relative), data, self.out, readonly=True)

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"), {
            **self.source, "schema": "p196-a0-core14-retry-future-six-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_future_six(self, path):
        """Authenticate the complete bound companion; only its carried compact320 enters repaired A0."""
        require_future_parent_ready(self.spec)
        p, ref, lim = self.spec["parent"], self.spec["producer_reference"], self.spec["limits"]
        expected_counts = {"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,
                           "parent_storage_transfers": 1}
        require(self.counts == expected_counts and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],
                "The one genuine current companion must be completely acquired first")
        prefix = p["output_prefix"]
        snapshot = self.out / self.spec["paths"]["parent_snapshot"]
        require(not snapshot.exists() and not snapshot.is_symlink(), "Existing parent snapshot")
        snapshot.mkdir(mode=0o700)
        with zipfile.ZipFile(path, "r") as archive:
            members = self.zip_members(archive, 2048, p["total_uncompressed_bytes"])
            require(len(members) == p["regular_files"]
                    and sum(info.file_size for info in members.values()) == p["total_uncompressed_bytes"]
                    and p["manifest_member"] in members, "Wrong bound complete companion inventory")
            manifest, manifest_raw = self.read_member(archive, members[p["manifest_member"]], p["manifest_record"])
            require(manifest["schema"] == p["expected_manifest_schema"]
                    and manifest["status"] == "COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION"
                    and all(manifest[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and manifest["source_output_prefix"] == prefix
                    and manifest["manifest_member"] == p["manifest_member"]
                    and manifest["selected_existing_files"] == p["selected_existing_files"]
                    and manifest["complete_artifact_regular_files"] == p["regular_files"]
                    and manifest["selected_existing_bytes"] + len(manifest_raw) == p["total_uncompressed_bytes"]
                    and manifest["no_truncation"] is True
                    and manifest["native_acceptance_claimed_by_selector"] is False,
                    "Wrong Root-bound companion manifest or execution")
            for key in ("copies", "hardlinks", "provider_requests", "native_processes", "new_ledger_entries"):
                require(type(manifest[key]) is int and manifest[key] == 0, "Wrong selector zero count")
            require(manifest["whole_primary_artifact_retained"] is True
                    and manifest["complete_primary_member_table_is_included"] is True
                    and manifest["recursive_history_copies"] == 0
                    and manifest["parentA0_full_payloads_in_companion"] is False
                    and manifest["A0_objects_installed_into_six"] == 0
                    and manifest["selection_rule"] == {
                        "single_member": p["compact_member"], "whole_prefixes": p["selection_prefixes"],
                        "extra_exact_parent_provenance": p["extra_exact_parent_provenance"],
                        "plus_original_primary_binding": p["primary_binding_member"],
                        "exclude_all_other_primary_members": True}
                    and manifest["upload_root_contract"] == "RUNNER_TEMP; exact paths, no suffix matching"
                    and manifest["native_scope"] == p["producer_scope"]
                    and manifest["caps"] == {"selected_files_including_manifest": 1024,
                        "selected_bytes_including_manifest": 1610612736, "selection_wall_seconds": 240},
                    "The complete producer selection contract differs")
            require(manifest["selector"]["repository_path"] == ref["workflow"]["companion_path"]
                    and manifest["workflow_name"] == ref["workflow"]["name"]
                    and manifest["job_name"] == ref["workflow"]["job_name"],
                    "Wrong literal producer paths or job")
            expected_record(complete_record(manifest["selector"]["record"], "selector"),
                            p["actual_selector_record"], "actual producer selector")
            expected_record(complete_record(manifest["selector"]["frozen_host_record"], "producer host"),
                            p["actual_producer_controller_record"], "actual producer host")
            upload = manifest["primary_upload"]
            require(upload["outcome"] == "success"
                    and upload["artifact_id"] == p["primary_artifact"]["id"]
                    and upload["archive_sha256"] == p["primary_artifact"]["sha256"]
                    and upload["archive_bytes"] is None
                    and upload["authority"] == "Original successful upload-artifact action outputs",
                    "Preserve the actual primary upload and its original unknown size field")
            rows = manifest["files"]
            require(type(rows) is dict and len(rows) == p["selected_existing_files"]
                    and set(members) == set(rows) | {p["manifest_member"]},
                    "Missing, additional or unlisted companion member")
            for name, record in rows.items():
                safe_relative(name)
                complete_record(record, name)
                require(name.startswith(prefix) and members[name].file_size == record["bytes"],
                        "Wrong exact selected root or declared member size")
            require(sum(row["bytes"] for row in rows.values()) == manifest["selected_existing_bytes"],
                    "Selected expansion total differs")
            binding_name = prefix + p["primary_binding_member"]
            require(manifest["primary_binding_member"] == binding_name and binding_name in rows,
                    "Wrong exact original primary binding path")
            expected_record(complete_record(manifest["primary_binding_record"], "primary binding"),
                            p["primary_binding_record"], "Root-bound primary binding")
            expected_record(rows[binding_name], p["primary_binding_record"], "binding/manifest correspondence")
            binding, binding_raw = self.read_member(archive, members[binding_name], p["primary_binding_record"])
            require(binding["schema"] == p["expected_primary_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["whole_future_a0_verified"] is True
                    and binding["whole_future_a0_member"] == "original/current-a0-compact.zip"
                    and binding["retained_compact320_verified"] is True
                    and binding["retained_compact320_member"] == p["compact_member"]
                    and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                    and binding["A0_native_objects_installed_into_six"] == 0
                    and binding["historical_archive_endpoint_requests"] == binding["recursive_history_copies"] == 0
                    and binding["selected_scope"] == p["producer_scope"]
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0,
                    "The exact complete parent custody boundary differs")
            original_files = binding["files"]
            require(type(original_files) is dict
                    and len(original_files) == binding["copied_files"] == manifest["primary_payload_files"]
                    == p["primary_payload_files"], "Wrong complete primary table size")
            for name, record in original_files.items():
                safe_relative(name)
                complete_record(record, name)
            extras = p["extra_exact_parent_provenance"]
            require(type(extras) is list and len(extras) == len(set(extras)) == 2
                    and all(name in original_files for name in extras)
                    and manifest["preserved_parent_manifest_and_binding"]
                        == {name: original_files[name] for name in extras},
                    "Exactly the two literal parent-provenance rows must be preserved")
            selected = sorted(name for name in original_files if name == p["compact_member"]
                              or name.startswith(tuple(p["selection_prefixes"])) or name in extras)
            require(set(rows) == {prefix + name for name in selected} | {binding_name},
                    "Companion is not the full selected-member bijection")
            require("original/current-a0-compact.zip" in original_files
                    and prefix + "original/current-a0-compact.zip" not in rows
                    and not any(name.startswith(prefix + "input/") for name in rows),
                    "Recursive whole-parent or expanded input payload is not permitted")
            expected_record(complete_record(manifest["excluded_whole_future_a0_record"], "excluded parent"),
                            original_files["original/current-a0-compact.zip"], "preserved excluded parent record")
            for name in selected:
                expected_record(rows[prefix + name], original_files[name], "primary selection " + name)
            compact_name = prefix + p["compact_member"]
            compact_record = rows[compact_name]
            compact_authority = self.spec["compact_parent"]["artifact"]
            require(compact_record["bytes"] == compact_authority["bytes"]
                    and compact_record["sha256"] == compact_authority["sha256"]
                    and manifest["compact320_artifact"] == compact_authority,
                    "Carried compact320 is not the exact admitted original")
            expected_record(manifest["compact320_record"], compact_record, "compact manifest record")
            expected_record(projected(binding["retained_compact320_record"]), compact_record,
                            "compact complete-binding record")
            new_bytes(snapshot / safe_relative(p["manifest_member"]), manifest_raw, snapshot, readonly=True)
            for name in sorted(rows):
                destination = (self.out / self.spec["paths"]["compact_archive"] if name == compact_name
                               else snapshot / safe_relative(name))
                self.stream_member(archive, members[name], rows[name], destination)
            self.compact_record = compact_record
            self.parent_manifest_record = identity(manifest_raw)
            self.parent_binding_record = identity(binding_raw)
            self.parent_member_records = rows

            def original_json(relative):
                name = prefix + relative
                require(name in rows and name != compact_name, "Required original JSON is absent")
                value, _, record = read_json(snapshot / safe_relative(name), lim["small_json_bytes"])
                expected_record(record, rows[name], "actual six original " + relative)
                return value

            producer = original_json("source/" + ref["workflow"]["spec_path"])
            require(producer["schema"] == "p196-original18-six-retry-future-a0-host-spec-v1"
                    and producer["workflow"] == ref["workflow"]
                    and producer["repository"] == self.spec["repository"]
                    and producer["branch"] == self.spec["branch"],
                    "Wrong exact archived producer specification")
            producer_rows = {row["path"]: projected(row) for row in producer["source_files"]}
            require(len(producer_rows) == len(producer["source_files"]) == 42, "Wrong producer input closure")
            producer_rows.update({
                ref["workflow"]["controller_path"]: p["actual_producer_controller_record"],
                ref["workflow"]["spec_path"]: p["actual_producer_spec_record"],
                ref["workflow"]["inactive_path"]: p["actual_producer_workflow_record"],
                ref["workflow"]["companion_path"]: p["actual_selector_record"]})
            source = original_json("receipts/source-preflight.json")
            result = original_json("receipts/host-result.json")
            job = original_json("receipts/current-job-binding.json")
            jobs = original_json("metadata/current-jobs.original.json")
            require(source["schema"] == p["expected_source_schema"]
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
                    and source["repository"] == self.spec["repository"] and source["branch"] == self.spec["branch"]
                    and source["workflow_name"] == ref["workflow"]["name"]
                    and source["job_key"] == ref["workflow"]["job_key"]
                    and source["job_name"] == ref["workflow"]["job_name"]
                    and source["workflow_path"] == ref["workflow"]["active_path"]
                    and source["changed_paths"] == {ref["workflow"]["active_path"]: "A",
                                                     ref["workflow"]["activation_path"]: "M"}
                    and source["provider_requests_before_source_gate"] == 0
                    and source["source_records"] == producer_rows and len(producer_rows) == 46,
                    "All forty-six literal producer-source records and actual source joins are required")
            for relative, record in producer_rows.items():
                complete_record(record, relative)
                name = prefix + "source/" + relative
                require(name in rows, "Missing producer source snapshot")
                expected_record(rows[name], record, "exact producer source " + relative)
            require({name for name in rows if name.startswith(prefix + "source/")}
                    == {prefix + "source/" + name for name in producer_rows},
                    "Unexpected producer-source snapshot")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and job["source_records"] == producer_rows,
                    "Wrong original current-job binding")
            expected_record(job["raw_metadata_record"], rows[prefix + "metadata/current-jobs.original.json"],
                            "original current-job metadata pointer")
            require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong original job count")
            meta = jobs["jobs"][0]
            require(meta["id"] == p["job_id"] and meta["run_id"] == p["run_id"]
                    and meta["head_sha"] == p["source_commit"] and meta["status"] == "in_progress"
                    and meta["name"] == ref["workflow"]["job_name"]
                    and meta["workflow_name"] == ref["workflow"]["name"]
                    and meta["head_branch"] == self.spec["branch"]
                    and meta["url"] == "https://api.github.com/repos/" + self.spec["repository"]
                                      + "/actions/jobs/" + str(p["job_id"]),
                    "The original pre-intake job observation belongs to another physical execution")
            require(result["schema"] == p["expected_result_schema"]
                    and all(result[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and result["status"] == p["observed_host_status"]
                    and result["request_counts"] == expected_counts
                    and result["future_a0_complete_byte_authority_validated"] is True
                    and result["A0_objects_installed_into_six"] == 0
                    and result["native_scope"] == p["producer_scope"]
                    and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                    and result["accepted_prefix_recompilations"] == result["accepted_prefix_replays"] == 0,
                    "Actual parent outcome or preserved custody differs from Root's observation")

            def optional_original(name, pointer, presence, record_key, status_key, schema):
                present = p[presence]
                expected = binding[pointer]
                if not present:
                    require(expected is None and name not in original_files and prefix + name not in rows,
                            "Root-observed absent receipt is actually present")
                    return None
                require(name in original_files and prefix + name in rows, "Root-observed original receipt is missing")
                expected_record(complete_record(expected, pointer), p[record_key], "Root-bound optional receipt")
                expected_record(original_files[name], p[record_key], "complete optional receipt pointer")
                value = original_json(name)
                require(value["schema"] == schema and value["status"] == p[status_key]
                        and all(value[k] == p[k] for k in
                                ("source_commit", "base_commit", "run_id", "job_id", "attempt")),
                        "Original optional receipt has another schema, outcome or physical execution")
                return value

            attempt = optional_original("child/evidence/attempt-result.json", "observed_attempt",
                "observed_attempt_present", "observed_native_attempt_record", "observed_attempt_status",
                "p196-original18-six-return-oldest-attempt-v1")
            acceptance = optional_original("child/evidence/original18-six-acceptance.json", "observed_six_acceptance",
                "observed_acceptance_present", "observed_acceptance_record", "observed_acceptance_status",
                "p196-original18-six-return-oldest-scoped-acceptance-v1")
            success = result["status"] == "SIX_NEW_MODULES_EIGHT_FULL_ENDPOINTS114_ACCEPTED"
            if success:
                require(result["failure"] is None and result["native_failure"] is None
                        and result["component_started"] is True
                        and result["compact_input_byte_authority_validated"] is True
                        and attempt is not None and acceptance is not None
                        and attempt["status"] == acceptance["status"] == result["status"],
                        "Reported six success lacks its actual full original receipts")
            else:
                require(result["failure"] is not None, "Failed six evidence cannot be relabelled as success")
            if attempt is not None:
                require(attempt["canonical_ledger_written"] is False
                        and attempt["provider_requests_by_component"] == 0,
                        "Unexpected provider or ledger action in original six attempt")
            observation = manifest["observed_original_outcome"]
            expected_observation = {
                "host_status": result["status"], "failure": result["failure"],
                "native_failure": result["native_failure"], "component_started": result["component_started"],
                "attempt_status": None if attempt is None else attempt["status"],
                "scoped_acceptance_status": None if acceptance is None else acceptance["status"],
                "qualification": "HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW" if success
                                 else "HOST_FAILED; retained original receipts do not override that outcome"}
            require(observation == expected_observation, "Manifest changed the original outcome qualification")

            # Preserve the two original parent host bindings without treating them as A0 native31.
            component_bindings = {}
            for relative in ("receipts/current-component-binding.json",
                             "receipts/materialized-component-binding.json"):
                if relative in original_files:
                    component_bindings[relative] = original_json(relative)
            if result["component_started"]:
                require(len(component_bindings) == 2, "Started six component lacks its two original host bindings")
            if "receipts/materialized-component-binding.json" in component_bindings:
                require("receipts/current-component-binding.json" in component_bindings,
                        "Materialized binding has no original Root-bound precursor")
            for value in component_bindings.values():
                require(value["schema"] == "p196-original18-six-return-oldest-run-binding-v1"
                        and value["state"] == "ROOT_BOUND_COMPACT25_AND_EXISTING_SUPPLIERS_FOR_SIX_FRESH"
                        and value["supplier_mode"] == "RESTORE_ACCEPTED25_MERGE_EXISTING3_BUILD_SIX_NEW"
                        and all(value[k] == p[k] for k in
                                ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                        and value["workflow_name"] == ref["workflow"]["name"]
                        and value["job_name"] == ref["workflow"]["job_key"]
                        and value["root_input_review"] == source["root_host_review"]
                        and value["provider_requests_by_component"] == 0,
                        "Original host component binding is not the SAME physical six execution")
                expected_record(projected(value["scope_record"]), producer["component"]["spec"],
                                "original component scope")
                expected_record(projected(value["controller_record"]), producer["component"]["controller"],
                                "original component controller")
                require(value["compact_parent"]["artifact_id"] == compact_authority["id"]
                        and value["compact_parent"]["archive_record"] == {
                            "bytes": compact_authority["bytes"], "sha256": compact_authority["sha256"]},
                        "Original component did not use the exact carried compact320")
            if "receipts/current-component-binding.json" in component_bindings:
                before = component_bindings["receipts/current-component-binding.json"]
                require(before["input_root"] is None and before["runtime_root"] is None
                        and before["whole_current_carrier_custody"] is None,
                        "Original pre-materialization binding was rewritten")
                if "receipts/materialized-component-binding.json" in component_bindings:
                    location = Path(before["whole_compact_carrier_custody"])
                    require(location.is_absolute() and len(location.parents) >= 3
                            and location.name == "compact320.zip" and location.parent.name == "retained"
                            and location.parents[1].name == producer["paths"]["output_directory"],
                            "Wrong original carried compact path")
                    expected_materialized = dict(before)
                    expected_materialized.update(
                        input_root=str(location.parents[2] / producer["paths"]["materialized_input_directory"]),
                        runtime_root=str(location.parents[2] / producer["paths"]["runtime_directory"]),
                        whole_current_carrier_custody=str(location))
                    require(component_bindings["receipts/materialized-component-binding.json"]
                            == expected_materialized, "Original three-field materialization join differs")

            # The complete original six scope is an authority comparison, never a source of installed objects.
            parent_scope = original_json("source/" + producer["component"]["directory"] + "/scope.json")
            require(parent_scope["parent_context"] == self.scope["parent_context"]
                    and parent_scope["runtime"] == self.scope["runtime"]
                    and parent_scope["admitted_parent"] == self.scope["admitted_parent"]
                    and parent_scope["retry_budget"] == producer["component"]["prior_budget"]
                    and parent_scope["retry_budget"]["aggregate_debit"] == {"wall_seconds": 76, "cpu_seconds": 76}
                    and parent_scope["retry_budget"]["cumulative_native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200},
                    "The historical six base/runtime/debit does not equal its frozen source contract")
            targets = parent_scope["targets"]
            target_modules = {row["module"] for row in targets}
            require(len(targets) == len(target_modules) == 6
                    and sum(len(row["endpoints"]) for row in targets) == 8
                    and producer["component"]["unchanged_scope"] == p["producer_scope"],
                    "The actual producer's mathematical scope changed")
            if attempt is not None:
                require(attempt["partial_object_presence_is_not_acceptance"] is True
                        and attempt["retained_prefix_native_runs"] == 0
                        and type(attempt["accepted_fresh_modules"]) is dict
                        and set(attempt["accepted_fresh_modules"]) <= target_modules
                        and type(attempt["present_fresh_objects"]) is dict
                        and set(attempt["present_fresh_objects"]) <= target_modules,
                        "Partial six output cannot be relabelled as a new A0 input")
            if acceptance is not None:
                require(acceptance["fresh_module_count"] == 6
                        and acceptance["fresh_full_endpoint_count"] == 8
                        and acceptance["fresh_explicit_arguments"] == 114
                        and acceptance["fresh_source_compilations"] == acceptance["fresh_same_object_replays"]
                            == acceptance["fresh_full_imported_audits"] == 6
                        and acceptance["canonical_ledger_written"] is False,
                        "An original acceptance receipt must retain its literal six-source scope")
            # These current six input validations remain original observations, not A0 installation authority.
            for pointer, relative in (
                    ("observed_parent_validation", "child/evidence/compact25-validation.json"),
                    ("observed_accepted28_validation", "child/evidence/accepted28-validation.json"),
                    ("observed_original329_cost_validation", "child/evidence/prior-original329-cost-validation.json")):
                observed = binding[pointer]
                if observed is None:
                    require(relative not in original_files, "Absent six input pointer has an original member")
                else:
                    require(prefix + relative in rows, "Observed six input validation was omitted")
                    expected_record(projected(observed), original_files[relative], "original six input validation")
            require(manifest["current_supplier_validation_record"] == binding["observed_accepted28_validation"]
                    and manifest["prior_original329_cost_validation_record"] == binding["observed_original329_cost_validation"]
                    and manifest["prior_original329_budget_contract"] == producer["component"]["prior_budget"]
                    and manifest["strict_six_input_objects"] == 28 and manifest["strict_six_input_files"] == 71,
                    "The original six supplier/cost observations were rewritten")
            if success:
                require(binding["observed_accepted28_validation"] is not None
                        and binding["observed_original329_cost_validation"] is not None,
                        "Reported six success lacks its original input-validation receipts")

            # Preserve exactly the two direct A0 metadata originals, without reconstructing its omitted ZIP.
            pp = producer["parent"]
            require(manifest["original_parent_future_a0"] == binding["future_a0_parent_artifact"] == pp["artifact"]
                    and extras == [
                        producer["paths"]["parent_snapshot"] + "/" + pp["manifest_member"],
                        producer["paths"]["parent_snapshot"] + "/" + pp["output_prefix"] + pp["primary_binding_member"]],
                    "Fixed direct-parent provenance or former carrier authority differs")
            old_manifest_name, old_binding_name = extras
            expected_record(original_files[old_manifest_name], pp["manifest_record"], "literal carried A0 manifest")
            expected_record(original_files[old_binding_name], pp["primary_binding_record"], "literal carried A0 binding")
            old_manifest = original_json(old_manifest_name)
            old_binding = original_json(old_binding_name)
            require(old_manifest["schema"] == pp["expected_manifest_schema"]
                    and all(old_manifest[k] == pp[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and old_manifest["manifest_member"] == pp["manifest_member"]
                    and old_manifest["primary_binding_member"] == pp["output_prefix"] + pp["primary_binding_member"]
                    and old_binding["schema"] == pp["expected_primary_schema"]
                    and old_binding["source_commit"] == pp["source_commit"]
                    and str(old_binding["run_id"]) == str(pp["run_id"])
                    and str(old_binding["attempt"]) == "1",
                    "The retained original A0 metadata belongs to another execution")
            expected_record(old_manifest["primary_binding_record"], pp["primary_binding_record"],
                            "direct parent manifest/binding join")
            for record in (old_manifest["compact320_record"],
                           old_manifest["files"][pp["output_prefix"] + pp["compact_member"]],
                           old_binding["retained_compact320_record"],
                           old_binding["files"][pp["compact_member"]], result["retained_compact320_record"]):
                expected_record(projected(record), compact_record, "lossless carried compact320 correspondence")
            validation_name = "receipts/future-a0-compact-authentication.json"
            validation = original_json(validation_name)
            expected_record(binding["observed_future_a0_validation"], original_files[validation_name],
                            "producer's direct A0 validation pointer")
            require(validation["schema"] == "p196-six-retry-future-a0-compact-authentication-v1"
                    and validation["status"] == "WHOLE_A0_COMPANION_ALL_SELECTED_MEMBERS_AND_CARRIED320_AUTHENTICATED"
                    and all(validation[k] == pp[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and validation["current_compact_artifact"] == pp["artifact"]
                    and validation["authenticated_regular_files"] == pp["regular_files"]
                    and validation["authenticated_uncompressed_bytes"] == pp["total_uncompressed_bytes"]
                    and validation["original_selected_member_records"] == old_manifest["files"]
                    and validation["retained_compact_artifact"] == compact_authority
                    and validation["original_observed_outcome"] == old_manifest["observed_original_outcome"]
                    and validation["original_observed_outcome"]["host_status"] == pp["observed_host_status"]
                    and validation["A0_objects_installed_into_six"] == validation["A0_endpoint_credit"] == 0
                    and validation["accepted_base_objects_to_restore"] == 25
                    and validation["accepted_base_context_files_to_restore"] == 60
                    and validation["separately_admitted_supplier_objects"] == 3
                    and validation["strict_retained_objects"] == 28
                    and validation["strict_retained_context_files"] == 71
                    and validation["whole_prior332_reconstructed"] is False
                    and validation["historical_archive_endpoint_requests"] == 0
                    and validation["native_acceptance_claimed"] is False,
                    "The actual producer's original A0 custody validation differs")
            require(manifest["original_external_A0_outcome"] == validation["original_observed_outcome"],
                    "The original failed A0 outcome cannot be replaced")
            expected_record(validation["manifest_record"], original_files[old_manifest_name], "A0 validation/manifest")
            expected_record(validation["primary_binding_record"], original_files[old_binding_name], "A0 validation/binding")
            expected_record(validation["retained_compact_record"], compact_record, "A0 validated compact320")
            excluded = original_files[producer["paths"]["archive"]]
            require(excluded["bytes"] == pp["artifact"]["bytes"] and excluded["sha256"] == pp["artifact"]["sha256"],
                    "The excluded whole A0 record is not the genuine former artifact")
            for record in (result["whole_future_a0_record"], validation["whole_current_compact_record"]):
                expected_record(projected(record), excluded, "original whole A0 custody record")
            export_name = producer["parent_raw_export"]["receipt"]
            exported = original_json(export_name)
            expected_record(manifest["original_parent_bindings_export"], original_files[export_name],
                            "original parent metadata-export pointer")
            require(exported["schema"] == "p196-six-retry-parent-a0-bindings-export-v1"
                    and exported["status"] == "ALL_PRESENT_SELECTED_PARENT_ORIGINALS_EXPORTED"
                    and exported["provider_requests"] == exported["native_processes"] == exported["reconstructed_records"] == 0
                    and exported["native_acceptance_claimed"] is False,
                    "The actual original parent export was not completed")
            for name, record in exported["files"].items():
                require(name in producer["parent_raw_export"]["fixed_members"] and name in original_files,
                        "Parent export has a nonoriginal member")
                expected_record(projected(record), original_files[name], "original exported metadata record")
            validate_a0_input_contract(self.spec, self.scope)
            self.remaining()
        self.future_six_authenticated = True
        new_json(self.out / "receipts/future-six-compact-authentication.json", {
            "schema": "p196-a0-retry-future-six-compact-authentication-v1",
            "status": "WHOLE_SIX_COMPANION_ALL_SELECTED_MEMBERS_AND_CARRIED320_AUTHENTICATED",
            "source_commit": p["source_commit"], "base_commit": p["base_commit"],
            "run_id": p["run_id"], "job_id": p["job_id"], "attempt": 1,
            "current_compact_artifact": p["artifact"], "whole_current_compact_record": self.archive_record,
            "manifest_record": self.parent_manifest_record, "primary_binding_record": self.parent_binding_record,
            "authenticated_regular_files": p["regular_files"],
            "authenticated_uncompressed_bytes": p["total_uncompressed_bytes"],
            "retained_compact_record": self.compact_record, "retained_compact_artifact": compact_authority,
            "original_observed_outcome": expected_observation,
            "observed_attempt_record": p["observed_native_attempt_record"],
            "observed_acceptance_record": p["observed_acceptance_record"],
            "original_primary_upload": upload, "original_selected_member_records": rows,
            "producer_source_records": producer_rows,
            "preserved_parent_provenance_records": {name: original_files[name] for name in extras},
            "host_component_binding_records": {name: original_files[name] for name in component_bindings},
            "actual_root_custody_review": p["root_custody_review"],
            "six_objects_installed_into_A0": 0, "six_endpoint_credit": 0,
            "extra_supplier_objects_installed_into_A0": 0, "failed336_objects_installed_into_A0": 0,
            "accepted_base_objects_to_restore": 25, "accepted_base_context_files_to_restore": 60,
            "strict_selected_input_modules": self.spec["strict_input_selection"]["base_modules"],
            "strict_selected_context_paths": self.spec["strict_input_selection"]["base_context_paths"],
            "whole_prior_A0_reconstructed": False, "historical_archive_endpoint_requests": 0,
            "native_acceptance_claimed": False}, self.out)

    def actual_component_binding(self):
        directory = self.workspace / safe_relative(self.spec["component"]["directory"])
        rec, body = file_record(directory / "run-binding.inactive.json",
                                self.spec["component"]["binding_template"]["bytes"], True)
        expected_record(rec, projected(self.spec["component"]["binding_template"]), "frozen component template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_SOURCE_ONLY_A0_CORE14_FUTURE_COMPACT25_UNBOUND"
                and binding["parent"] == self.scope["admitted_parent"],
                "Wrong exact inactive component")
        for name in ("source_commit", "base_commit", "run_id", "job_id", "attempt", "workflow_name",
                     "job_name", "root_input_review", "input_root", "runtime_root",
                     "whole_current_carrier_custody", "whole_compact_carrier_custody"):
            require(binding[name] is None, "Inactive component contains guessed current authority")
        parent = self.spec["compact_parent"]
        compact = dict(binding["compact_parent"])
        require(compact["status"] == "UNBOUND_NO_COMPACT_ARCHIVE_OBSERVED"
                and all(compact[name] is None for name in (
                    "source_commit", "base_commit", "run_id", "job_id", "attempt", "artifact_id",
                    "archive_record", "selection_record", "primary_binding_record", "selected_files",
                    "archive_files", "primary_artifact_id", "primary_archive_record", "root_custody_review")),
                "Inactive compact input contains guessed measured fields")
        compact.update(
            status="ROOT_AUTHENTICATED_COMPACT25_CUSTODY",
            source_commit=parent["source_commit"], base_commit=parent["base_commit"],
            run_id=parent["run_id"], job_id=parent["job_id"], attempt=parent["attempt"],
            artifact_id=parent["artifact"]["id"],
            archive_record={k: parent["artifact"][k] for k in ("bytes", "sha256")},
            selection_record=parent["selection_record"],
            selection_identity_mode=parent["selection_identity_mode"],
            primary_binding_record=parent["primary_binding_record"],
            selected_files=parent["selected_files"], archive_files=parent["regular_files"],
            primary_artifact_id=parent["primary_artifact"]["id"],
            primary_archive_record={k: parent["primary_artifact"][k] for k in ("bytes", "sha256")},
            root_custody_review=parent["root_custody_review"])
        binding.update(
            state="ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_A0_CORE14",
            source_commit=self.source["source_commit"], base_commit=self.source["base_commit"],
            run_id=self.source["run_id"], job_id=self.job_id, attempt=1,
            workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"], compact_parent=compact,
            whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"]))
        self.component.check_binding(binding, self.scope)
        path = self.out / "receipts/current-component-binding.json"
        raw = h.json_bytes(binding)
        new_bytes(path, raw, self.out, readonly=True)
        return binding, raw, path

    def execute_component(self):
        binding, original_binding_raw, binding_path = self.actual_component_binding()
        self.remaining()
        try:
            prepared = self.component.CompactInput(self.scope, binding)
            self.prepared = prepared
            prepared.authenticate().materialize_runtime()
            self.remaining()
            require(prepared.root == self.tmp / self.spec["paths"]["materialized_input_directory"]
                    and prepared.runtime == self.tmp / self.spec["paths"]["runtime_directory"]
                    and prepared.archive == self.out / self.spec["paths"]["compact_archive"],
                    "Component uses another physical input/runtime/carrier path")
            for relative, expected in self.source["source_records"].items():
                current = file_record(self.workspace / safe_relative(relative), expected["bytes"], tick=self.remaining)
                expected_record(current, expected, "pre-native source " + relative)
            binding = dict(binding)
            binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),
                           whole_current_carrier_custody=str(prepared.archive))
            bound_raw = h.json_bytes(binding)
            new_bytes(self.out / "receipts/materialized-component-binding.json", bound_raw, self.out, readonly=True)
            gate = self.component.AZeroCore(self.scope, self.scope_raw, binding, bound_raw, prepared)
            self.gate = gate
            self.g.write_new(gate.evidence / "binding.root.original.json", original_binding_raw, True)
            for relative, expected in self.source["source_records"].items():
                path = self.workspace / safe_relative(relative)
                protected = self.g.file_record(path, expected["bytes"])
                self.g.require_identity(protected, self.component.pin(expected), "protected current source " + relative)
                gate.protected_inputs[str(path)] = protected
            gate.protected_inputs[str(binding_path)] = self.g.file_record(binding_path, len(original_binding_raw))
            self.remaining()
            self.parent_validated = True
            self.component_started = True
            self.status = "RUNNING_ONLY_A0_CORE_COMPILE_REPLAY_AND_TWO_FULL7_AUDITS"
            failure = None
            try:
                gate.run()
            except BaseException as error:
                failure = failure_record(error)
            finally:
                try:
                    gate.close_receipt(failure)
                except BaseException as error:
                    if failure is None:
                        failure = failure_record(error)
            self.native_failure = failure
            require(failure is None and not gate.export_errors,
                    "A0 core14 gate failed; exact original stage streams remain retained")
            self.status = gate.status
        except BaseException as error:
            if self.gate is None and self.prepared is not None:
                new_json(self.out / "receipts/component-preparation-failure.json", {
                    "schema": "p196-a0-core14-retry-future-six-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        require_future_parent_ready(self.spec)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Current metadata and the one bound six companion need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_future_six(path)
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-a0-core14-retry-future-six-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_A0_CORE14_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "component_started": self.component_started, "request_counts": self.counts,
            "whole_future_six_record": self.archive_record,
            "retained_compact320_record": self.compact_record,
            "future_six_complete_byte_authority_validated": self.future_six_authenticated,
            "six_new_objects_installed_into_A0": 0,
            "compact_input_byte_authority_validated": self.parent_validated,
            "native_scope": self.spec["component"]["unchanged_scope"],
            "accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "historical_archive_endpoint_requests": 0,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from native31."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-a0-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "A0_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8200000000
            and cfg["maximum_files"] == 2
            and all(cfg[k] == 0 for k in ("native31_members_added", "original_bytes_rewritten",
                    "missing_originals_synthesized", "provider_requests", "native_processes")),
            "Wrong fixed original-binding export contract")
    root_directory(str(out))
    started = time.monotonic()
    emitted, total = 0, 0
    files, missing, errors = {}, [], []
    source = {"source_commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}

    def remaining():
        require(time.monotonic() - started < cfg["wall_seconds"],
                "Original-binding export time bound exhausted")

    def emit(kind, value):
        nonlocal emitted
        remaining()
        line = cfg["prefix"] + "_" + kind + " " + json.dumps(
            value, sort_keys=True, separators=(",", ":"))
        size = len(line.encode("utf-8")) + 1
        require(emitted + size <= cfg["console_bytes"],
                "Original-binding console byte bound exhausted")
        print(line, flush=True)
        emitted += size

    for ordinal, member in enumerate(cfg["members"]):
        path = out / safe_relative(member)
        if not path.exists() and not path.is_symlink():
            missing.append(member)
            continue
        try:
            remaining()
            record, raw = file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)
            require(identity(raw) == record, "Original-binding complete byte identity differs")
            total += len(raw)
            require(total <= cfg["total_original_bytes"],
                    "Original-binding aggregate raw byte bound exhausted")
            chunks = max(1, (len(raw) + cfg["chunk_raw_bytes"] - 1) // cfg["chunk_raw_bytes"])
            transfer = cfg["first_transfer_id"] + ordinal
            header = {"schema": cfg["schema"], **source, "transfer_id": transfer,
                      "member": member, "record": record, "chunks": chunks,
                      "chunk_raw_bytes": cfg["chunk_raw_bytes"],
                      "native_acceptance_claimed": False}
            emit("BEGIN", header)
            for number in range(chunks):
                part = raw[number * cfg["chunk_raw_bytes"]:(number + 1) * cfg["chunk_raw_bytes"]]
                encoded = base64.b64encode(part).decode("ascii")
                require(len(encoded) <= cfg["chunk_base64_bytes"],
                        "Original-binding encoded chunk bound exhausted")
                emit("CHUNK", {"transfer_id": transfer, "member": member,
                               "index": number, "count": chunks, "base64": encoded})
            emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})
            files[member] = record
        except BaseException as error:
            errors.append({"member": member, **failure_record(error)})
    report = {"schema": cfg["schema"],
              "status": "ALL_TWO_ORIGINAL_BINDINGS_EXPORTED" if len(files) == 2 and not errors
                        else "PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE",
              **source, "files": files, "missing_originals": missing, "export_errors": errors,
              "raw_original_bytes_read": total, "raw_frame_console_bytes": emitted,
              "caps": cfg, "native31_members_added": 0,
              "native_acceptance_claimed": False, "original_bytes_rewritten": 0,
              "missing_originals_synthesized": 0, "provider_requests": 0, "native_processes": 0}
    record = new_json(out / cfg["receipt"], report, out)
    emit("EXPORT", {"schema": cfg["schema"], "receipt": cfg["receipt"],
                    "record": record, "report": report})
    return report


def collect(spec):
    """Retain the complete six companion, every selected original, exact compact320 and current A0 trees."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp / spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(), "Redirected output root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    binding_path = out / spec["paths"]["binding"]
    require(not binding_path.exists() and not binding_path.is_symlink(), "Collection is single-use")
    files, unverified, errors, counts = {}, {}, [], None
    relocation = {"input": False, "child": False}
    fallback = []
    def remaining():
        require(time.monotonic() - started < spec["limits"]["collection_wall_seconds"],
                "Finite collection deadline exhausted")
    # Observe the small original counter before any large file hash.
    try:
        events = sorted((out / "receipts").glob("request-event-*.json"))
        require(len(events) <= 64, "Unbounded current request events")
        if events:
            observed, _, _ = read_json(events[-1], 128 * 1024)
            names = ("current_job_metadata_requests", "parent_archive_endpoint_requests", "parent_storage_transfers")
            require(observed["schema"] == "p196-a0-core14-retry-future-six-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0, 1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured single-request counter")
            counts = {k: observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase": "small-request-counter", **failure_record(error)})
    # These two originals are outside native31; absence on failure is not synthesized.
    try:
        exported = export_original_component_bindings(spec, out)
        if exported["export_errors"]:
            errors.append({"phase": "original-component-bindings-export",
                           "errors": exported["export_errors"]})
    except BaseException as error:
        errors.append({"phase": "original-component-bindings-export", **failure_record(error)})
    # Rename each owned tree once; a failed rename leaves its original upload path intact.
    for kind, current, selected in (
            ("input", "materialized_input_directory", "materialized_input_output"),
            ("child", "child_work_directory", "child_directory")):
        path = tmp / spec["paths"][current]
        target = out / spec["paths"][selected]
        if path.exists() or path.is_symlink():
            try:
                root_directory(str(path))
                require(not target.exists() and not target.is_symlink(), "Existing selected output tree")
                require(path.stat().st_dev == out.stat().st_dev, "Cross-device custody relocation")
                os.rename(path, target)
                relocation[kind] = True
            except BaseException as error:
                fallback.append(str(path))
                errors.append({"phase": kind + "-relocation", **failure_record(error)})
    total = 0
    try:
        for directory, dirs, names in os.walk(out, followlinks=False):
            remaining()
            for name in dirs:
                path = Path(directory) / name
                require(path.is_dir() and not path.is_symlink(), "Redirected evidence directory")
            for name in sorted(names):
                remaining()
                path = Path(directory) / name
                member = path.relative_to(out).as_posix()
                safe_relative(member)
                require(member != spec["paths"]["binding"]
                        and len(files) + len(unverified) < spec["limits"]["collection_file_limit"],
                        "Wrong binding presence or collection file count")
                maximum = spec["limits"]["parent_max_archive_bytes"] if member in (
                    spec["paths"]["archive"], spec["paths"]["partial"]) else spec["limits"]["nonarchive_bytes"]
                try:
                    rec = file_record(path, maximum, tick=remaining)
                    total += rec["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"],
                            "Total current custody exceeds its explicit byte bound")
                    files[member] = rec
                except BaseException as error:
                    unverified[member] = {"classification": "UNVERIFIED_DIAGNOSTIC_BYTES",
                        "observed_bytes": path.lstat().st_size, "retained_in_output": True,
                        "error": failure_record(error)}
        remaining()
    except BaseException as error:
        errors.append({"phase": "whole-output-inventory", **failure_record(error)})
    art = spec["parent"]["artifact"]
    verified = False
    if spec["paths"]["archive"] in files:
        rec = files[spec["paths"]["archive"]]
        verified = rec["bytes"] == art["bytes"] and rec["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase": "whole-compact-identity", "message": "Wrong complete versus partial custody"})
    compact_record = files.get(spec["paths"]["compact_archive"])
    compact_verified = (compact_record is not None
                        and compact_record["bytes"] == spec["compact_parent"]["artifact"]["bytes"]
                        and compact_record["sha256"] == spec["compact_parent"]["artifact"]["sha256"])
    if compact_record is not None and not compact_verified:
        errors.append({"phase": "local-compact320-identity", "message": "Wrong carried compact320 bytes"})
    result = {
        "schema": "p196-a0-core14-retry-future-six-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts": counts, "request_counts_known": counts is not None,
        "future_six_parent_artifact": art,
        "whole_future_six_member": spec["paths"]["archive"] if verified else None,
        "whole_future_six_verified": verified,
        "retained_compact320_member": spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record": compact_record, "retained_compact320_verified": compact_verified,
        "historical_compact320_artifact": spec["compact_parent"]["artifact"],
        "observed_future_six_validation": files.get("receipts/future-six-compact-authentication.json"),
        "observed_original_component_bindings_export": files.get(spec["host_binding_export"]["receipt"]),
        "six_native_objects_installed_into_A0": 0, "historical_archive_endpoint_requests": 0,
        "recursive_history_copies": 0, "relocated_once": relocation,
        "fallback_upload_paths": fallback, "files": files, "copied_files": len(files),
        "unverified_diagnostic_files": unverified, "custody_errors": errors,
        "collector_provider_requests": 0, "collector_native_processes": 0,
        "native_acceptance_claimed_by_collector": False,
        "observed_parent_validation": files.get("child/evidence/a0-core14-parent-validation.json"),
        "observed_a0_acceptance": files.get("child/evidence/a0-core14-acceptance.json"),
        "observed_attempt": files.get("child/evidence/attempt-result.json"),
        "selected_scope": spec["component"]["unchanged_scope"],
        "expanded_runtime_upload_required": False,
        "exact_runtime_zip_retained": files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path, result, out)
    print("A0_CORE14_RETRY_SIX_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole_future_six_verified": verified, "retained_compact320_verified": compact_verified,
        "request_counts": counts,
        "fallback_upload_paths": fallback, "native_acceptance": False},
        sort_keys=True, separators=(",", ":")), flush=True)
    require(not errors and not unverified, "Partial current custody; all available files remain uploaded")


def main():
    spec, raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"], ["run"], ["collect"]), "Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace, tmp, source, component, scope, scope_raw = source_preflight(spec, raw)
    if args == ["preflight"]:
        print("A0_CORE14_RETRY_SIX_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "new_modules": 1, "full_endpoints": 2, "explicit_arguments": 14}, sort_keys=True), flush=True)
        return 0
    host = AZeroHost(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("A0_CORE14_RETRY_SIX_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current A0 host failed; current compact and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
