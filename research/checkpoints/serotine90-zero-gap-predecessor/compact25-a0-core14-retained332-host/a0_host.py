#!/usr/bin/env python3
"""One compact332 carrier; exact retained compact25 and unchanged A0 core14 native component."""
from pathlib import Path
import ast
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
SPEC_GIT = "2180cc2a30ff72b2b15c7befb0d07aa02df4fcc2"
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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "a0_compact332_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-a0-core14-retained332-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact A0 host specification")
    p = spec["parent"]
    require(p["artifact"] == {"id": 17957133940, "bytes": 671903562,
            "sha256": "907546306508adf0c27aac7116b1c760ff07d9b28838a262d225b94fdffec08a"}
            and p["artifact"]["id"] not in spec["forbidden_artifact_ids"]
            and p["manifest_record"]["computed_git_blob"] == "17038efa1ad063d802c4cb53049cc70dd7f59719"
            and p["manifest_record"]["bytes"] == 48040
            and p["regular_files"] == 147 and p["total_uncompressed_bytes"] == 671858884,
            "Wrong sole actual332 compact carrier")
    require(spec["compact_parent"]["artifact"]["id"] == 17951617177
            and spec["compact_parent"]["selection_record"] is None
            and spec["compact_parent"]["selection_identity_mode"] == "FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"
            and spec["compact_parent"]["primary_artifact"]["id"] == 17951910982,
            "Local original320 and current332 authority must remain distinct")
    require(spec["counts"] == {"parent_objects":25,"parent_context_files":60,"new_source_compiles":1,"new_object_replays":1,"new_full_audits":1,"new_full_endpoints":2,"explicit_arguments":14,"native_stages":3,"initial_context_files":62,"final_objects":26,"final_context_files":63,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"current_job_metadata_requests":1,"compact_archive_endpoint_requests":1,"compact_storage_transfers":1,"historical_archive_requests":0},
            "Changed exact one-module A0 25/60 -> 62 -> 26/63 scope")
    require(len(spec["source_files"]) == 9 and spec["native_component_unchanged"] is True
            and spec["component"]["prior_A0_native_attempts"] == 0
            and spec["recursive_history_copies"] == 0, "Wrong source or custody scope")
    return spec, raw

def source_preflight(spec, raw):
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
            and activation["schema"] == "p196-a0-core14-retained332-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_COMPACT332_FOR_A0_CORE14",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "a0_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="a0_host.py")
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
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-a0-core14-retained332-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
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
        self.current332_authenticated = False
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
            **self.source, "schema": "p196-a0-core14-retained332-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_compact332(self, path):
        """Authenticate all 147 current files; extract only carried compact320 for native input."""
        p, lim = self.spec["parent"], self.spec["limits"]
        expected_counts = {"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,
                           "parent_storage_transfers": 1}
        prefix = p["output_prefix"]
        snapshot = self.out / self.spec["paths"]["parent_snapshot"]
        require(not snapshot.exists() and not snapshot.is_symlink(), "Existing parent snapshot")
        snapshot.mkdir(mode=0o700)
        def full_record(record, label):
            require(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
                    and type(record["bytes"]) is int and record["bytes"] >= 0
                    and re.fullmatch("[0-9a-f]{64}", record["sha256"]) is not None
                    and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]) is not None,
                    "Wrong complete current byte record: " + label)
            return record
        with zipfile.ZipFile(path, "r") as archive:
            members = self.zip_members(archive, 2048, p["total_uncompressed_bytes"])
            require(len(members) == p["regular_files"] == 147
                    and sum(info.file_size for info in members.values()) == p["total_uncompressed_bytes"]
                    and p["manifest_member"] in members, "Wrong exact current compact inventory")
            manifest, manifest_raw = self.read_member(archive, members[p["manifest_member"]], p["manifest_record"])
            require(manifest["schema"] == "p196-n4-spatial-retained329-compact-companion-v1"
                    and manifest["status"] == "COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION"
                    and all(manifest[k] == p[k] for k in ("source_commit", "run_id", "job_id", "attempt"))
                    and manifest["source_output_prefix"] == prefix
                    and manifest["manifest_member"] == p["manifest_member"]
                    and manifest["selected_existing_files"] == p["selected_existing_files"] == 146
                    and manifest["complete_artifact_regular_files"] == 147
                    and manifest["selected_existing_bytes"] + len(manifest_raw) == p["total_uncompressed_bytes"]
                    and manifest["no_truncation"] is True
                    and manifest["native_acceptance_claimed_by_selector"] is False,
                    "Wrong selected current332 manifest or original execution")
            for key in ("copies", "hardlinks", "provider_requests", "native_processes", "new_ledger_entries"):
                require(type(manifest[key]) is int and manifest[key] == 0, "Wrong selector zero count")
            require(manifest["whole_primary_artifact_retained"] is True
                    and manifest["complete_primary_member_table_is_included"] is True
                    and manifest["recursive_history_copies"] == 0
                    and manifest["selection_rule"] == {
                        "single_member": p["compact_member"], "whole_prefixes": p["selection_prefixes"],
                        "plus_original_primary_binding": p["primary_binding_member"],
                        "exclude_all_other_primary_members": True}
                    and manifest["upload_root_contract"] == "RUNNER_TEMP; exact paths, no suffix matching"
                    and manifest["native_scope"] == p["producer_scope"],
                    "Current compact selection contract differs")
            expected_record(full_record(manifest["selector"]["record"], "selector"),
                            p["selector_record"], "original exact selector")
            expected_record(full_record(manifest["selector"]["frozen_host_record"], "producer host"),
                            p["producer_controller_record"], "original exact producer")
            upload = manifest["primary_upload"]
            require(upload["outcome"] == "success" and type(upload["artifact_id"]) is int
                    and upload["artifact_id"] > 0 and upload["artifact_id"] != p["artifact"]["id"]
                    and re.fullmatch("[0-9a-f]{64}", upload["archive_sha256"]) is not None
                    and upload["archive_bytes"] is None,
                    "Primary upload observation must retain its actual known and unknown fields")
            rows = manifest["files"]
            require(type(rows) is dict and len(rows) == 146
                    and set(members) == set(rows) | {p["manifest_member"]},
                    "Missing or extra current compact member")
            for name, record in rows.items():
                safe_relative(name)
                full_record(record, name)
                require(name.startswith(prefix) and members[name].file_size == record["bytes"],
                        "Wrong exact selected upload root or byte size")
            require(sum(row["bytes"] for row in rows.values()) == manifest["selected_existing_bytes"],
                    "Selected expansion total differs")
            binding_name = prefix + p["primary_binding_member"]
            require(manifest["primary_binding_member"] == binding_name and binding_name in rows,
                    "Wrong exact original primary binding member")
            expected_record(rows[binding_name], full_record(manifest["primary_binding_record"], "binding"),
                            "binding/manifest correspondence")
            binding, binding_raw = self.read_member(archive, members[binding_name], rows[binding_name])
            require(binding["schema"] == "p196-n4-spatial-retained329-complete-custody-v1"
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["whole_current329_verified"] is True
                    and binding["whole_current329_member"] == "original/current329.zip"
                    and binding["retained_compact320_verified"] is True
                    and binding["retained_compact320_member"] == p["compact_member"]
                    and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                    and binding["selected_scope"] == p["producer_scope"]
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0,
                    "Original complete custody differs")
            original_files = binding["files"]
            require(type(original_files) is dict
                    and len(original_files) == binding["copied_files"] == manifest["primary_payload_files"]
                    and len(original_files) <= 4096, "Wrong complete primary table size")
            for name, record in original_files.items():
                safe_relative(name)
                full_record(record, name)
            selected = sorted(name for name in original_files
                              if name == p["compact_member"] or name.startswith(tuple(p["selection_prefixes"])))
            require(set(rows) == {prefix + name for name in selected} | {binding_name},
                    "Manifest is not the full exact selector subset")
            require("original/current329.zip" in original_files
                    and prefix + "original/current329.zip" not in rows,
                    "Recursive whole329 is not a compact payload")
            expected_record(manifest["excluded_whole_current329_record"],
                            original_files["original/current329.zip"], "original excluded custody")
            require(manifest["original_parent_current329"] == binding["parent_current329_artifact"],
                    "Original current329 authority differs")
            for name in selected:
                expected_record(rows[prefix + name], original_files[name], "complete primary selection " + name)
            compact_name = prefix + p["compact_member"]
            compact_record = rows[compact_name]
            compact_authority = self.spec["compact_parent"]["artifact"]
            require(compact_record["bytes"] == compact_authority["bytes"]
                    and compact_record["sha256"] == compact_authority["sha256"]
                    and manifest["compact320_artifact"] == compact_authority,
                    "Carried compact320 is not the exact retained original")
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
                require(name in rows and name != compact_name, "Required original receipt is absent")
                value, _, record = read_json(snapshot / safe_relative(name), lim["small_json_bytes"])
                expected_record(record, rows[name], "current332 original " + relative)
                return value
            source = original_json("receipts/source-preflight.json")
            result = original_json("receipts/host-result.json")
            job = original_json("receipts/current-job-binding.json")
            attempt = original_json("child/evidence/attempt-result.json")
            require(source["schema"] == "p196-n4-spatial-retained329-source-gate-v1"
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and source["source_commit"] == p["source_commit"]
                    and source["run_id"] == p["run_id"] and source["attempt"] == 1
                    and source["workflow_name"] == manifest["workflow_name"]
                    and result["schema"] == "p196-n4-spatial-retained329-host-result-v1"
                    and result["status"] == "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"
                    and result["failure"] is not None and result["native_failure"] is not None
                    and result["component_started"] is True
                    and result["current329_complete_byte_authority_validated"] is True
                    and result["request_counts"] == expected_counts
                    and result["native_scope"] == p["producer_scope"]
                    and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == 0,
                    "Original failed332 outcome or source joins differ")
            for observed in (result, job, attempt):
                require(all(observed[k] == p[k] for k in ("source_commit", "run_id", "job_id", "attempt"))
                        and observed["base_commit"] == source["base_commit"],
                        "Original physical execution identities differ")
            require(attempt["schema"] == "p196-compact25-two-fresh-attempt-v1"
                    and attempt["status"] == result["status"]
                    and attempt["failure"] == result["native_failure"]
                    and attempt["accepted_fresh_modules"] == {}
                    and attempt["last_started_stage"] == "01-compile"
                    and not any(row["status"] == "PASS" for row in attempt["completed_stage_records"])
                    and attempt["partial_object_presence_is_not_acceptance"] is True
                    and attempt["retained_prefix_native_runs"] == 0
                    and attempt["provider_requests_by_component"] == 0
                    and attempt["canonical_ledger_written"] is False
                    and binding["observed_fresh2_acceptance"] is None
                    and prefix + "child/evidence/fresh2-acceptance.json" not in rows,
                    "Failed N4 cannot supply a fresh accepted object")
            expected_record(projected(binding["observed_attempt"]), rows[prefix + "child/evidence/attempt-result.json"],
                            "original failed attempt pointer")
            observation = manifest["observed_original_outcome"]
            require(observation["host_status"] == result["status"]
                    and observation["failure"] == result["failure"]
                    and observation["native_failure"] == result["native_failure"]
                    and observation["component_started"] is True
                    and observation["attempt_status"] == attempt["status"]
                    and observation["scoped_acceptance_status"] is None,
                    "Manifest changed the original failure qualification")
            for relative, record in source["source_records"].items():
                name = prefix + "source/" + relative
                require(name in rows, "Original producer source snapshot is missing")
                expected_record(rows[name], record, "original producer source " + relative)
            original_controller = [r for r in source["source_records"].values()
                                   if r["computed_git_blob"] == p["producer_controller_record"]["computed_git_blob"]]
            original_spec = [r for r in source["source_records"].values()
                             if r["computed_git_blob"] == p["producer_spec_record"]["computed_git_blob"]]
            require(original_controller == [p["producer_controller_record"]]
                    and original_spec == [p["producer_spec_record"]], "Exact producer bodies are not retained")
            self.remaining()
        self.current332_authenticated = True
        new_json(self.out / "receipts/current332-compact-authentication.json", {
            "schema": "p196-a0-current332-compact-authentication-v1",
            "status": "WHOLE332_COMPACT_ALL147_MEMBERS_AND_CARRIED320_AUTHENTICATED",
            "source_commit": p["source_commit"], "run_id": p["run_id"], "job_id": p["job_id"], "attempt": 1,
            "current_compact_artifact": p["artifact"], "whole_current_compact_record": self.archive_record,
            "manifest_record": self.parent_manifest_record, "primary_binding_record": self.parent_binding_record,
            "authenticated_regular_files": 147, "authenticated_uncompressed_bytes": p["total_uncompressed_bytes"],
            "retained_compact_record": self.compact_record, "retained_compact_artifact": compact_authority,
            "original_status": result["status"], "original_failure": result["failure"],
            "original_native_failure": result["native_failure"], "original_attempt": attempt,
            "original_primary_upload": upload, "original_selected_member_records": rows,
            "current332_native_outputs_installed": 0, "accepted_parent_objects_to_restore": 25,
            "accepted_parent_context_files_to_restore": 60, "whole329_reconstructed": False,
            "historical_archive_endpoint_requests": 0, "native_acceptance_claimed": False}, self.out)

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
                    "schema": "p196-a0-core14-retained332-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Current metadata and the single compact332 carrier need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_compact332(path)
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-a0-core14-retained332-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_A0_CORE14_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "component_started": self.component_started, "request_counts": self.counts,
            "whole_current332_record": self.archive_record,
            "retained_compact320_record": self.compact_record,
            "current332_complete_byte_authority_validated": self.current332_authenticated,
            "original332_new_accepted_objects": 0,
            "compact_input_byte_authority_validated": self.parent_validated,
            "native_scope": self.spec["component"]["unchanged_scope"],
            "accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "historical_archive_endpoint_requests": 0,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def collect(spec):
    """Retain complete current332, all selected failure history, local compact320 and current A0 trees."""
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
            require(observed["schema"] == "p196-a0-core14-retained332-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0, 1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured single-request counter")
            counts = {k: observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase": "small-request-counter", **failure_record(error)})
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
        "schema": "p196-a0-core14-retained332-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts": counts, "request_counts_known": counts is not None,
        "parent_current332_artifact": art,
        "whole_current332_member": spec["paths"]["archive"] if verified else None,
        "whole_current332_verified": verified,
        "retained_compact320_member": spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record": compact_record, "retained_compact320_verified": compact_verified,
        "historical_compact320_artifact": spec["compact_parent"]["artifact"],
        "observed_current332_validation": files.get("receipts/current332-compact-authentication.json"),
        "original332_native_objects_installed": 0, "historical_archive_endpoint_requests": 0,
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
    print("A0_CORE14_332_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole_current332_verified": verified, "retained_compact320_verified": compact_verified,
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
        print("A0_CORE14_332_SOURCE " + json.dumps({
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
        print("A0_CORE14_332_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current A0 host failed; current compact and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
