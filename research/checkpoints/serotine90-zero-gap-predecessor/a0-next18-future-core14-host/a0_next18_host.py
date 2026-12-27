#!/usr/bin/env python3
"""One genuine accepted-A0 companion; restore parent26 and run only unchanged next18."""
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
SPEC_GIT = "02712be0f24a493253c6605ab5b5647cd872a760"
FUTURE_A0_ADAPTER_IMPLEMENTED = True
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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "next18_core14_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-a0-next18-future-core14-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact next18 specification")
    require(spec["component"]["controller"]["computed_git_blob"] == "a3ba3cf4d2eafa5aa870d8321d2ff0defe0a9ab2"
            and spec["component"]["spec"]["computed_git_blob"] == "ad7c740fdeed7a4835616306a3be6a20eca265f7"
            and spec["component"]["binding_template"]["computed_git_blob"] == "e45c3f208c8a54de5915d9ec0ebfa1a2faa69133",
            "Frozen next18 component changed")
    require(spec["counts"] == {"base_parent_objects":25,"base_parent_context_files":60,"accepted_A0_objects":1,"parent_objects":26,"parent_context_files":63,"new_source_compiles":1,"new_object_replays":1,"new_full_audits":1,"new_full_endpoints":2,"explicit_arguments":18,"native_stages":3,"initial_context_files":65,"final_objects":27,"final_context_files":66,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"current_job_metadata_requests":1,"compact_archive_endpoint_requests":1,"compact_storage_transfers":1,"historical_archive_requests":0}
            and len(spec["source_files"]) == 12 and len(spec["parent_review_files"]) == 2
            and spec["native_component_unchanged"] is True and spec["recursive_history_copies"] == 0,
            "Wrong exact next18 scope or complete source closure")
    require(spec["component"]["prior_native_attempts"] == 0
            and spec["component"]["prior_debits"]["wall_seconds"] == 0
            and spec["component"]["prior_debits"]["cpu_seconds"] == 0
            and spec["component"]["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800,
            "New next18 group or finite original ceilings changed")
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
    """No provider request or native preparation before complete genuine A0 authority."""
    require(FUTURE_A0_ADAPTER_IMPLEMENTED is True, "Incomplete future A0 adapter")
    p, ref, a = spec["parent"], spec["producer_reference"], spec["accepted_a0"]
    for key in ("source_commit", "base_commit", "root_custody_review"):
        require(type(p[key]) is str and re.fullmatch("[0-9a-f]{40}", p[key]), "Unbound A0 parent " + key)
    for key in ("run_id", "job_id", "selected_existing_files", "regular_files",
                "total_uncompressed_bytes", "primary_payload_files"):
        require(type(p[key]) is int and p[key] > 0, "Unbound parent count or execution " + key)
    require(type(p["attempt"]) is int and p["attempt"] == 1
            and p["regular_files"] == p["selected_existing_files"] + 1
            and p["regular_files"] <= 1024 and p["primary_payload_files"] <= 4096
            and p["total_uncompressed_bytes"] <= 1610612736, "Wrong bounded parent inventory")
    for key in ("artifact", "primary_artifact"):
        art = p[key]
        require(type(art) is dict and set(art) == {"id", "bytes", "sha256"}
                and type(art["id"]) is int and art["id"] > 0
                and art["id"] not in spec["forbidden_artifact_ids"]
                and type(art["bytes"]) is int and art["bytes"] > 0
                and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", art["sha256"]),
                "Unbound actual parent artifact " + key)
    require(p["artifact"]["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and p["artifact"]["id"] != p["primary_artifact"]["id"], "Wrong companion/primary boundary")
    for key in ("manifest_record", "primary_binding_record", "actual_selector_record",
                "actual_producer_controller_record", "actual_producer_spec_record",
                "actual_producer_workflow_record", "observed_native_attempt_record", "observed_acceptance_record"):
        complete_record(p[key], key)
        require(0 < p[key]["bytes"] <= spec["limits"]["small_json_bytes"], "Oversized parent record")
    for actual, frozen in (("actual_selector_record", "selector"), ("actual_producer_controller_record", "host"),
                           ("actual_producer_spec_record", "spec"), ("actual_producer_workflow_record", "inactive_workflow")):
        expected_record(p[actual], ref[frozen], "exact original A0 producer")
    require(p["observed_host_status"] == spec["parent_native_contract"]["success_status"]
            == "A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"
            and a["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14",
            "Failed or unreviewed A0 cannot supply the next18 accepted object")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(a["execution"][key] == p[key] and a["carrier"][key] == p[key],
                "Accepted A0 physical execution differs: " + key)
    require(a["execution"]["workflow_name"] == ref["workflow"]["name"]
            and a["execution"]["job_name"] == ref["workflow"]["job_key"]
            and type(a["execution"]["runner_temp"]) is str
            and Path(a["execution"]["runner_temp"]).is_absolute()
            and a["execution"]["os_defpath"] == os.defpath,
            "Missing actual original A0 path/environment binding")
    require(a["carrier"]["artifact_id"] == p["artifact"]["id"]
            and a["carrier"]["archive_record"] == {k: p["artifact"][k] for k in ("bytes", "sha256")}
            and a["carrier_payload_files"] == p["primary_payload_files"]
            and a["carrier_binding_schema"] == p["expected_primary_schema"], "Accepted A0 carrier binding differs")
    for key in ("object_record", "root_admission_record", "independent_review_record",
                "carrier_binding_record", "controller_record", "scope_record"):
        complete_record(projected(a[key]), "accepted A0 " + key)
        require(not (a[key].get("git_blob") and a[key].get("computed_git_blob"))
                or a[key]["git_blob"] == a[key]["computed_git_blob"], "Conflicting accepted A0 Git aliases")
        require(a[key]["bytes"] > 0, "Empty accepted A0 evidence")
    expected_record(projected(a["carrier_binding_record"]), p["primary_binding_record"], "complete original A0 binding")
    expected_record(projected(a["controller_record"]), projected(ref["component_controller"]), "original A0 component")
    expected_record(projected(a["scope_record"]), projected(ref["component_scope"]), "original A0 component scope")
    require(type(a["root_input_review"]) is str and re.fullmatch("[0-9a-f]{40}", a["root_input_review"]),
            "Missing reviewed accepted-parent input")
    require(type(a["evidence_members"]) is dict and len(a["evidence_members"]) == 34,
            "Complete original31, two bindings and object required")
    for relative, item in a["evidence_members"].items():
        safe_relative(relative)
        safe_relative(item["primary_member"])
        complete_record(projected(item["record"]), "genuine A0 original " + relative)
    require(len({v["primary_member"] for v in a["evidence_members"].values()}) == 34,
            "Repeated original A0 member")
    require({r["role"] for r in spec["parent_review_files"]} == {"root", "peer"}, "Wrong actual review roles")
    for row in spec["parent_review_files"]:
        safe_relative(row["path"])
        complete_record(row["record"], row["role"] + " original admission")
        expected_record(row["record"], projected(a[row["accepted_a0_record_field"]]), "separate Root/peer original")
    require(a["native_source_compiles"] == a["native_same_object_replays"] == a["native_full_audit_files"] == 1
            and a["full_endpoints"] == 2 and a["explicit_arguments"] == 14
            and a["canonical_replay_key"] is None and a["ledger_written"] is False,
            "Wrong genuine parent native scope")


def validate_a0_input_contract(spec, scope):
    selected = spec["strict_input_selection"]
    modules = sorted(name[:-6].replace("/", ".") for name in scope["parent_context"] if name.endswith(".olean"))
    require(modules == selected["base_modules"] and len(modules) == 25
            and sorted(scope["parent_context"]) == selected["base_context_paths"]
            and len(scope["parent_context"]) == 60
            and selected["base_objects"] == 25 and selected["base_files"] == 60,
            "The original25/60 base slice changed")
    r = scope["accepted_a0_requirement"]
    require(selected["accepted_A0_module"] == r["core"]["module"]
            and selected["accepted_A0_source"] == r["core"]["source"]
            and selected["accepted_A0_audit"] == r["core"]["audit"]
            and selected["accepted_A0_object"] is None
            and selected["accepted_A0_objects"] == 1
            and selected["retained_objects"] == 26 and selected["retained_files"] == 63
            and selected["six_objects_installed"] == selected["unrelated_supplier_objects_installed"]
                == selected["failed_A0_objects_installed"] == 0,
            "Only one genuinely accepted A0 core object may extend the base25 context")
    require(scope["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}
            and scope["native_prior_debits"] == spec["component"]["prior_debits"]
            and scope["native_prior_debits"]["wall_seconds"] == scope["native_prior_debits"]["cpu_seconds"] == 0,
            "New next18 native group changed")
    a = spec["accepted_a0"]
    expected = {r["raw_prefix"] + "/" + name: "child/evidence/" + name for name in r["raw_members"]}
    expected.update({r["root_binding_file"]: "receipts/current-component-binding.json",
                     r["effective_binding_file"]: "receipts/materialized-component-binding.json",
                     r["object_file"]: "child/context/" + r["core"]["context_object"]})
    require(set(a["evidence_members"]) == set(expected)
            and all(a["evidence_members"][name]["primary_member"] == member for name, member in expected.items()),
            "Exact fixed native31/original-binding/object member map differs")
    for relative, item in a["evidence_members"].items():
        maximum = r["object_cap_bytes"] if relative == r["object_file"] else r["metadata_file_cap_bytes"]
        require(item["record"]["bytes"] <= maximum, "Genuine parent original exceeds component bound")
    require(sum(x["record"]["bytes"] for x in a["evidence_members"].values()) <= 1024 * 1024 * 1024,
            "Genuine parent evidence exceeds aggregate cap")
    expected_record(projected(a["evidence_members"][r["object_file"]]["record"]), projected(a["object_record"]), "same accepted A0 object")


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
            and activation["schema"] == "p196-a0-next18-future-core14-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_ACCEPTED_A0_COMPANION_FOR_NEXT18",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "a0_next18_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="a0_next18_host.py")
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
    source_rows = spec["source_files"] + [{"path": row["path"], **projected(row["record"])}
        for row in spec["parent_review_files"]]
    for row in source_rows:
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
    component = verified_module(directory / "a0_next18.py", spec["component"]["controller"],
                                "a0_next18_component")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["limits"] == spec["native_limits"]
            and component_spec["preparation_limits"] == spec["preparation_limits"]
            and component_spec["counts"]["native_stages"] == 3
            and component_spec["counts"]["explicit_arguments"] == 18,
            "Frozen next18 scope or finite limits changed")
    validate_a0_input_contract(spec, component_spec)
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-a0-next18-future-core14-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class Next18Host(h.RemainingFourHost):
    """Five reviewed request methods and three bounded local ZIP methods are inherited."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.parent_validated, self.component_started = False, False
        self.future_a0_authenticated = False
        self.compact_record = self.parent_manifest_record = self.parent_binding_record = None
        self.parent_member_records = {}
        self.status, self.native_failure = "STARTED_NO_NATIVE_ACCEPTANCE", None
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "retained", "metadata", "receipts", "source"):
            (self.out / name).mkdir(mode=0o700)
        for relative in ("materialized_input_directory", "runtime_directory", "child_work_directory", "accepted_a0_input_directory"):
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
            **self.source, "schema": "p196-a0-next18-future-core14-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_future_a0(self, path):
        """Authenticate the whole successful A0 companion and retain every selected original."""
        require_future_parent_ready(self.spec)
        p, ref, lim = self.spec["parent"], self.spec["producer_reference"], self.spec["limits"]
        a, r = self.spec["accepted_a0"], self.scope["accepted_a0_requirement"]
        expected_counts = {"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,
                           "parent_storage_transfers": 1}
        require(self.counts == expected_counts and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"], "Wrong sole current companion")
        prefix = p["output_prefix"]
        snapshot = self.out / self.spec["paths"]["parent_snapshot"]
        require(not snapshot.exists() and not snapshot.is_symlink(), "Existing original A0 snapshot")
        snapshot.mkdir(mode=0o700)
        with zipfile.ZipFile(path, "r") as archive:
            members = self.zip_members(archive, 2048, p["total_uncompressed_bytes"])
            require(len(members) == p["regular_files"]
                    and sum(info.file_size for info in members.values()) == p["total_uncompressed_bytes"]
                    and p["manifest_member"] in members, "Wrong full original A0 companion inventory")
            manifest, manifest_raw = self.read_member(archive, members[p["manifest_member"]], p["manifest_record"])
            require(manifest["schema"] == p["expected_manifest_schema"]
                    and manifest["status"] == "COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION"
                    and all(manifest[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and manifest["source_output_prefix"] == prefix and manifest["manifest_member"] == p["manifest_member"]
                    and manifest["selected_existing_files"] == p["selected_existing_files"]
                    and manifest["complete_artifact_regular_files"] == p["regular_files"]
                    and manifest["selected_existing_bytes"] + len(manifest_raw) == p["total_uncompressed_bytes"]
                    and manifest["no_truncation"] is True and manifest["native_acceptance_claimed_by_selector"] is False,
                    "Wrong exact A0 manifest or physical execution")
            require(all(type(manifest[k]) is int and manifest[k] == 0
                        for k in ("copies", "hardlinks", "provider_requests", "native_processes", "new_ledger_entries"))
                    and manifest["whole_primary_artifact_retained"] is True
                    and manifest["complete_primary_member_table_is_included"] is True
                    and manifest["recursive_history_copies"] == 0
                    and manifest["parentSix_recursive_history_in_companion"] is False
                    and manifest["six_objects_installed_into_A0"] == manifest["extra_supplier_objects_installed_into_A0"] == 0
                    and manifest["native_scope"] == p["producer_scope"]
                    and manifest["prior_A0_retry_budget"] == ref["original_component_prior_budget"],
                    "Original selector scope/history was relabelled")
            require(manifest["selection_rule"] == {
                        "single_member": p["compact_member"], "whole_prefixes": p["selection_prefixes"],
                        "extra_exact_parent_provenance": p["extra_exact_parent_provenance"],
                        "whole_direct_parent_current_prefixes": p["parent_current_prefixes"],
                        "plus_original_primary_binding": p["primary_binding_member"],
                        "exclude_all_other_primary_members": True}
                    and manifest["parent_current_evidence_prefixes"] == p["parent_current_prefixes"]
                    and manifest["upload_root_contract"] == "RUNNER_TEMP; exact paths, no suffix matching"
                    and manifest["caps"] == {"selected_files_including_manifest": 1024,
                        "selected_bytes_including_manifest": 1610612736, "selection_wall_seconds": 240},
                    "Frozen complete selection rule differs")
            require(manifest["workflow_name"] == ref["workflow"]["name"]
                    and manifest["job_name"] == ref["workflow"]["job_name"]
                    and manifest["selector"]["repository_path"] == ref["workflow"]["companion_path"],
                    "Wrong producer workflow/path")
            expected_record(complete_record(manifest["selector"]["record"], "original selector"),
                            p["actual_selector_record"], "exact selector")
            expected_record(complete_record(manifest["selector"]["frozen_host_record"], "original host"),
                            p["actual_producer_controller_record"], "exact host")
            upload = manifest["primary_upload"]
            require(upload["outcome"] == "success" and upload["artifact_id"] == p["primary_artifact"]["id"]
                    and upload["archive_sha256"] == p["primary_artifact"]["sha256"]
                    and upload["archive_bytes"] is None
                    and upload["authority"] == "Original successful upload-artifact action outputs",
                    "Original primary upload fields changed")
            rows = manifest["files"]
            require(type(rows) is dict and len(rows) == p["selected_existing_files"]
                    and set(members) == set(rows) | {p["manifest_member"]},
                    "Missing, extra or unlisted companion member")
            for name, record in rows.items():
                safe_relative(name)
                complete_record(record, name)
                require(name.startswith(prefix) and members[name].file_size == record["bytes"],
                        "Wrong literal root or member size")
            require(sum(v["bytes"] for v in rows.values()) == manifest["selected_existing_bytes"],
                    "Wrong selected expansion total")
            binding_name = prefix + p["primary_binding_member"]
            require(manifest["primary_binding_member"] == binding_name and binding_name in rows,
                    "Wrong original primary binding member")
            expected_record(manifest["primary_binding_record"], p["primary_binding_record"], "Root-bound primary binding")
            expected_record(rows[binding_name], p["primary_binding_record"], "manifest/binding join")
            binding, binding_raw = self.read_member(archive, members[binding_name], p["primary_binding_record"])
            require(binding["schema"] == p["expected_primary_schema"] and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["future_six_parent_artifact"] == ref["expected_original_parent"]["artifact"]
                    and binding["whole_future_six_member"] == "original/current-six-compact.zip"
                    and binding["whole_future_six_verified"] is True
                    and binding["retained_compact320_member"] == p["compact_member"]
                    and binding["retained_compact320_verified"] is True
                    and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                    and binding["six_native_objects_installed_into_A0"] == 0
                    and binding["historical_archive_endpoint_requests"] == binding["recursive_history_copies"] == 0
                    and binding["selected_scope"] == p["producer_scope"]
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0,
                    "Wrong original full primary custody")
            original_files = binding["files"]
            require(type(original_files) is dict and len(original_files) == binding["copied_files"]
                    == manifest["primary_payload_files"] == p["primary_payload_files"],
                    "Wrong complete original primary inventory")
            for name, record in original_files.items():
                safe_relative(name)
                complete_record(record, name)
            extras, inherited_prefixes = p["extra_exact_parent_provenance"], p["parent_current_prefixes"]
            require(len(extras) == len(set(extras)) == 2 and len(inherited_prefixes) == 5
                    and all(name in original_files for name in extras)
                    and manifest["preserved_parent_manifest_and_binding"] == {name: original_files[name] for name in extras},
                    "Original direct-parent metadata must remain complete")
            selected = sorted(name for name in original_files if name == p["compact_member"]
                or name.startswith(tuple(p["selection_prefixes"])) or name in extras
                or name.startswith(tuple(inherited_prefixes)))
            require(set(rows) == {prefix + name for name in selected} | {binding_name}
                    and manifest["parent_current_evidence_records"] ==
                        {name: original_files[name] for name in selected if name.startswith(tuple(inherited_prefixes))},
                    "Complete original selected-member bijection differs")
            require("original/current-six-compact.zip" in original_files
                    and prefix + "original/current-six-compact.zip" not in rows
                    and not any(name.startswith(prefix + "input/") for name in rows),
                    "Recursive archive or expanded input included in companion")
            expected_record(manifest["excluded_whole_future_six_record"],
                            original_files["original/current-six-compact.zip"], "unchanged prior carrier identity")
            require(manifest["original_parent_six"] == ref["expected_original_parent"]["artifact"],
                    "Original340 identity was replaced")
            for name in selected:
                expected_record(rows[prefix + name], original_files[name], "original selected member " + name)
            compact_name = prefix + p["compact_member"]
            compact_record = rows[compact_name]
            cp = self.spec["compact_parent"]["artifact"]
            require(compact_record["bytes"] == cp["bytes"] and compact_record["sha256"] == cp["sha256"]
                    and manifest["compact320_artifact"] == cp, "Wrong carried compact320")
            expected_record(manifest["compact320_record"], compact_record, "compact manifest")
            expected_record(projected(binding["retained_compact320_record"]), compact_record, "compact primary")
            new_bytes(snapshot / safe_relative(p["manifest_member"]), manifest_raw, snapshot, readonly=True)
            for name in sorted(rows):
                destination = self.out / self.spec["paths"]["compact_archive"] if name == compact_name else snapshot / safe_relative(name)
                self.stream_member(archive, members[name], rows[name], destination)
            self.compact_record, self.parent_manifest_record = compact_record, identity(manifest_raw)
            self.parent_binding_record, self.parent_member_records = identity(binding_raw), rows

            def original_json(relative):
                name = prefix + relative
                require(name in rows and name != compact_name, "Required original JSON absent: " + relative)
                value, _, record = read_json(snapshot / safe_relative(name), lim["small_json_bytes"])
                expected_record(record, rows[name], "original A0 JSON " + relative)
                return value

            producer = original_json("source/" + ref["workflow"]["spec_path"])
            require(producer["schema"] == "p196-a0-core14-retry-future-six-host-spec-v1"
                    and producer["workflow"] == ref["workflow"]
                    and producer["repository"] == self.spec["repository"] and producer["branch"] == self.spec["branch"]
                    and producer["parent"] == ref["expected_original_parent"]
                    and producer["source_files"] == ref["source_input_files"],
                    "Wrong frozen original A0 producer specification")
            producer_rows = {row["path"]: projected(row) for row in producer["source_files"]}
            producer_rows.update({
                ref["workflow"]["controller_path"]: p["actual_producer_controller_record"],
                ref["workflow"]["spec_path"]: p["actual_producer_spec_record"],
                ref["workflow"]["inactive_path"]: p["actual_producer_workflow_record"],
                ref["workflow"]["companion_path"]: p["actual_selector_record"]})
            source, result = original_json("receipts/source-preflight.json"), original_json("receipts/host-result.json")
            job, jobs = original_json("receipts/current-job-binding.json"), original_json("metadata/current-jobs.original.json")
            require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
                    and source["repository"] == self.spec["repository"] and source["branch"] == self.spec["branch"]
                    and source["workflow_name"] == ref["workflow"]["name"]
                    and source["job_key"] == ref["workflow"]["job_key"] and source["job_name"] == ref["workflow"]["job_name"]
                    and source["workflow_path"] == ref["workflow"]["active_path"]
                    and source["changed_paths"] == {ref["workflow"]["active_path"]: "A", ref["workflow"]["activation_path"]: "M"}
                    and source["provider_requests_before_source_gate"] == 0
                    and source["source_records"] == producer_rows and len(producer_rows) == ref["source_record_count"],
                    "Complete original A0 source/workflow binding differs")
            for relative, record in producer_rows.items():
                name = prefix + "source/" + relative
                require(name in rows, "Missing original A0 source body")
                expected_record(rows[name], record, "exact original A0 source " + relative)
            require({name for name in rows if name.startswith(prefix + "source/")}
                    == {prefix + "source/" + name for name in producer_rows}, "Unexpected original source snapshot")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and job["source_records"] == producer_rows, "Wrong original current-job binding")
            expected_record(job["raw_metadata_record"], rows[prefix + "metadata/current-jobs.original.json"], "original job pointer")
            require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong original job count")
            meta = jobs["jobs"][0]
            require(meta["id"] == p["job_id"] and meta["run_id"] == p["run_id"]
                    and meta["head_sha"] == p["source_commit"] and meta["status"] == "in_progress"
                    and meta["name"] == ref["workflow"]["job_name"] and meta["workflow_name"] == ref["workflow"]["name"]
                    and meta["head_branch"] == self.spec["branch"]
                    and meta["url"] == "https://api.github.com/repos/" + self.spec["repository"] + "/actions/jobs/" + str(p["job_id"]),
                    "Original pre-intake current job differs")
            require(result["schema"] == p["expected_result_schema"]
                    and all(result[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and result["status"] == p["observed_host_status"]
                    and result["status"] == "A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"
                    and result["failure"] is None and result["native_failure"] is None and result["component_started"] is True
                    and result["request_counts"] == expected_counts
                    and result["future_six_complete_byte_authority_validated"] is True
                    and result["compact_input_byte_authority_validated"] is True
                    and result["six_new_objects_installed_into_A0"] == 0
                    and result["native_scope"] == p["producer_scope"] and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                    and result["accepted_prefix_recompilations"] == result["accepted_prefix_replays"] == 0,
                    "Parent host did not genuinely complete A0 core14")
            expected_record(projected(result["retained_compact320_record"]), compact_record, "original compact result")
            expected_record(projected(result["whole_future_six_record"]),
                            original_files["original/current-six-compact.zip"], "original340 retained carrier")
            attempt = original_json("child/evidence/attempt-result.json")
            acceptance = original_json("child/evidence/a0-core14-acceptance.json")
            expected_record(binding["observed_attempt"], p["observed_native_attempt_record"], "observed A0 attempt")
            expected_record(original_files["child/evidence/attempt-result.json"], p["observed_native_attempt_record"], "actual A0 attempt")
            expected_record(binding["observed_a0_acceptance"], p["observed_acceptance_record"], "observed A0 acceptance")
            expected_record(original_files["child/evidence/a0-core14-acceptance.json"], p["observed_acceptance_record"], "actual A0 acceptance")
            require(attempt["schema"] == self.spec["parent_native_contract"]["attempt_schema"]
                    and acceptance["schema"] == self.spec["parent_native_contract"]["acceptance_schema"]
                    and attempt["status"] == acceptance["status"] == result["status"]
                    and attempt["failure"] is None
                    and all(attempt[k] == acceptance[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and attempt["canonical_ledger_written"] is False
                    and attempt["provider_requests_by_component"] == 0,
                    "Original A0 attempt/acceptance incomplete")
            require(manifest["observed_original_outcome"] == {
                "host_status": result["status"], "failure": None, "native_failure": None,
                "component_started": True, "attempt_status": attempt["status"],
                "scoped_acceptance_status": acceptance["status"],
                "qualification": "HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW"},
                "Original manifest outcome qualification changed")
            validation = original_json("receipts/future-six-compact-authentication.json")
            require(validation["schema"] == "p196-a0-retry-future-six-compact-authentication-v1"
                    and validation["status"] == "WHOLE_SIX_COMPANION_ALL_SELECTED_MEMBERS_AND_CARRIED320_AUTHENTICATED"
                    and all(validation[k] == ref["expected_original_parent"][k]
                            for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and validation["current_compact_artifact"] == ref["expected_original_parent"]["artifact"]
                    and validation["six_objects_installed_into_A0"] == validation["six_endpoint_credit"]
                        == validation["extra_supplier_objects_installed_into_A0"]
                        == validation["failed336_objects_installed_into_A0"] == 0
                    and validation["accepted_base_objects_to_restore"] == 25
                    and validation["accepted_base_context_files_to_restore"] == 60
                    and validation["native_acceptance_claimed"] is False
                    and validation["historical_archive_endpoint_requests"] == 0
                    and manifest["original_parent_observed_outcome"] == validation["original_observed_outcome"],
                    "Original340 history or strict A0 base boundary changed")
            expected_record(binding["observed_future_six_validation"],
                            original_files["receipts/future-six-compact-authentication.json"], "original parent validation")
            expected_record(projected(validation["retained_compact_record"]), compact_record, "validation compact320")
            bindings_export = original_json("receipts/component-bindings-export.json")
            require(bindings_export["schema"] == "p196-a0-host-original-component-bindings-export-v1"
                    and bindings_export["status"] == "ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"
                    and bindings_export["missing_originals"] == [] and bindings_export["export_errors"] == []
                    and bindings_export["native31_members_added"] == bindings_export["original_bytes_rewritten"]
                        == bindings_export["missing_originals_synthesized"] == 0
                    and bindings_export["native_acceptance_claimed"] is False,
                    "Both actual original A0 component bindings are required")
            expected_record(binding["observed_original_component_bindings_export"],
                            original_files["receipts/component-bindings-export.json"], "original binding export receipt")
            for relative in self.spec["parent_native_contract"]["original_bindings"]:
                require(relative in bindings_export["files"], "Original binding export omitted a required original")
                expected_record(bindings_export["files"][relative], original_files[relative], "original binding byte record")

            # The original full31 data, exact source/audit/object and both binding bodies are
            # checked again by the unchanged accepted_a0_parent helper during preparation.
            evidence_root = self.tmp / self.spec["paths"]["accepted_a0_input_directory"]
            require(not evidence_root.exists() and not evidence_root.is_symlink(), "Existing accepted-A0 input root")
            evidence_root.mkdir(mode=0o700)
            preserved = {}
            for relative, item in a["evidence_members"].items():
                self.remaining()
                member = prefix + item["primary_member"]
                require(member in rows and member != compact_name, "Required actual A0 original is outside selection")
                expected_record(rows[member], projected(item["record"]), "future Root-bound original " + relative)
                source_path = snapshot / safe_relative(member)
                actual, raw = file_record(source_path, item["record"]["bytes"], keep=True, tick=self.remaining)
                expected_record(actual, projected(item["record"]), "materialized exact A0 original")
                installed = new_bytes(evidence_root / safe_relative(relative), raw, evidence_root, readonly=True)
                expected_record(installed, actual, "unchanged local original copy")
                preserved[relative] = installed
            expected_record(identity(binding_raw), projected(a["carrier_binding_record"]), "genuine complete A0 carrier binding")
            preserved[r["carrier_binding_file"]] = new_bytes(
                evidence_root / safe_relative(r["carrier_binding_file"]), binding_raw, evidence_root, readonly=True)
            for row in self.spec["parent_review_files"]:
                self.remaining()
                source_path = self.workspace / safe_relative(row["path"])
                actual, raw = file_record(source_path, row["record"]["bytes"], keep=True, tick=self.remaining)
                expected_record(actual, row["record"], "exact separate A0 " + row["role"] + " review")
                relative = r["review_files"][row["role"]]
                preserved[relative] = new_bytes(evidence_root / safe_relative(relative), raw, evidence_root, readonly=True)
            require(len(preserved) == 37, "Incomplete accepted-A0 original input map")
            self.future_a0_authenticated = True
            new_json(self.out / "receipts/accepted-a0-parent-authentication.json", {
                "schema": "p196-next18-accepted-a0-companion-authentication-v1",
                "status": "WHOLE_ACCEPTED_A0_COMPANION_AND_ALL_SELECTED_ORIGINALS_AUTHENTICATED",
                **{k: p[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt")},
                "current_compact_artifact": p["artifact"], "primary_artifact": p["primary_artifact"],
                "manifest_record": self.parent_manifest_record, "primary_binding_record": self.parent_binding_record,
                "whole_current_compact_record": self.archive_record, "retained_compact_record": compact_record,
                "authenticated_regular_files": len(members),
                "authenticated_uncompressed_bytes": p["total_uncompressed_bytes"],
                "original_host_status": result["status"], "original_native_scope": p["producer_scope"],
                "root_admission_record": a["root_admission_record"],
                "independent_review_record": a["independent_review_record"],
                "accepted_A0_object_record": a["object_record"], "original_input_records": preserved,
                "original_A0_prior_history": self.scope["accepted_a0_requirement"]["prior_native_history"],
                "original_A0_prior_budget": self.scope["accepted_a0_requirement"]["prior_native_budget_debits"],
                "base_objects_to_restore": 25, "base_files_to_restore": 60,
                "accepted_A0_objects_to_restore": 1, "parent_objects": 26, "parent_context_files": 63,
                "accepted_A0_compiles": 0, "accepted_A0_replays": 0, "accepted_A0_full_audits": 0,
                "six_objects_installed_into_next18": 0,
                "complete_parent_snapshot_retained": True,
                "historical_archive_endpoint_requests": 0, "native_acceptance_claimed": False,
                "new_mathematical_credit": 0,
                "qualification": "Original A0 admission is separately Root/peer-bound. The immutable component independently validates its full31 and same object before use. Original340 completed-prefix and failed-batch evidence remains carried unchanged outside native context."}, self.out)


    def actual_component_binding(self):
        directory = self.workspace / safe_relative(self.spec["component"]["directory"])
        rec, body = file_record(directory / "run-binding.inactive.json",
                                self.spec["component"]["binding_template"]["bytes"], True)
        expected_record(rec, projected(self.spec["component"]["binding_template"]), "frozen component template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_NO_GENUINE_A0_PARENT26_OR_CURRENT_EXECUTION"
                and binding["parent"] == self.scope["admitted_parent"],
                "Wrong exact inactive component")
        for name in ("source_commit", "base_commit", "run_id", "job_id", "attempt", "workflow_name",
                     "job_name", "root_input_review", "input_root", "runtime_root",
                     "whole_current_carrier_custody", "whole_compact_carrier_custody",
                     "accepted_a0_root", "whole_a0_carrier_custody"):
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
            state="ROOT_BOUND_ACCEPTED_A0_PARENT26_FOR_NEXT18",
            source_commit=self.source["source_commit"], base_commit=self.source["base_commit"],
            run_id=self.source["run_id"], job_id=self.job_id, attempt=1,
            workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"], compact_parent=compact,
            whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"]),
            accepted_a0=json.loads(json.dumps(self.spec["accepted_a0"])),
            accepted_a0_root=str(self.tmp / self.spec["paths"]["accepted_a0_input_directory"]),
            whole_a0_carrier_custody=str(self.out / self.spec["paths"]["archive"]))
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
            gate = self.component.AZeroNextCore(self.scope, self.scope_raw, binding, bound_raw, prepared)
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
            self.status = "RUNNING_ONLY_NEXT18_COMPILE_REPLAY_AND_TWO_FULL9_AUDITS"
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
                    "Next18 gate failed; exact original stage streams remain retained")
            self.status = gate.status
        except BaseException as error:
            if self.gate is None and self.prepared is not None:
                new_json(self.out / "receipts/component-preparation-failure.json", {
                    "schema": "p196-a0-next18-future-core14-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        require_future_parent_ready(self.spec)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Current metadata and the one bound accepted-A0 companion need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_future_a0(path)
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-a0-next18-future-core14-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_NEXT18_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "component_started": self.component_started, "request_counts": self.counts,
            "whole_accepted_a0_record": self.archive_record,
            "retained_compact320_record": self.compact_record,
            "accepted_a0_complete_byte_authority_validated": self.future_a0_authenticated,
            "six_objects_installed_into_next18": 0, "accepted_A0_native_reruns": 0,
            "compact_input_byte_authority_validated": self.parent_validated,
            "native_scope": self.spec["component"]["unchanged_scope"],
            "accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "historical_archive_endpoint_requests": 0,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from native31."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-next18-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "NEXT18_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8300000000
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
    """Retain the complete accepted-A0 companion, exact selected originals and current next18 trees."""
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
    relocation = {"input": False, "child": False, "accepted_a0_input": False}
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
            require(observed["schema"] == "p196-a0-next18-future-core14-request-event-v1"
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
            ("child", "child_work_directory", "child_directory"),
            ("accepted_a0_input", "accepted_a0_input_directory", "accepted_a0_input_output")):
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
        "schema": "p196-a0-next18-future-core14-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts": counts, "request_counts_known": counts is not None,
        "accepted_a0_parent_artifact": art,
        "whole_accepted_a0_member": spec["paths"]["archive"] if verified else None,
        "whole_accepted_a0_verified": verified,
        "retained_compact320_member": spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record": compact_record, "retained_compact320_verified": compact_verified,
        "historical_compact320_artifact": spec["compact_parent"]["artifact"],
        "observed_accepted_a0_validation": files.get("receipts/accepted-a0-parent-authentication.json"),
        "observed_original_component_bindings_export": files.get(spec["host_binding_export"]["receipt"]),
        "six_objects_installed_into_next18": 0, "accepted_A0_native_reruns": 0,
        "historical_archive_endpoint_requests": 0,
        "recursive_history_copies": 0, "relocated_once": relocation,
        "fallback_upload_paths": fallback, "files": files, "copied_files": len(files),
        "unverified_diagnostic_files": unverified, "custody_errors": errors,
        "collector_provider_requests": 0, "collector_native_processes": 0,
        "native_acceptance_claimed_by_collector": False,
        "observed_parent_validation": files.get("child/evidence/next18-parent26-validation.json"),
        "observed_next18_acceptance": files.get("child/evidence/next18-acceptance.json"),
        "observed_attempt": files.get("child/evidence/attempt-result.json"),
        "selected_scope": spec["component"]["unchanged_scope"],
        "expanded_runtime_upload_required": False,
        "exact_runtime_zip_retained": files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path, result, out)
    print("A0_NEXT18_CORE14_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole_accepted_a0_verified": verified, "retained_compact320_verified": compact_verified,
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
        print("A0_NEXT18_CORE14_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "new_modules": 1, "full_endpoints": 2, "explicit_arguments": 18}, sort_keys=True), flush=True)
        return 0
    host = Next18Host(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("A0_NEXT18_CORE14_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current next18 host failed; current compact and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
