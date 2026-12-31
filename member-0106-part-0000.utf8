#!/usr/bin/env python3
"""One exact combined-table append from genuine recovered helper DATA. No producer or native rerun."""
import argparse
import base64
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time
import unittest
import urllib.error
import urllib.request
import zipfile
import zlib

SCHEMA = "p196.ledger-append.runtime.v1"
SPEC_PIN = {"bytes":28661,"sha256":"439771a4f9d6d3491b84dc404fe294c6455fc297202f9ece9243f63a66d72443","git_blob":"35a94484deaad48e143c3094e8828d42c15fa99d"}
UTILITY_PIN = {"bytes":39997,"sha256":"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3","git_blob":"ac3fd6311a084c049cef0809f43d7c03a2eec355"}
BUNDLE = Path(__file__).resolve().parent
UTILITY = BUNDLE / "generation_runner.py"

def simple_pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

if simple_pin(UTILITY.read_bytes()) != UTILITY_PIN:
    raise SystemExit("LITERAL_GENERATION_UTILITY")
_module = importlib.util.spec_from_file_location("literal_generation_utilities", UTILITY)
G = importlib.util.module_from_spec(_module)
_module.loader.exec_module(G)
need, parsed, encoded, pin, read, write = G.need, G.parsed, G.encoded, G.pin, G.regular_read, G.write_new
SPEC_RAW = read(BUNDLE / "runtime-spec.json", 262144)
need(pin(SPEC_RAW) == SPEC_PIN, "RUNTIME_SPECIFICATION")
SPEC = parsed(SPEC_RAW)
LIMITS = SPEC["limits"]
HEAD = SPEC["target"]["commit"]
TREE = SPEC["target"]["tree"]
FINAL_HEAD = SPEC["metadata"]["source_target"]["commit"]
FINAL_TREE = SPEC["metadata"]["source_target"]["tree"]
MANIFEST = SPEC["manifest"]
PYTHON = str(Path(sys.executable).resolve(strict=True))
STATE = {"schema": SCHEMA + ".execution", "status": "NOT_STARTED", "phases": [],
         "candidate": None, "tracked_inventory": None, "canonical_gates": None,
         "publication": None, "native_commands": 0, "original_artifact_requests": 0,
         "original_log_requests": 0, "full_generation": None, "final_context_acceptance": None}

def load_module(path, name):
    module_spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(module_spec)
    sys.modules[name] = module
    module_spec.loader.exec_module(module)
    return module

need(pin(read(BUNDLE / "original_recovery_reader.py", LIMITS["metadata_file_bytes"])) ==
     SPEC["bundle_files"]["original_recovery_reader.py"], "LITERAL_OFFLINE_RECOVERY_READER")
R = load_module(BUNDLE / "original_recovery_reader.py", "literal_original_recovery_reader")
REPORTS, regular_bytes, identity, parse = R.REPORTS, R.regular_bytes, R.identity, R.parse

def complete_pin(value, maximum=536870912):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}, "PIN_FIELDS")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= maximum, "PIN_SIZE")
    need(isinstance(value["sha256"], str) and re.fullmatch("[0-9a-f]{64}", value["sha256"])
         and isinstance(value["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", value["git_blob"]), "PIN_DIGEST")
    return value

def utc(value):
    need(isinstance(value, str) and value.endswith("Z"), "UTC_TIME")
    return dt.datetime.fromisoformat(value[:-1] + "+00:00")

def safe_relative(name):
    G.relative(name)
    need(len(name.encode("utf-8")) <= 4096, "PATH_LENGTH")
    return name

def current_scope(control, environ, payload, now):
    need(control.get("schema") == SCHEMA + ".Root-controls"
         and control.get("status") == "GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW"
         and control.get("repository") == SPEC["repository"]
         and control.get("specification") == SPEC_PIN
         and control.get("target") == {"commit": HEAD, "tree": TREE}, "CONTROL_SCOPE")
    need(control.get("mode") == "combined-accepted-table-exact-metadata-and-two-gates"
         and control.get("full_generation") is False
         and control.get("later_intake_included") is True
         and control.get("native_commands") == 0, "CURRENT_CONTEXT_ONLY")
    for name in ("controller_source", "root_source_review", "independent_source_review",
                 "root_input_review", "append_source_adoption", "input_DATA_adoption", "input_binding"):
        complete_pin(control.get(name), LIMITS["metadata_file_bytes"])
    need(control.get("append_source_adoption") == SPEC["append_source_adoption"]
         and control.get("profile") == SPEC["profile"] and control.get("table") == SPEC["table"],
         "EXACT_ACCEPTED_APPEND_SELECTION")
    complete_pin(control.get("current_successful_input"), LIMITS["member_bytes"])
    transport_scope(control.get("input_transport"))
    a = control.get("authority")
    fields = {"enabled", "scope", "nonce", "issued_at", "expires_at", "activation_limit",
              "event_name", "controller_ref", "main_before", "owner_agent_id", "ownership_at_issue",
              "target", "original_artifact_requests", "original_log_requests", "native_commands",
              "custody_ref", "custody_expected_old", "custody_push_limit", "main_updates",
              "validation_ref_updates", "existing_ref_rewrites", "publication_base",
              "metadata_target", "metadata_selection"}
    need(isinstance(a, dict) and set(a) == fields, "AUTHORITY_FIELDS")
    need(a["enabled"] is True and a["scope"] == "reviewed-ledger-append-metadata-and-fresh-custody"
         and a["activation_limit"] == 1 and a["target"] == control["target"]
         and a["event_name"] == "push" and a["controller_ref"] == "refs/heads/main"
         and a["original_artifact_requests"] == a["original_log_requests"] == a["native_commands"] == 0,
         "AUTHORITY_SCOPE")
    need(isinstance(a["nonce"], str) and re.fullmatch("[0-9a-f]{32,64}", a["nonce"]), "AUTHORITY_NONCE")
    own = a["ownership_at_issue"]
    need(type(a["owner_agent_id"]) is int and a["owner_agent_id"] > 0
         and isinstance(own, dict) and set(own) == {"agent_id", "fences", "receipt"}
         and own["agent_id"] == a["owner_agent_id"]
         and set(own["fences"]) == {"assembly", "transport", "organization"}
         and all(type(v) is int and v > 0 for v in own["fences"].values()), "CURRENT_OWNERSHIP")
    complete_pin(own["receipt"], LIMITS["metadata_file_bytes"])
    before = a["main_before"]
    need(isinstance(before, dict) and set(before) == {"commit", "tree"}
         and all(isinstance(v, str) and re.fullmatch("[0-9a-f]{40}", v) for v in before.values()),
         "PUBLISHED_CONTROLLER_PARENT")
    issued, expires = utc(a["issued_at"]), utc(a["expires_at"])
    need(issued <= now <= expires and 0 < (expires - issued).total_seconds() <= 14400, "AUTHORITY_WINDOW")
    publication_ref(a)
    expected = {"GITHUB_REPOSITORY": SPEC["repository"], "GITHUB_REPOSITORY_ID": str(SPEC["repository_id"]),
                "GITHUB_ACTOR_ID": str(SPEC["actor_id"]), "GITHUB_RUN_ATTEMPT": "1",
                "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main"}
    need(all(environ.get(k) == v for k, v in expected.items()), "EXACT_EVENT_ENVIRONMENT")
    sha = environ.get("GITHUB_SHA", "")
    need(re.fullmatch("[0-9a-f]{40}", sha) and sha != before["commit"]
         and environ.get("GITHUB_WORKFLOW_SHA") == sha
         and environ.get("GITHUB_WORKFLOW_REF") ==
         SPEC["repository"] + "/" + SPEC["workflow_path"] + "@refs/heads/main"
         and re.fullmatch("[1-9][0-9]{0,19}", environ.get("GITHUB_RUN_ID", "")), "WORKFLOW_IDENTITY")
    need(payload.get("ref") == "refs/heads/main" and payload.get("before") == before["commit"]
         and payload.get("after") == sha and payload.get("created") is False
         and payload.get("deleted") is False and payload.get("forced") is False
         and payload.get("head_commit", {}).get("id") == sha
         and payload.get("repository", {}).get("id") == SPEC["repository_id"]
         and payload.get("repository", {}).get("full_name") == SPEC["repository"]
         and payload.get("sender", {}).get("id") == SPEC["actor_id"], "EXACT_PUSH_EVENT")
    metadata_scope(control)
    return {"controller": sha, "before": before, "run_id": int(environ["GITHUB_RUN_ID"]), "attempt": 1}

def metadata_scope(control):
    selected=SPEC["metadata"]
    need(control.get("metadata_selection")==selected["selection"]
         and control.get("metadata_target")==selected["source_target"],
         "EXACT_CURRENT_METADATA_SELECTION")
    for name in ("metadata_owner_binding","metadata_owner_report","metadata_owner_admission"):
        complete_pin(control.get(name),LIMITS["metadata_file_bytes"])
    need(control["authority"].get("metadata_target")==selected["source_target"]
         and control["authority"].get("metadata_selection")==selected["selection"],
         "AUTHORITY_EXACT_METADATA_SCOPE")
    return selected

def hydration_filter(name):
    if name=="source-base" or re.fullmatch(r"stage-[0-9]{2}",name):
        return ["--filter=blob:none"]
    if re.fullmatch(r"metadata-stage-[0-9]{2}",name):
        return ["--filter=blob:limit=131072"]
    need(name in {"target","baseline"},"EXACT_HYDRATION_ROLE")
    return []

def hydration_domain(name,objects,target_objects):
    if name=="source-base" or re.fullmatch(r"stage-[0-9]{2}",name):
        need(set(objects)<=target_objects,"ADDITIONS_STAGE_BLOBS_ALREADY_IN_TARGET")
    elif re.fullmatch(r"metadata-stage-[0-9]{2}",name):
        allowed={p["git_blob"] for p in SPEC["metadata"]["body_pins"]}
        need(all(0<=p["bytes"]<=131072 for p in SPEC["metadata"]["body_pins"])
             and set(objects)-target_objects<=allowed,"ONLY_EXACT_SMALL_METADATA_BLOBS")
    return True

def publication_ref(a):
    prefix = SPEC["publication_scope"]["prefix"]
    ref = a.get("custody_ref")
    need(isinstance(ref, str) and ref == prefix + a.get("nonce", "")
         and re.fullmatch(re.escape(prefix) + "[0-9a-f]{32,64}", ref)
         and a.get("custody_expected_old") is None and a.get("custody_push_limit") == 1
         and a.get("main_updates") == a.get("validation_ref_updates") == a.get("existing_ref_rewrites") == 0,
         "FRESH_CUSTODY_REF_ONLY")
    base = a.get("publication_base")
    need(isinstance(base, dict) and set(base) == {"ref", "commit", "tree"}
         and base["ref"] == "refs/heads/organization/physical-reorganization-validation"
         and all(isinstance(base[k], str) and re.fullmatch("[0-9a-f]{40}", base[k])
                 for k in ("commit", "tree")), "FIXED_ADVERTISED_PUBLICATION_BASE")
    return ref

def bundle_check(control=None):
    files = dict(SPEC["bundle_files"])
    files["runtime-spec.json"] = SPEC_PIN
    if control is not None:
        selected = control.get("bundle_files")
        need(isinstance(selected, dict)
             and set(selected) == set(files) | {"integration_controller.py", "test_integration_controller.py"},
             "EXACT_RUNTIME_BUNDLE_DOMAIN")
        need(all(selected[k] == v for k, v in files.items()), "LITERAL_RUNTIME_DEPENDENCIES")
        files = selected
    for name, expected in files.items():
        safe_relative(name)
        need(pin(read(BUNDLE / name, LIMITS["metadata_file_bytes"])) == complete_pin(expected),
             "WHOLE_RUNTIME_FILE:" + name)
    return files

def phase_custody(phase, folder, expected_label):
    need(phase.get("label") == expected_label and type(phase.get("exit_code")) is int
         and phase.get("spawn_outcome") == "PROCESS_RETURNED"
         and phase.get("stream_complete") is True
         and phase.get("overflow") is False
         and phase.get("cleanup", {}).get("complete") is True
         and not phase["cleanup"].get("survivors")
         and not phase["cleanup"].get("errors"), "COMPLETE_PROCESS_CUSTODY")
    need(set(phase.get("streams", {})) == {"stdout", "stderr"}, "BOTH_PROCESS_STREAMS")
    for name in ("stdout", "stderr"):
        expected_path = folder / (expected_label + "." + name)
        row = phase["streams"][name]
        need(Path(row["path"]) == expected_path
             and pin(read(expected_path, LIMITS["phase_stream_bytes"])) == row["identity"], "WHOLE_PROCESS_STREAM")
    expected_status = "PASS" if phase["exit_code"] == 0 and phase.get("failure") is None else "FAILED"
    need(phase.get("status") == expected_status, "TRUE_PROCESS_OUTCOME")
    result_raw = read(folder / (expected_label + ".result.json"), 1048576)
    need(parsed(result_raw) == phase, "WHOLE_PROCESS_RESULT")
    return phase["exit_code"] == 0 and phase["status"] == "PASS"

def clean_environment(repo, out, network=False):
    env = G.clean_environment(repo, out)
    env.update({"GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0", "GIT_TRACE": "0",
                "GIT_TRACE_CURL": "0", "GIT_CURL_VERBOSE": "0", "GIT_CONFIG_COUNT": "0"})
    if network:
        token = os.environ.get("GH_TOKEN", "")
        need(token and "\n" not in token and "\r" not in token, "CURRENT_SCOPED_TOKEN")
        header = base64.b64encode(("x-access-token:" + token).encode("utf-8")).decode("ascii")
        env.update({"GIT_CONFIG_COUNT": "2", "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                    "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + header,
                    "GIT_CONFIG_KEY_1": "credential.helper", "GIT_CONFIG_VALUE_1": ""})
    return env

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        raise ValueError("GIT_BLOB_REDIRECT_REFUSED")

class ReadAPI:
    def __init__(self, root, deadline):
        self.root, self.deadline, self.requests, self.bytes = root, deadline, 0, 0
        self.root.mkdir(mode=0o700)
        self.opener = urllib.request.build_opener(NoRedirect())
    def blob(self, expected, destination):
        complete_pin(expected, LIMITS["metadata_file_bytes"])
        need(self.requests < LIMITS["read_requests"] and time.monotonic() < self.deadline, "READ_REQUEST_CAP")
        self.requests += 1
        url = "https://api.github.com/repos/" + SPEC["repository"] + "/git/blobs/" + expected["git_blob"]
        request = urllib.request.Request(url, headers={
            "Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "Accept-Encoding": "identity"}, method="GET")
        status, raw, request_id = None, b"", None
        try:
            response = self.opener.open(request, timeout=min(30, max(0.1, self.deadline-time.monotonic())))
            with response:
                status = response.status
                request_id = response.headers.get("x-github-request-id")
                need(status == 200 and response.headers.get("Content-Encoding", "identity").lower() == "identity",
                     "ORDINARY_GIT_BLOB_RESPONSE")
                raw = response.read(LIMITS["response_bytes"] + 1)
        except urllib.error.HTTPError as exc:
            status = exc.code
            request_id = exc.headers.get("x-github-request-id")
            raw = exc.read(LIMITS["response_bytes"] + 1)
        finally:
            need(len(raw) <= LIMITS["response_bytes"], "READ_RESPONSE_CAP")
            self.bytes += len(raw)
            need(self.bytes <= LIMITS["total_response_bytes"], "READ_TOTAL_CAP")
            label = "git-blob-%03d" % self.requests
            write(self.root / (label + ".body"), raw)
            write(self.root / (label + ".json"), encoded({
                "schema": SCHEMA + ".ordinary-Git-read", "index": self.requests, "url": url,
                "status": status, "request_id": request_id, "body": pin(raw),
                "original_endpoint": False, "retry": False}))
        need(status == 200, "ORDINARY_GIT_BLOB_HTTP")
        obj = parsed(raw)
        compact = "".join(obj.get("content", "").split())
        data = base64.b64decode(compact, validate=True)
        need(obj.get("encoding") == "base64" and obj.get("sha") == expected["git_blob"]
             and obj.get("size") == expected["bytes"] and base64.b64encode(data).decode("ascii") == compact
             and pin(data) == expected, "COMPLETE_ORDINARY_GIT_BLOB")
        write(destination, data, LIMITS["metadata_file_bytes"])
        return data













def transport_scope(value):
    fields = {"kind", "commit", "tree", "ref", "catalog_path", "catalog", "selected_prefix",
              "source_controller", "source_root_adoption", "publication_parent"}
    contract = SPEC["input_transport_contract"]
    need(isinstance(value, dict) and set(value) == fields
         and value["kind"] == "saved-artifact-recovery-custody",
         "EXACT_INPUT_TRANSPORT_FIELDS")
    need(value["catalog_path"] == "catalog.json" and value["selected_prefix"] == "outputs"
         and all(isinstance(value[k], str) and re.fullmatch("[0-9a-f]{40}", value[k])
                 for k in ("commit", "tree"))
         and isinstance(value["ref"], str)
         and re.fullmatch("refs/heads/organization/physical-ledger-recovery-[0-9a-f]{32,64}", value["ref"]),
         "IMMUTABLE_INPUT_CUSTODY_SCOPE")
    complete_pin(value["catalog"], LIMITS["metadata_file_bytes"])
    need(value["source_controller"] == contract["source_controller"], "EXACT_RECOVERY_CONTROLLER")
    need(value["source_root_adoption"] == contract["source_root_adoption"], "EXACT_RECOVERY_SOURCE_ADOPTION")
    parent = value["publication_parent"]
    need(isinstance(parent, dict) and set(parent) == {"ref", "commit", "tree"}
         and parent["ref"] in ("refs/heads/main", "refs/heads/organization/physical-reorganization-validation")
         and all(isinstance(parent[k], str) and re.fullmatch("[0-9a-f]{40}", parent[k])
                 for k in ("commit", "tree")), "RECOVERY_CUSTODY_PARENT")
    return value

def recovery_data_scope(control, adoption, files):
    transport = transport_scope(control["input_transport"])
    contract = SPEC["input_transport_contract"]
    need(control["input_DATA_adoption"] == contract["Root_DATA_adoption"], "EXACT_GENUINE_ROOT_DATA_PIN")
    recovery, custody = adoption.get("recovery"), adoption.get("custody")
    need(isinstance(recovery, dict) and isinstance(custody, dict)
         and recovery.get("source") == transport["source_controller"]
         and recovery.get("Root_source_review") == transport["source_root_adoption"]
         and recovery.get("actual_current_cases") == {"relay": 26, "saved_custody": 14, "upload_guard": 6},
         "ROOT_RECOVERY_SOURCE_AND_CASES")
    need(custody.get("kind") == "saved-artifact-recovery-custody"
         and all(custody.get(k) == transport[k] for k in ("commit", "tree", "catalog"))
         and custody.get("parent") == transport["publication_parent"]["commit"]
         and custody.get("complete_files") == 97 and custody.get("all_eight_raw_outputs_bound") is True
         and files == contract["expected_outputs"], "ROOT_RECOVERY_CUSTODY_JOIN")
    need(adoption.get("whole_saved_gzip_inverse") is True
         and adoption.get("original_wrapper_outcome") == "FAILED"
         and adoption.get("original_snapshot_members") == 412
         and adoption.get("candidate") is None and adoption.get("canonical_gate_acceptance") is None
         and adoption.get("native_acceptance") is None and adoption.get("authority") is None,
         "ROOT_RECOVERY_DATA_SCOPE")
    process = adoption.get("original_source_process", {})
    need(process.get("phase") == "22-post14d-integration"
         and type(process.get("exit_code")) is int and process["exit_code"] == 0
         and process.get("status") == "PASS" and process.get("complete_streams") is True
         and process.get("complete_cleanup") is True, "ROOT_ORIGINAL_SUCCESSFUL_SOURCE_PROCESS")
    for key in ("original_member_inventory", "original_validation"):
        need(adoption.get(key) == contract["observed_records"][key], "EXACT_ROOT_RECORD:" + key)
    for key in ("current_terminal", "current_publication"):
        complete_pin(recovery.get(key), LIMITS["metadata_file_bytes"])
    return {"transport": transport, "outputs": files, **contract["observed_records"]}

def recovery_publication_scope(adoption, transport, terminal, publication):
    need(terminal.get("schema") == "p196.saved-recovery.native-custody.v1.terminal"
         and terminal.get("status") == "COMPLETE_RECOVERY_CUSTODY"
         and terminal.get("failure") is None and terminal.get("publication") == publication
         and terminal.get("producer_rerun") is False
         and terminal.get("original_producer_requests") == 0
         and terminal.get("original_LOG_requests") == 0
         and terminal.get("candidate") is None and terminal.get("canonical_gate_acceptance") is None
         and terminal.get("native_acceptance") is None, "ACTUAL_RECOVERY_TERMINAL")
    need(publication.get("schema") == "p196.saved-recovery.native-custody.v1.publication"
         and publication.get("status") == "PUBLISHED_RECOVERY_CUSTODY"
         and all(publication.get(k) == transport[k] for k in ("commit", "tree", "ref", "catalog"))
         and publication.get("parent") == transport["publication_parent"]["commit"]
         and publication.get("advertised_local_exclusion") == transport["publication_parent"]
         and publication.get("push_attempts") == 1 and publication.get("creation_only_expected_old") is None
         and publication.get("main_updates") == publication.get("validation_ref_updates") == 0
         and publication.get("original_producer_requests") == 0
         and publication.get("candidate") is None and publication.get("native_acceptance") is None,
         "ACTUAL_PUBLISHED_RECOVERY_CUSTODY")
    phase = publication.get("push_phase", {})
    need(type(phase.get("exit_code")) is int and phase["exit_code"] == 0
         and phase.get("status") == "PASS" and phase.get("failure") is None
         and phase.get("spawn_outcome") == "PROCESS_RETURNED" and phase.get("stream_complete") is True
         and phase.get("overflow") is False and phase.get("cleanup", {}).get("complete") is True
         and not phase["cleanup"].get("survivors") and not phase["cleanup"].get("errors"),
         "ACTUAL_COMPLETE_CUSTODY_PUSH")
    need(adoption["custody"]["commit"] == publication["commit"]
         and adoption["custody"]["tree"] == publication["tree"], "DATA_PUBLICATION_JOIN")
    return {"terminal": adoption["recovery"]["current_terminal"],
            "publication": adoption["recovery"]["current_publication"],
            "whole_records_read": True, "source_process_reexecuted": False,
            "push_stream_bodies_reread_here": False, "candidate": None}

def successful_input_scope(control, binding, adoption):
    need(binding.get("schema") == "p196.ledger-append.input-binding.v1"
         and binding.get("status") == "ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT"
         and binding.get("profile") == SPEC["profile"]
         and binding.get("input_kind") == SPEC["input_kind"]
         and binding.get("source_base") == SPEC["source_base"]
         and binding.get("source_target") == {"commit": HEAD, "tree": TREE}
         and binding.get("execution_authority") is None
         and binding.get("Root_DATA_adoption") == control["input_DATA_adoption"],
         "GENUINE_EXACT_APPEND_INPUT_BINDING")
    files = binding.get("source_input_files")
    need(isinstance(files, dict) and set(files) == set(SPEC["input_files"]), "EXACT_EIGHT_INPUT_FILES")
    for value in files.values():
        complete_pin(value, LIMITS["member_bytes"])
    need(sum(p["bytes"] for p in files.values()) <= LIMITS["input_total_bytes"], "COMPLETE_INPUT_BYTE_CAP")
    need(binding.get("current_successful_input") == files["integrated.manifest.json"]
         and control.get("current_successful_input") == files["integrated.manifest.json"],
         "CURRENT_INPUT_MAP_IDENTITY")
    need(adoption.get("schema") == "p196.Root-ledger-input-DATA.v1"
         and adoption.get("status") == "ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and adoption.get("author") == "/root"
         and adoption.get("input_kind") == SPEC["input_kind"]
         and adoption.get("source_target") == SPEC["source_base"]
         and adoption.get("source_program") == SPEC["input_producer"]["program"]
         and adoption.get("source_input_files") == files
         and adoption.get("current_successful_input") == files["integrated.manifest.json"]
         and type(adoption.get("actual_source_process_exit")) is int
         and adoption["actual_source_process_exit"] == 0
         and adoption.get("actual_source_process_complete") is True
         and adoption.get("native_acceptance") is None, "GENUINE_SUCCESSFUL_INPUT_DATA")
    recovery_data_scope(control, adoption, files)
    return files

def custody_tree_rows(raw):
    need(raw.endswith(b"\0") and len(raw) <= 33554432, "COMPLETE_INPUT_TYPED_TREE")
    result = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, path_raw = record.split(b"\t", 1)
        mode, kind, blob, length = header.decode("ascii").split()
        path = safe_relative(path_raw.decode("utf-8", errors="strict"))
        need(mode == "100644" and kind == "blob" and re.fullmatch("[0-9a-f]{40}", blob)
             and length.isdecimal() and path not in result, "INPUT_TYPED_LEAF")
        result[path] = {"mode": mode, "git_blob": blob, "bytes": int(length)}
        need(len(result) <= LIMITS["publication_files"], "INPUT_TYPED_FILE_CAP")
    return result

def recovery_catalog_records(catalog, transport, tree):
    transport_scope(transport)
    contract = SPEC["input_transport_contract"]
    caps = contract["limits"]
    need(catalog.get("schema") == contract["source_schema"]
         and catalog.get("kind") == "saved-artifact-recovery-custody"
         and catalog.get("source") == transport["source_controller"]
         and catalog.get("Root_source_adoption") == transport["source_root_adoption"]
         and catalog.get("custody_parent") == transport["publication_parent"]
         and catalog.get("saved_target") == contract["saved_target"]
         and catalog.get("consumed_original") == contract["consumed_original"]
         and catalog.get("previous_failed_manifest") == contract["failed_manifest"]
         and catalog.get("previous_failed_receipt") == contract["failed_receipt"],
         "EXACT_RECOVERY_CUSTODY_CATALOG")
    need(catalog.get("candidate") is None and catalog.get("Root_DATA_acceptance") is None
         and catalog.get("canonical_gate_acceptance") is None and catalog.get("native_acceptance") is None
         and catalog.get("all_original_members_CRC_and_hash_checked") is True
         and catalog.get("whole_saved_gzip_inverse") is True
         and catalog.get("original_archive_identity") == contract["original_archive"],
         "RECOVERY_ONLY_NO_SOURCE_CANDIDATE")
    records = catalog.get("files")
    need(isinstance(records, list) and 0 < len(records) < caps["custody_files"],
         "BOUNDED_RECOVERY_CATALOG")
    by_path, total = {}, 0
    for row in records:
        need(isinstance(row, dict) and set(row) == {"path", "identity"}, "RECOVERY_CATALOG_ROW")
        path = safe_relative(row["path"])
        need(path not in by_path and path.split("/")[0] in {"outputs", "archive", "records", "diagnostics"},
             "RECOVERY_CATALOG_PATH")
        value = complete_pin(row["identity"], caps["custody_blob_bytes"])
        total += value["bytes"]
        need(tree.get(path) == {"mode": "100644", "git_blob": value["git_blob"], "bytes": value["bytes"]},
             "RECOVERY_CATALOG_TYPED_LEAF")
        by_path[path] = row
    need(total + transport["catalog"]["bytes"] <= caps["custody_new_bytes"]
         and set(tree) == set(by_path) | {"catalog.json"}
         and tree["catalog.json"] == {"mode": "100644", "git_blob": transport["catalog"]["git_blob"],
                                      "bytes": transport["catalog"]["bytes"]},
         "COMPLETE_RECOVERY_TYPED_DOMAIN")
    archive = catalog.get("saved_archive", {})
    raw_identity = complete_pin(archive.get("original_identity"), caps["custody_new_bytes"])
    compressed = complete_pin(archive.get("compressed_identity"), caps["gzip_bytes"])
    need(raw_identity["bytes"] == contract["saved_target"]["archive"]["bytes"]
         and raw_identity["sha256"] == contract["saved_target"]["archive"]["sha256"]
         and archive.get("schema") == "p196.saved-recovery.native-custody.v1.saved-archive"
         and archive.get("compression") == "gzip" and archive.get("whole_inverse_verified") is True
         and archive.get("nested_original_identity") == contract["original_archive"],
         "SAVED_ARCHIVE_IDENTITY_AND_INVERSE")
    parts = archive.get("parts")
    need(isinstance(parts, list) and 0 < len(parts) <= caps["archive_parts"], "SAVED_ARCHIVE_PART_COUNT")
    offset, names = 0, set()
    for i, part in enumerate(parts):
        need(isinstance(part, dict) and set(part) == {"path", "offset", "identity"}
             and part["path"] == "archive/part-%03d.gzpart" % i
             and type(part["offset"]) is int and part["offset"] == offset, "SAVED_ARCHIVE_PART_ORDER")
        value = complete_pin(part["identity"], caps["archive_part_bytes"])
        need(value["bytes"] > 0 and by_path.get(part["path"]) == {"path": part["path"], "identity": value},
             "SAVED_ARCHIVE_PART_TREE_JOIN")
        offset += value["bytes"]; names.add(part["path"])
    need(offset == compressed["bytes"]
         and {p for p in by_path if p.startswith("archive/")} == names, "WHOLE_ARCHIVE_PART_DOMAIN")
    return by_path

def selected_custody_files(catalog, transport, files, tree):
    by_path = recovery_catalog_records(catalog, transport, tree)
    contract = SPEC["input_transport_contract"]
    need(isinstance(files, dict) and set(files) == set(SPEC["input_files"])
         and files == contract["expected_outputs"] == catalog.get("outputs"), "EXACT_EIGHT_RESTORE_FILES")
    for value in files.values():
        complete_pin(value, LIMITS["member_bytes"])
    need(sum(value["bytes"] for value in files.values()) <= LIMITS["input_total_bytes"],
         "RESTORE_INPUT_TOTAL_CAP")
    joined = catalog.get("original_integration_outputs", {})
    need(joined.get("outputs") == files and joined.get("complete_terminal_member_identity_join") is True
         and joined.get("original_wrapper_outcome") == "FAILED"
         and joined.get("canonical_gate_acceptance") is None and joined.get("native_acceptance") is None,
         "RECOVERED_SUCCESSFUL_HELPER_FAILED_WRAPPER")
    selected = []
    for name, wanted in sorted(files.items()):
        path = "outputs/" + name
        need(by_path.get(path) == {"path": path, "identity": wanted}, "RAW_COMPLETE_INPUT_IDENTITY")
        selected.append({"name": name, "original_path": path, "identity": wanted, "representation": "raw"})
    need({p for p in by_path if p.startswith("outputs/")} == {"outputs/" + name for name in files},
         "EXACT_RAW_OUTPUT_DOMAIN")
    return selected

def restore_input(a):
    selection_raw = read(Path(a.input), LIMITS["metadata_file_bytes"])
    need(hashlib.sha256(selection_raw).hexdigest() == a.selection_sha256, "EXACT_RESTORE_SELECTION")
    selection = parsed(selection_raw)
    catalog_raw = read(Path(a.catalog), LIMITS["metadata_file_bytes"])
    need(pin(catalog_raw) == selection["transport"]["catalog"], "EXACT_RESTORE_CATALOG")
    catalog = parsed(catalog_raw)
    tree = custody_tree_rows(read(Path(a.index), 33554432))
    outputs = selected_custody_files(catalog, selection["transport"], selection["files"], tree)
    catalog_rows = recovery_catalog_records(catalog, selection["transport"], tree)
    recovery_DATA = selection["recovery_DATA"]
    need(recovery_DATA["transport"] == selection["transport"] and recovery_DATA["outputs"] == selection["files"],
         "RESTORE_ROOT_RECOVERY_SELECTION")
    rows = [catalog_rows[path] for path in sorted(catalog_rows) if not path.startswith("archive/")]
    need(sum(row["identity"]["bytes"] for row in rows) <= LIMITS["input_total_bytes"],
         "COMPLETE_RAW_INPUT_BYTE_CAP")
    out = Path(a.out).absolute()
    need(not out.exists() and out.parent.is_dir(), "FRESH_INPUT_RESTORATION")
    out.mkdir(mode=0o700); export = out / "export"; export.mkdir(mode=0o700)
    evidence = out / "evidence"; evidence.mkdir(mode=0o700)
    deadline = time.monotonic() + LIMITS["restoration_seconds"]
    repo = Path(a.repo).resolve(strict=True)
    program = str(Path(shutil.which("git") or "").resolve(strict=True))
    command = [program, "-c", "core.hooksPath=/dev/null", "-c", "credential.helper=",
               "-c", "protocol.ext.allow=never", "cat-file", "--batch"]
    observed, child, complete, cleanup, validation = [], None, False, None, None
    try:
        child = subprocess.Popen(command, cwd=repo, env=clean_environment(repo, out), stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=sys.stderr, close_fds=True)
        for row in rows:
            expected = row["identity"]; path = row["path"]
            destination = export / path.split("/", 1)[1] if path.startswith("outputs/") else evidence / path
            destination.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            need(time.monotonic() < deadline, "INPUT_RESTORATION_DEADLINE")
            child.stdin.write((expected["git_blob"] + "\n").encode("ascii")); child.stdin.flush()
            header = child.stdout.readline(128)
            need(header == (expected["git_blob"] + " blob " + str(expected["bytes"]) + "\n").encode("ascii"),
                 "EXACT_LOCAL_RAW_HEADER")
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
            count = 0
            with destination.open("xb") as stream:
                while count < expected["bytes"]:
                    need(time.monotonic() < deadline, "INPUT_RESTORATION_DEADLINE")
                    data = child.stdout.read(min(65536, expected["bytes"] - count))
                    need(bool(data), "COMPLETE_LOCAL_RAW_BYTES")
                    count += len(data); sha.update(data); git.update(data); stream.write(data)
                stream.flush(); os.fsync(stream.fileno())
            value = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
            need(child.stdout.read(1) == b"\n" and value == expected, "WHOLE_LOCAL_RAW_IDENTITY")
            need(file_pin(destination, SPEC["input_transport_contract"]["limits"]["custody_blob_bytes"]) == expected,
                 "WHOLE_RAW_DISK_READBACK")
            observed.append({"path": path, "identity": value, "representation": "raw", "complete": True})
        child.stdin.close()
        need(child.stdout.read(1) == b"" and child.wait(timeout=30) == 0, "LOCAL_RESTORE_GIT_EXIT")
        try:
            validation = recovery_evidence_join(evidence, catalog, selection["files"], recovery_DATA)
        except R.Stop as error:
            raise G.Refusal("ORIGINAL_RECOVERY:" + R.safe_error(error)) from error
        need({p.name for p in export.iterdir()} == set(SPEC["input_files"]), "EXACT_RESTORED_EIGHT_FILES")
        for row in outputs:
            need(file_pin(export / row["name"], LIMITS["member_bytes"]) == row["identity"],
                 "WHOLE_EIGHT_RAW_SOURCE_FILES")
        complete = True
    finally:
        try:
            if child is not None:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=10)
                if child.stdin is not None and not child.stdin.closed:
                    child.stdin.close()
                if child.stdout is not None:
                    child.stdout.close()
            cleanup = {"complete": True, "exit_code": child.returncode if child else None}
        except BaseException as exc:
            cleanup = {"complete": False, "exception_type": type(exc).__name__}
        write(out / "restoration.json", encoded({"schema": SCHEMA + ".successful-input-restoration",
            "complete": complete and cleanup["complete"], "selection": pin(selection_raw), "catalog": pin(catalog_raw),
            "files_completed": observed, "original_validation": validation, "cleanup": cleanup,
            "original_requests": 0, "members_executed": False, "native_commands": 0,
            "archive_reinflated_here": False, "input_DATA_acceptance": None,
            "source_candidate": None}), LIMITS["metadata_file_bytes"])
    need(complete and cleanup["complete"], "COMPLETE_LOCAL_RESTORE_AND_CLEANUP")
    return 0

def phase_join(name, report_dir, members, expected_success):
    prefix = "p196-ledger-integration-evidence/phases/"
    def raw(suffix):
        path = prefix + name + "." + suffix
        need(path in REPORTS and path in members, "ORIGINAL_PHASE_MEMBER")
        value = regular_bytes(report_dir / ("report-%03d.bin" % REPORTS.index(path)), R.LIMITS["report_bytes"])
        need(identity(value) == members[path]["identity"], "WHOLE_ORIGINAL_PHASE_MEMBER")
        return value
    result = parse(raw("result.json"))
    need(result.get("label") == name and type(result.get("exit_code")) is int
         and result.get("spawn_outcome") == "PROCESS_RETURNED"
         and result.get("stream_complete") is True and result.get("overflow") is False
         and result.get("cleanup", {}).get("complete") is True
         and not result["cleanup"].get("survivors") and not result["cleanup"].get("errors")
         and set(result.get("streams", {})) == {"stdout", "stderr"}, "COMPLETE_ORIGINAL_PROCESS")
    parents = set()
    for kind in ("stdout", "stderr"):
        row = result["streams"][kind]; path = PurePosixPath(row.get("path", ""))
        need(path.is_absolute() and path.name == name + "." + kind and path.parent.name == "phases"
             and row.get("identity") == identity(raw(kind)), "ORIGINAL_PROCESS_WHOLE_STREAM")
        parents.add(str(path.parent))
    need(len(parents) == 1, "ORIGINAL_PROCESS_STREAM_PARENT")
    success = result["exit_code"] == 0 and result.get("failure") is None
    need(success is expected_success and result.get("status") == ("PASS" if success else "FAILED"),
         "ORIGINAL_PROCESS_TRUE_OUTCOME")
    return {"label": name, "identity": identity(raw("result.json")), "exit_code": result["exit_code"],
            "complete_streams": True, "complete_cleanup": True, "status": result["status"],
            "original_paths_retained": True}

def recovery_evidence_join(folder, catalog, files, recovery_DATA):
    contract = SPEC["input_transport_contract"]
    def record(name, expected=None):
        raw = read(folder / "records" / name, LIMITS["metadata_file_bytes"])
        if expected is not None:
            need(pin(raw) == expected, "ROOT_RECOVERY_RECORD:" + name)
        return parsed(raw)
    for name, key in (("failed-manifest.json", "failed_manifest"), ("failed-receipt.json", "failed_receipt")):
        raw = read(folder / "records" / name, LIMITS["metadata_file_bytes"])
        need(pin(raw) == contract[key] and raw == read(BUNDLE / name, LIMITS["metadata_file_bytes"]),
             "LITERAL_RECOVERY_FAILURE_RECORD")
    failed = parsed(read(BUNDLE / "failed-manifest.json", LIMITS["metadata_file_bytes"]))
    inventory = record("original-member-inventory.json", recovery_DATA["original_member_inventory"])
    validation = record("original-validation.json", recovery_DATA["original_validation"])
    archive = record("saved-archive.json", recovery_DATA["saved_archive_record"])
    need(inventory.get("schema") == "p196-ledger-recovery-members-v1"
         and inventory.get("source") == contract["consumed_original"]
         and inventory.get("archive_identity") == contract["original_archive"]
         and inventory.get("complete") is True and inventory.get("members_executed") is False,
         "COMPLETE_ORIGINAL_MEMBER_CUSTODY")
    members = inventory.get("members")
    need(isinstance(members, list) and 0 < len(members) <= contract["limits"]["original_members"],
         "ORIGINAL_MEMBER_DOMAIN")
    indexed, file_count = {}, 0
    for row in members:
        need(isinstance(row, dict) and isinstance(row.get("directory"), bool)
             and row.get("complete_CRC_checked") is True, "ORIGINAL_CRC_RECORD")
        path = row["path"]
        safe_relative(path.rstrip("/") if row["directory"] else path)
        need(path not in indexed, "ORIGINAL_MEMBER_UNIQUENESS")
        complete_pin(row["identity"], R.LIMITS["zip_member_bytes"])
        indexed[path] = row
        file_count += not row["directory"]
    need(file_count == contract["limits"]["complete_original_files"]
         and inventory.get("directory", {}).get("member_count") == len(members), "COMPLETE412_SNAPSHOT")
    need(archive == catalog["saved_archive"]
         and catalog["original_integration_outputs"] == failed["original_integration_outputs"]
         and catalog["original_snapshot"] == failed["original_snapshot"]
         and catalog["diagnostics"] == failed["diagnostics"], "LITERAL_ORIGINAL_JOINS")
    reports = folder / "original-reports"
    need(not reports.exists(), "FRESH_ORIGINAL_REPORT_READER")
    reports.mkdir(mode=0o700)
    for i, row in enumerate(catalog["diagnostics"]):
        need(row["member"] in R.REPORTS and row["local_file"] == "report-%03d.bin" % R.REPORTS.index(row["member"])
             and row["member"] in indexed and row["identity"] == indexed[row["member"]]["identity"],
             "ORIGINAL_DIAGNOSTIC_MEMBER_JOIN")
        raw = read(folder / "diagnostics" / ("%03d.bin" % i), R.LIMITS["report_bytes"])
        need(pin(raw) == row["identity"], "COMPLETE_ORIGINAL_DIAGNOSTIC")
        write(reports / row["local_file"], raw, R.LIMITS["report_bytes"])
    for name, expected in R.EXPECTED_MEMBERS.items():
        need(name in indexed and indexed[name]["identity"] == expected, "ORIGINAL_KNOWN_MEMBER_JOIN")
    snapshot = R.snapshot_join(members, reports)
    outputs = R.integration_output_join(members, reports)
    need(snapshot == inventory["original_snapshot"] == catalog["original_snapshot"]
         and outputs == inventory["original_integration_outputs"] == catalog["original_integration_outputs"]
         and outputs["outputs"] == files, "LITERAL_READER_SNAPSHOT_AND_OUTPUTS")
    phases = [phase_join(name, reports, indexed, passed) for name, passed in
              (("01-cases-wrapper", True), ("02-cases-post14d", True), ("22-post14d-integration", True),
               ("23-isolated-clone", True), ("24-isolated-checkout", True), ("25-isolated-baseline", False))]
    need(validation.get("schema") == "p196.saved-recovery.native-custody.v1.original-validation"
         and validation.get("complete") is True and validation.get("member_inventory_complete") is True
         and validation.get("original_archive") == contract["original_archive"]
         and validation.get("original_snapshot") == snapshot
         and validation.get("original_integration_outputs") == outputs
         and validation.get("phase_custody") == phases and validation.get("outputs") == files
         and validation.get("original_wrapper_outcome") == "FAILED"
         and validation.get("inverse_reexecuted") is False
         and validation.get("Root_DATA_acceptance") is None and validation.get("candidate") is None
         and validation.get("canonical_gate_acceptance") is None and validation.get("native_acceptance") is None,
         "EXACT_RECOVERY_VALIDATION_SCOPE")
    return {"schema": SCHEMA + ".recovered-input-evidence", "complete": True,
            "original_member_inventory": recovery_DATA["original_member_inventory"],
            "original_validation": recovery_DATA["original_validation"],
            "saved_archive_record": recovery_DATA["saved_archive_record"],
            "phase_custody": phases, "original_cases": outputs["original_cases"],
            "original_snapshot": snapshot, "original_wrapper_outcome": "FAILED",
            "archive_reinflated_here": False,
            "archive_scope": "Whole original ZIP/member checks and saved gzip inverse are authenticated from the independently reviewed recovery, its exact typed custody and genuine Root DATA. This consumer rechecks all original diagnostic joins and eight raw outputs.",
            "whole_input_inverse": "The literal append helper rechecks the complete ledger inverse before mutation.",
            "candidate": None, "canonical_gate_acceptance": None, "native_acceptance": None}

def append_failure_details(folder):
    path = Path(folder) / "failure.json"
    if not path.exists():
        return None
    raw = read(path, 1048576)
    value = parsed(raw)
    need(value.get("schema") == "p196.ledger-append.failure.v1" and value.get("status") == "FAILED"
         and isinstance(value.get("stage"), str) and isinstance(value.get("message"), str)
         and len(value["message"]) <= 1024 and value.get("native_commands") == 0
         and value.get("refs_changed") is False and value.get("current_acceptance") is None,
         "EXACT_APPEND_FAILURE_RECORD")
    return {"identity": pin(raw), "complete_record": value}

def helper_failure_context(exc, module):
    allowed_files = {str((BUNDLE / name).resolve()): name for name in
                     ("append_accepted_ledger.py", "integrate_post14d.py",
                      "repair_physical_ledger.py", "physical_migration.py")}
    allowed_keys = ("path", "old", "name", "key", "label", "role", "stage", "index",
                    "i", "j", "count", "offset", "length", "mode")
    frames, tb, visited = [], exc.__traceback__, 0
    while tb is not None and visited < 64:
        visited += 1
        frame = tb.tb_frame
        filename = str(Path(frame.f_code.co_filename).resolve())
        if filename in allowed_files:
            values = {}
            for key in allowed_keys:
                value = frame.f_locals.get(key)
                if isinstance(value, str) and len(value.encode("utf-8")) <= 4096:
                    values[key] = value
                elif value is None or type(value) in (bool, int):
                    values[key] = value
            frames.append({"file": allowed_files[filename], "function": frame.f_code.co_name,
                           "line": tb.tb_lineno, "selected_locals": values})
            need(len(frames) <= 16, "FAILURE_CONTEXT_FRAME_CAP")
        tb = tb.tb_next
    record = {"schema": SCHEMA + ".append-failure-context", "status": "FAILED",
              "exception_type": type(exc).__name__, "message": str(exc)[:1024],
              "helper_stage": module.STATE.get("stage"), "frames": frames,
              "traceback_complete": tb is None, "predicate_changed": False,
              "native_acceptance": None}
    need(len(encoded(record)) <= 65536, "FAILURE_CONTEXT_BYTE_CAP")
    return record

def append_child(a):
    source = BUNDLE / "append_accepted_ledger.py"
    need(file_pin(source, LIMITS["metadata_file_bytes"]) ==
         SPEC["bundle_files"]["append_accepted_ledger.py"], "LITERAL_APPEND_CHILD")
    module = load_module(source, "exact_accepted_append_child")
    original_run = module.run
    diagnostic = Path(a.diagnostic).absolute()
    need(diagnostic.parent.is_dir() and not diagnostic.exists(), "FRESH_APPEND_DIAGNOSTIC")
    def observed_run(arguments):
        try:
            return original_run(arguments)
        except BaseException as exc:
            try:
                record = helper_failure_context(exc, module)
                write(diagnostic, encoded(record), 65536)
                print("P196_APPEND_FAILURE_CONTEXT " + encoded(record).decode("ascii").strip(),
                      file=sys.stderr, flush=True)
            except BaseException as observer_error:
                print("P196_APPEND_OBSERVER_FAILURE " + type(observer_error).__name__,
                      file=sys.stderr, flush=True)
            raise
    module.run = observed_run
    argv = [str(source)]
    for name in ("repo", "inputs", "table", "profile", "profile_sha256", "binding",
                 "binding_sha256", "data", "input_adoption", "out"):
        value = getattr(a, name)
        need(isinstance(value, str) and bool(value), "COMPLETE_APPEND_ARGUMENTS:" + name)
        argv.extend(("--" + name.replace("_", "-"), value))
    previous = sys.argv
    try:
        sys.argv = argv
        return module.main()
    finally:
        sys.argv = previous

def cases(a):
    sys.path.insert(0, str(BUNDLE))
    target = {"append":"test_append_accepted_ledger.py","wrapper":"test_integration_controller.py",
              "metadata":"test_compose_metadata_owners.py"}[a.suite]
    module = load_module(BUNDLE / target, "owned_" + a.suite + "_cases")
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    tests = G.flatten_suite(suite)
    expected = (SPEC["metadata"]["case_count"] if a.suite == "metadata" else
                SPEC["append_case_count"] if a.suite == "append" else SPEC["wrapper_case_count"])
    need(len(tests) == expected and len({t.id() for t in tests}) == expected, "EXACT_FIXTURE_COUNT")
    expected_names = (SPEC["metadata"]["cases"] if a.suite == "metadata" else
                      SPEC["append_cases"] if a.suite == "append" else SPEC["wrapper_cases"])
    need(sorted(t._testMethodName for t in tests) == sorted(expected_names), "EXACT_SELECTED_METHODS")
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(unittest.TestSuite(tests))
    receipt = {"schema": SCHEMA + ".owned-cases", "suite": a.suite, "count": result.testsRun,
               "methods": [t.id() for t in tests], "failures": len(result.failures), "errors": len(result.errors),
               "skips": len(result.skipped), "successful": result.wasSuccessful(),
               "complete": result.testsRun == expected, "native_commands": 0}
    write(Path(a.out), encoded(receipt))
    return 0 if receipt["successful"] and receipt["complete"] and receipt["skips"] == 0 else 1

def file_pin(path, cap=536870912):
    return G.file_identity(Path(path), cap)[0]

def unchanged_single_path(raw):
    need(raw == b"M\0" + MANIFEST.encode("utf-8") + b"\0", "ONE_MANIFEST_MODIFICATION")
    return True

def verify_commit(raw, expected_sha, tree, parent):
    need(hashlib.sha1(b"commit " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == expected_sha,
         "COMMIT_OBJECT_HASH")
    header = raw.split(b"\n\n", 1)[0].decode("utf-8").splitlines()
    need([x[5:] for x in header if x.startswith("tree ")] == [tree]
         and [x[7:] for x in header if x.startswith("parent ")] == [parent], "EXACT_ORDERED_PARENT")
    return True

def verify_baseline(commit, tree, expected):
    need(commit == expected["commit"] and tree == expected["tree"], "AUTHENTICATED_REQUIRED_COMMIT_TREE")
    return True

def measured_fit(ledger_bytes, new_bytes, pack_bytes):
    need(type(ledger_bytes) is int and 0 < ledger_bytes <= LIMITS["publication_blob_bytes"],
         "LEDGER_NATIVE_GIT_BLOB_FIT")
    need(type(new_bytes) is int and 0 < new_bytes <= LIMITS["publication_new_bytes"],
         "NEW_GIT_OBJECT_BYTES_CAP")
    need(type(pack_bytes) is int and 0 < pack_bytes <= LIMITS["pack_bytes"], "MEASURED_GIT_PACK_CAP")
    return True

def exact_context_fields(receipt):
    need(receipt.get("native_commands") == 0 and receipt.get("full_generation") is None
         and receipt.get("final_context_acceptance") is None, "NO_FUTURE_ACCEPTANCE")
    return True

class Runtime:
    def __init__(self, a):
        self.args = a
        self.repo = Path(a.repo).resolve(strict=True)
        self.out = Path(a.out).absolute()
        self.private = Path(a.private).absolute()
        need(self.repo.is_dir() and not self.out.exists() and not self.private.exists()
             and not self.out.is_relative_to(self.repo) and not self.private.is_relative_to(self.repo),
             "FRESH_EXTERNAL_RUNTIME_DIRECTORIES")
        self.out.mkdir(mode=0o700); self.private.mkdir(mode=0o700)
        self.phases = self.out / "phases"; self.phases.mkdir(mode=0o700)
        self.inputs = self.out / "inputs"; self.inputs.mkdir(mode=0o700)
        self.deadline = time.monotonic() + LIMITS["aggregate_seconds"]
        self.driver = G.load_driver(BUNDLE / "outercatalog_driver.py")
        self.driver.enable_subreaper()
        self.git_program = str(Path(shutil.which("git") or "").resolve(strict=True))
        need(Path(self.git_program).is_file(), "GIT_PROGRAM")
        self.phase_number = 0
        self.control_raw = read(BUNDLE / "Root-controls.json", LIMITS["root_control_bytes"])
        expected = parsed(os.environ["P196_INTEGRATION_CONTROL_PIN"].encode("ascii"))
        need(pin(self.control_raw) == complete_pin(expected), "GENUINE_CONTROL_PIN")
        self.control = parsed(self.control_raw)
        self.event = current_scope(self.control, os.environ,
                                  parsed(read(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576)),
                                  dt.datetime.now(dt.timezone.utc))
        remaining_authority = (utc(self.control["authority"]["expires_at"]) - dt.datetime.now(dt.timezone.utc)).total_seconds()
        need(remaining_authority > 0, "AUTHORITY_REMAINING_TIME")
        self.deadline = min(self.deadline, time.monotonic() + remaining_authority)
        self.bundle_files = bundle_check(self.control)
        boot = parsed(read(Path(a.bootstrap), LIMITS["metadata_file_bytes"]))
        need(boot.get("controls") == pin(self.control_raw) and boot.get("complete") is True
             and boot.get("controller_source") == self.control["controller_source"]
             and boot.get("files") == self.bundle_files
             and boot.get("current_commit", {}).get("sha") == self.event["controller"]
             and [p["sha"] for p in boot["current_commit"]["parents"]] ==
                 [self.control["authority"]["main_before"]["commit"]]
             and boot.get("before_commit", {}).get("sha") == self.control["authority"]["main_before"]["commit"]
             and boot["before_commit"]["tree"]["sha"] == self.control["authority"]["main_before"]["tree"],
             "WHOLE_BOOTSTRAP_CONTROLLER_JOIN")
        write(self.inputs / "Root-controls.json", self.control_raw)
        write(self.inputs / "bootstrap.json", encoded(boot))
        self.api = ReadAPI(self.out / "ordinary-Git-reads", self.deadline)
        STATE.update(status="RUNNING", started_at=G.stamp(), controller_event=self.event,
                     controls=pin(self.control_raw), specification=SPEC_PIN,
                     fixed_source_target={"commit": HEAD, "tree": TREE})
        self.save()

    def save(self):
        G.checkpoint(self.out / "execution.json", STATE, LIMITS["metadata_file_bytes"])

    def proc(self, name, argv, cwd=None, seconds=1200, memory=8589934592,
             output_cap=536870912, network=False, env_extra=None, require=True):
        self.phase_number += 1
        need(self.phase_number <= 130, "BOUNDED_COMMAND_COUNT")
        label = "%02d-%s" % (self.phase_number, name)
        limits = dict(G.LIMITS)
        limits.update(wall_seconds=min(seconds, LIMITS["phase_seconds"]), object_bytes=output_cap)
        folder = self.phases
        env = clean_environment(cwd or self.repo, self.out, network)
        if env_extra:
            need(set(env_extra) <= {"GIT_INDEX_FILE", "GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL",
                                   "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL",
                                   "GIT_AUTHOR_DATE", "GIT_COMMITTER_DATE"}, "FINITE_PROCESS_ENVIRONMENT")
            env.update(env_extra)
        phase = self.driver.run_process(label, argv, Path(cwd or self.repo), env, folder, limits,
                                        min(os.sched_getaffinity(0)), self.deadline)
        STATE["phases"].append(phase); self.save()
        passed = phase_custody(phase, folder, label)
        if require:
            need(passed, "REQUIRED_PROCESS_FAILED:" + label)
        return phase, read(folder / (label + ".stdout"), LIMITS["phase_stream_bytes"])

    def git(self, name, args, repo=None, require=True, network=False, env_extra=None, seconds=120):
        base = [self.git_program, "-c", "core.hooksPath=/dev/null", "-c", "credential.helper=",
                "-c", "http.followRedirects=false", "-c", "pack.threads=1", "-c", "pack.window=0",
                "-c", "pack.depth=0", "-c", "protocol.ext.allow=never"]
        return self.proc(name, base + args, cwd=repo, require=require, network=network,
                         env_extra=env_extra, seconds=seconds, output_cap=LIMITS["pack_bytes"])

    def blob(self, name, expected):
        safe_relative(name)
        return self.api.blob(expected, self.inputs / name)

    def required_objects(self):
        remote = "https://github.com/" + SPEC["repository"] + ".git"
        profile = parsed(read(BUNDLE / "profiles" / "combined.json", 1048576))
        requested = [("target", {"commit": HEAD, "tree": TREE}),
                     ("source-base", SPEC["source_base"]), ("baseline", SPEC["baseline"])]
        requested.extend(("stage-%02d" % i, {"commit": row["after_commit"], "tree": row["after_tree"]})
                         for i, row in enumerate(profile["stages"]))
        requested.extend(("metadata-stage-%02d" % i, row)
                         for i, row in enumerate(SPEC["metadata"]["stage_targets"]))
        selected, seen = [], {}
        for name, expected in requested:
            if expected["commit"] in seen:
                need(seen[expected["commit"]] == expected["tree"], "REPEATED_COMMIT_EXACT_TREE")
                continue
            seen[expected["commit"]] = expected["tree"]
            selected.append((name, expected))
        need(len(selected) <= LIMITS["required_commits"], "FINITE_REQUIRED_COMMIT_DOMAIN")
        target_objects=set()
        for name, expected in selected:
            phase, _ = self.git("probe-" + name, ["cat-file", "-e", expected["commit"] + "^{commit}"],
                                require=False)
            if phase["status"] != "PASS":
                self.git("fetch-" + name, ["fetch", "--no-tags", "--no-recurse-submodules", "--depth=1"] +
                         hydration_filter(name) + [remote, expected["commit"]], network=True, seconds=1200)
            _, commit_raw = self.git("object-" + name, ["cat-file", "commit", expected["commit"]])
            need(hashlib.sha1(b"commit " + str(len(commit_raw)).encode("ascii") + b"\0" + commit_raw).hexdigest()
                 == expected["commit"], "REQUIRED_COMMIT_OBJECT_HASH")
            lines = commit_raw.split(b"\n\n", 1)[0].decode("utf-8").splitlines()
            roots = [s[5:] for s in lines if s.startswith("tree ")]
            need(roots == [expected["tree"]], "REQUIRED_COMMIT_ROOT")
            verify_baseline(expected["commit"], roots[0], expected)
            _, raw = self.git("complete-tree-" + name, ["ls-tree", "-r", "-z", "--full-tree", expected["tree"]],
                              seconds=300)
            need(raw.endswith(b"\0") and len(raw) <= 33554432, "COMPLETE_REQUIRED_TREE")
            write(self.out / (name + "-commit.raw"), commit_raw)
            write(self.out / (name + "-tree.raw"), raw)
            leaves = []
            for record in raw.split(b"\0"):
                if not record:
                    continue
                prefix, path = record.split(b"\t", 1)
                mode, kind, object_id = prefix.decode("ascii").split()
                need(kind == "blob" and mode in ("100644", "100755", "120000")
                     and re.fullmatch("[0-9a-f]{40}", object_id), "REQUIRED_BASELINE_OBJECT_DOMAIN")
                leaves.append(object_id)
            unique = sorted(set(leaves))
            if name=="target": target_objects=set(unique)
            hydration_domain(name,unique,target_objects)
            request = self.private / (name + "-object-list.txt")
            write(request, ("\n".join(unique) + "\n").encode("ascii"), LIMITS["metadata_file_bytes"])
            _, checked = self.proc("readable-blobs-" + name, [PYTHON, "-I", "-B",
                str(BUNDLE / "integration_controller.py"), "--mode", "git-input", "--git-kind", "check",
                "--repo", str(self.repo), "--input", str(request)], seconds=300)
            checked_rows = [line.split() for line in checked.decode("ascii").splitlines()]
            need(len(checked_rows) == len(unique) and
                 all(len(row) == 3 and row[0] == sha and row[1] == "blob" and row[2].isdigit()
                     for sha, row in zip(unique, checked_rows)), "ALL_REQUIRED_BASELINE_BLOBS_PRESENT")
            write(self.out / (name + "-blob-custody.json"), encoded({
                "commit": expected["commit"], "tree": expected["tree"], "paths": len(leaves),
                "unique_blobs": len(unique), "complete_batch": pin(checked),
                "scope": "Local Git object availability; whole baseline bytes are checked by the unchanged integration and gates."}))
        _, head = self.git("fixed-head", ["rev-parse", "--verify", "HEAD"])
        _, root = self.git("fixed-root", ["rev-parse", "HEAD^{tree}"])
        _, status = self.git("fixed-clean", ["status", "--porcelain=v1", "-z", "--untracked-files=normal"])
        need(head.strip().decode("ascii") == HEAD and root.strip().decode("ascii") == TREE and not status,
             "EXACT_CLEAN_INPUT_CHECKOUT")

    def restore_data(self):
        STATE["current_operation"] = "restore-genuine-recovery-custody-input"; self.save()
        c = self.control
        self.blob("input-binding.json", c["input_binding"])
        self.blob("Root-input-DATA.json", c["input_DATA_adoption"])
        self.blob("ownership.json", c["authority"]["ownership_at_issue"]["receipt"])
        binding = parsed(read(self.inputs / "input-binding.json", 1048576))
        adoption = parsed(read(self.inputs / "Root-input-DATA.json", 4194304))
        files = successful_input_scope(c, binding, adoption)
        transport = transport_scope(c["input_transport"])
        recovery_DATA = recovery_data_scope(c, adoption, files)
        for name, key in (("recovery-terminal.json", "current_terminal"),
                          ("recovery-publication.json", "current_publication")):
            self.blob(name, adoption["recovery"][key])
        terminal = parsed(read(self.inputs / "recovery-terminal.json", LIMITS["metadata_file_bytes"]))
        publication = parsed(read(self.inputs / "recovery-publication.json", LIMITS["metadata_file_bytes"]))
        publication_evidence = recovery_publication_scope(adoption, transport, terminal, publication)
        remote = "https://github.com/" + SPEC["repository"] + ".git"
        _, advertised = self.git("input-custody-advertised",
            ["ls-remote", "--heads", remote, transport["ref"]], network=True)
        need(advertised == (transport["commit"] + "\t" + transport["ref"] + "\n").encode("ascii"),
             "EXACT_INPUT_CUSTODY_REF")
        self.git("input-custody-fetch", ["fetch", "--no-tags", "--no-recurse-submodules",
                 "--depth=2", remote, transport["commit"]], network=True, seconds=1200)
        _, commit_raw = self.git("input-custody-commit", ["cat-file", "commit", transport["commit"]])
        _, catalog_raw = self.git("input-custody-catalog",
            ["cat-file", "blob", transport["catalog"]["git_blob"]])
        need(pin(catalog_raw) == transport["catalog"], "WHOLE_SOURCE_CATALOG")
        catalog = parsed(catalog_raw)
        need(catalog.get("candidate") is None, "NO_FABRICATED_SOURCE_CANDIDATE")
        verify_commit(commit_raw, transport["commit"], transport["tree"],
                      transport["publication_parent"]["commit"])
        _, tree_raw = self.git("input-custody-tree",
            ["ls-tree", "-r", "-l", "-z", "--full-tree", transport["tree"]], seconds=300)
        selected = selected_custody_files(catalog, transport, files, custody_tree_rows(tree_raw))
        selection = {"transport": transport, "files": files, "Root_DATA": c["input_DATA_adoption"],
                     "input_binding": c["input_binding"], "selected": selected,
                     "recovery_DATA": recovery_DATA}
        selection_raw = encoded(selection)
        write(self.inputs / "input-custody-commit.raw", commit_raw)
        write(self.inputs / "input-catalog.json", catalog_raw)
        write(self.inputs / "input-typed-tree.raw", tree_raw, 33554432)
        write(self.inputs / "input-selection.json", selection_raw)
        self.proc("restore-successful-input", [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
            "--mode", "restore-input", "--repo", str(self.repo),
            "--input", str(self.inputs / "input-selection.json"),
            "--selection-sha256", pin(selection_raw)["sha256"],
            "--catalog", str(self.inputs / "input-catalog.json"),
            "--index", str(self.inputs / "input-typed-tree.raw"),
            "--out", str(self.out / "original-input")], seconds=900, memory=1073741824)
        for name, expected in files.items():
            need(file_pin(self.out / "original-input" / "export" / name, LIMITS["member_bytes"]) == expected,
                 "COMPLETE_RESTORED_ORIGINAL_INPUT:" + name)
        restoration = parsed(read(self.out / "original-input" / "restoration.json",
                                   LIMITS["metadata_file_bytes"]))
        need(restoration.get("complete") is True and restoration.get("cleanup", {}).get("complete") is True
             and restoration.get("original_validation", {}).get("complete") is True
             and restoration["original_validation"].get("original_wrapper_outcome") == "FAILED"
             and restoration.get("source_candidate") is None,
             "SOURCE_INPUT_RESTORATION_COMPLETE")
        STATE["input_custody"] = {"transport": transport, "binding": c["input_binding"],
            "Root_DATA": c["input_DATA_adoption"], "eight_original_files": files, "actual_recovery_publication": publication_evidence,
            "restoration": file_pin(self.out / "original-input" / "restoration.json",
                                    LIMITS["metadata_file_bytes"]), "original_requests": 0}
        self.save()
        return binding

    def owned_cases(self):
        for name in ("wrapper", "append", "metadata"):
            self.proc("cases-" + name, [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
                "--mode", "cases", "--suite", name, "--out", str(self.out / (name + "-cases.json"))],
                cwd=BUNDLE, seconds=300, memory=8589934592)
            result = parsed(read(self.out / (name + "-cases.json"), 1048576))
            need(result.get("complete") is True and result.get("successful") is True
                 and result.get("count") == (SPEC["metadata"]["case_count"] if name == "metadata" else SPEC["append_case_count"] if name == "append" else SPEC["wrapper_case_count"]) and result.get("failures") == result.get("errors") == result.get("skips") == 0,
                 "EXACT_SELECTED_ACTUAL_OWNED_CASES")
        bundle_check(self.control)

    def integrate(self):
        STATE["current_operation"] = "reviewed-combined-table-append"; self.save()
        phase, _ = self.proc("accepted-ledger-append", [PYTHON, "-I", "-B",
            str(BUNDLE / "integration_controller.py"), "--mode", "append",
            "--diagnostic", str(self.out / "append-observer.json"),
            "--repo", str(self.repo), "--inputs", str(BUNDLE),
            "--table", str(BUNDLE / "tables" / "combined.json"),
            "--profile", str(BUNDLE / "profiles" / "combined.json"),
            "--profile-sha256", SPEC["profile"]["sha256"],
            "--binding", str(self.inputs / "input-binding.json"),
            "--binding-sha256", self.control["input_binding"]["sha256"],
            "--input-adoption", str(self.inputs / "Root-input-DATA.json"),
            "--data", str(self.out / "original-input" / "export"), "--out", str(self.out / "append")],
            seconds=900, memory=4294967296, output_cap=201326592, require=False)
        if phase["status"] != "PASS":
            STATE["append_failure"] = append_failure_details(self.out / "append")
            STATE["failed_append_phase"] = phase
            observer = self.out / "append-observer.json"
            if observer.is_file():
                STATE["append_observer"] = {"identity": file_pin(observer, 65536),
                                            "complete_record": parsed(read(observer, 65536))}
            self.save()
            print("P196_APPEND_STAGE_FAILURE " + encoded({
                "phase": phase["label"], "true_exit": phase["exit_code"],
                "append_failure": STATE["append_failure"], "observer": STATE.get("append_observer"),
                "table": SPEC["table"], "profile": SPEC["profile"],
                "integration_acceptance": None, "native_acceptance": None}).decode("ascii").strip(), flush=True)
            need(False, "REVIEWED_APPEND_PROCESS_FAILED:" + phase["label"])
        terminal = parsed(read(self.out / "append" / "terminal.json", 1048576))
        need(terminal.get("schema") == "p196.ledger-append.terminal.v1"
             and terminal.get("status") == "SUCCESS" and terminal.get("genuine_input_authenticated") is True
             and terminal.get("native_commands") == 0 and terminal.get("refs_changed") is False,
             "ACTUAL_COMPLETE_APPEND")
        expected_names = set(SPEC["output_files"]) - {"terminal.json"}
        need(set(terminal["outputs"]) == expected_names, "EXACT_APPEND_OUTPUT_DOMAIN")
        for name, expected in terminal["outputs"].items():
            need(file_pin(self.out / "append" / name, LIMITS["member_bytes"]) == expected,
                 "COMPLETE_APPEND_OUTPUT:" + name)
        need({p.name for p in (self.out / "append").iterdir()} == set(SPEC["output_files"]),
             "NO_EXTRA_APPEND_OUTPUT")
        report = parsed(read(self.out / "append" / "append-report.json", LIMITS["metadata_file_bytes"]))
        need(report.get("whole_manifest_inverse") is True and report.get("whole_old_bytes_preserved") is True
             and report.get("repository_mutated") is False and report.get("git_objects_created") is False
             and report.get("refs_changed") is False and report.get("historical_approval_records") == 227
             and report.get("native_commands") == 0 and report.get("actual_candidate") is None
             and report.get("helper") == SPEC["bundle_files"]["append_accepted_ledger.py"]
             and report.get("profile") == SPEC["profile"] and report.get("table") == SPEC["table"]
             and report.get("source_target") == {"commit": HEAD, "tree": TREE},
             "EXACT_APPEND_INVERSE_AND_LITERAL_APPROVALS")
        need(report["unchanged_preservation_receipt"] == SPEC["bundle_files"]["preservation_changes.json"],
             "WHOLE227_APPROVAL_RECEIPT")
        need(file_pin(self.out / "append" / "input.manifest.json", LIMITS["member_bytes"]) ==
             self.control["current_successful_input"], "ORIGINAL_EIGHT_FILE_INPUT_RETAINED")
        plan = parsed(read(self.out / "append" / "candidate-plan.json", LIMITS["metadata_file_bytes"]))
        STATE["append_export"] = {"terminal": file_pin(self.out / "append" / "terminal.json", 1048576),
            "report": file_pin(self.out / "append" / "append-report.json", LIMITS["metadata_file_bytes"]),
            "source_process": phase, "complete_original_outputs": {name: file_pin(self.out / "append" / name, LIMITS["member_bytes"])
                                          for name in SPEC["output_files"]}, "actual_append_complete": True}
        self.save()
        return plan, report

    def metadata_owner_inputs(self):
        STATE["current_operation"]="authenticate-exact-metadata-registration";self.save()
        for name,key in (("metadata-owner-binding.json","metadata_owner_binding"),
                         ("metadata-owner-report.json","metadata_owner_report"),
                         ("Root-metadata-registration.json","metadata_owner_admission")):
            self.blob(name,self.control[key])
        binding=parsed(read(self.inputs/"metadata-owner-binding.json",1048576))
        need(binding.get("schema")=="p196.exact-metadata-registration-binding.v1"
             and binding.get("status")=="ROOT_SELECTED_EXACT_UNDECLARED_REGISTRATION"
             and binding.get("selection")==SPEC["metadata"]["selection"]
             and binding.get("owner_report")==self.control["metadata_owner_report"]
             and binding.get("registration_admission")==self.control["metadata_owner_admission"]
             and binding.get("original_DATA")==self.control["input_DATA_adoption"]
             and binding.get("input_ledger")==self.control["current_successful_input"]
             and binding.get("registration_constructor")==SPEC["bundle_files"]["register_exact_metadata.py"]
             and binding.get("original_owner_category")=="undeclared"
             and binding.get("original_owner_established") is False
             and binding.get("execution_authority") is None,
             "COMPLETE_REGISTRATION_BINDING_JOIN")
        STATE["metadata_owner_input"]={"binding":self.control["metadata_owner_binding"],
            "report":self.control["metadata_owner_report"],"Root_admission":self.control["metadata_owner_admission"],
            "owner_classification_inferred":False,"original_owner_category":"undeclared",
            "original_owner_established":False}
        self.save()

    def compose_metadata(self):
        STATE["current_operation"]="four-exact-metadata-owner-transitions";self.save()
        append_phase=STATE["append_export"]["source_process"]
        append_result=self.phases/(append_phase["label"]+".result.json")
        need(phase_custody(append_phase,self.phases,append_phase["label"]),"COMPLETE_ACTUAL_APPEND_BEFORE_METADATA")
        phase,_=self.proc("exact-metadata-composition",[PYTHON,"-I","-B",
            str(BUNDLE/"compose_metadata_owners.py"),
            "--inputs",str(BUNDLE),"--repo",str(self.repo),"--out",str(self.out/"metadata"),
            "--selection",str(BUNDLE/"metadata-selection.json"),
            "--selection-sha256",SPEC["metadata"]["selection"]["sha256"],
            "--append-output",str(self.out/"append"),"--append-phase",str(append_result),
            "--append-phase-sha256",file_pin(append_result,1048576)["sha256"],
            "--input-adoption",str(self.inputs/"Root-input-DATA.json"),
            "--owner-binding",str(self.inputs/"metadata-owner-binding.json"),
            "--owner-binding-sha256",self.control["metadata_owner_binding"]["sha256"],
            "--owner-report",str(self.inputs/"metadata-owner-report.json"),
            "--owner-admission",str(self.inputs/"Root-metadata-registration.json")],
            seconds=900,memory=4294967296,output_cap=201326592,require=False)
        if phase["status"]!="PASS":
            failure=self.out/"metadata"/"failure.json"
            STATE["metadata_failure"]={"phase":phase,"complete_failure":
                parsed(read(failure,1048576)) if failure.is_file() else None,
                "candidate":None,"native_acceptance":None}
            self.save()
            print("P196_METADATA_STAGE_FAILURE "+encoded(STATE["metadata_failure"]).decode("ascii").strip(),flush=True)
            need(False,"REVIEWED_METADATA_PROCESS_FAILED:"+phase["label"])
        terminal=parsed(read(self.out/"metadata"/"terminal.json",1048576))
        names=set(SPEC["metadata"]["output_files"])
        need(terminal.get("schema")=="p196.exact-metadata-owner.terminal.v1"
             and terminal.get("status")=="SUCCESS" and terminal.get("genuine_registration_authenticated") is True
             and terminal.get("original_owner_category")=="undeclared"
             and terminal.get("original_owner_established") is False
             and terminal.get("same_job_append_authenticated") is True
             and terminal.get("repository_mutated") is False and terminal.get("git_objects_created") is False
             and terminal.get("refs_changed") is False and terminal.get("native_commands")==0,
             "ACTUAL_COMPLETE_METADATA_COMPOSITION")
        need(set(terminal.get("outputs",{}))==names-{"terminal.json"}
             and {p.name for p in (self.out/"metadata").iterdir()}==names,
             "EXACT_EIGHT_METADATA_OUTPUTS")
        for name,expected in terminal["outputs"].items():
            need(file_pin(self.out/"metadata"/name,LIMITS["member_bytes"])==expected,
                 "COMPLETE_METADATA_OUTPUT:"+name)
        need(file_pin(self.out/"metadata"/"input.manifest.json",LIMITS["member_bytes"])==
             file_pin(self.out/"append"/"appended.manifest.json",LIMITS["member_bytes"]),
             "SAME_JOB_A_OUTPUT_IS_METADATA_INPUT")
        report=parsed(read(self.out/"metadata"/"metadata-report.json",LIMITS["metadata_file_bytes"]))
        need(report.get("schema")=="p196.exact-metadata-owner.report.v1"
             and report.get("status")=="EXACT_FOUR_METADATA_EXPORT_ONLY"
             and report.get("helper")==SPEC["bundle_files"]["compose_metadata_owners.py"]
             and report.get("selection")==SPEC["metadata"]["selection"]
             and report.get("source_base")=={"commit":HEAD,"tree":TREE}
             and report.get("source_target")==SPEC["metadata"]["source_target"]
             and report.get("whole_manifest_inverse") is True
             and report.get("metadata_stages")==4 and report.get("whole_body_pairs")==4
             and report.get("unique_metadata_paths")==2 and report.get("owner_registration_stages")==1
             and report.get("registration_physical_delta")=={"added":0,"modified":0,"deleted":0}
             and report.get("historical_approval_records")==227
             and report.get("unchanged_preservation_receipt")==SPEC["bundle_files"]["preservation_changes.json"]
             and report.get("repository_mutated") is False and report.get("git_objects_created") is False
             and report.get("refs_changed") is False and report.get("native_commands")==0
             and report.get("actual_candidate") is None and report.get("native_acceptance") is None,
             "EXACT_METADATA_INVERSE_AND_LITERAL_APPROVALS")
        need(report["context"]["same_job_append"]["phase"]["identity"]==file_pin(append_result,1048576)
             and report["context"]["owner_registration"]["registration_admission"]==self.control["metadata_owner_admission"],
             "ACTUAL_APPEND_AND_GENUINE_REGISTRATION_JOIN")
        STATE["metadata_export"]={"terminal":file_pin(self.out/"metadata"/"terminal.json",1048576),
            "report":file_pin(self.out/"metadata"/"metadata-report.json",LIMITS["metadata_file_bytes"]),
            "complete_outputs":{name:file_pin(self.out/"metadata"/name,LIMITS["member_bytes"]) for name in names},
            "source_process":phase,"actual_metadata_complete":True}
        self.save()
        return parsed(read(self.out/"metadata"/"candidate-plan.json",LIMITS["metadata_file_bytes"])),report

    def hydrate_isolated_metadata_target(self,clone):
        selected=SPEC["metadata"]["source_target"]
        remote="https://github.com/"+SPEC["repository"]+".git"
        self.git("isolated-metadata-hydrate",
            ["fetch","--no-tags","--no-recurse-submodules","--no-write-fetch-head","--depth=1","--filter=blob:limit=131072",
             remote,selected["commit"]],repo=clone,network=True,seconds=1200)
        _,commit_raw=self.git("isolated-metadata-object",["cat-file","commit",selected["commit"]],repo=clone)
        need(commit_raw==read(self.out/"metadata-stage-03-commit.raw",1048576)
             and hashlib.sha1(b"commit "+str(len(commit_raw)).encode("ascii")+b"\0"+commit_raw).hexdigest()==selected["commit"],
             "ISOLATED_METADATA_COMMIT_IDENTITY")
        header=commit_raw.split(b"\n\n",1)[0].decode("utf-8").splitlines()
        need([s[5:] for s in header if s.startswith("tree ")]==[selected["tree"]]
             and [s[7:] for s in header if s.startswith("parent ")]==SPEC["metadata"]["final_ordered_parents"],
             "ISOLATED_METADATA_TREE_AND_PARENTS")
        _,tree_raw=self.git("isolated-metadata-complete-tree",
            ["ls-tree","-r","-z","--full-tree",selected["tree"]],repo=clone,seconds=300)
        need(tree_raw==read(self.out/"metadata-stage-03-tree.raw",33554432),"ISOLATED_WHOLE_METADATA_TREE")
        expected=parsed(read(self.out/"metadata-stage-03-blob-custody.json",1048576))
        need(expected["commit"]==selected["commit"] and expected["tree"]==selected["tree"],
             "ISOLATED_METADATA_CUSTODY_JOIN")
        _,checked=self.proc("isolated-metadata-readable-blobs",[PYTHON,"-I","-B",
            str(BUNDLE/"integration_controller.py"),"--mode","git-input","--git-kind","check",
            "--repo",str(clone),"--input",str(self.private/"metadata-stage-03-object-list.txt")],
            seconds=300,output_cap=33554432)
        need(pin(checked)==expected["complete_batch"],"ISOLATED_ALL_METADATA_TARGET_BLOBS_PRESENT")
        write(self.out/"isolated-metadata-custody.json",encoded({
            "source_target":selected,"ordered_parents":SPEC["metadata"]["final_ordered_parents"],
            "commit_object":pin(commit_raw),"complete_tree":pin(tree_raw),"complete_blob_batch":pin(checked),
            "all_required_objects_present":True,"source_checkout_mutated":False,"native_acceptance":None}))

    def hydrate_isolated_baseline(self, clone):
        baseline = SPEC["baseline"]
        remote = "https://github.com/" + SPEC["repository"] + ".git"
        fetch_phase, _ = self.git("isolated-baseline-hydrate",
            ["fetch", "--no-tags", "--no-recurse-submodules", "--no-write-fetch-head", "--depth=1",
             remote, baseline["commit"]], repo=clone, network=True, seconds=1200)
        _, commit_raw = self.git("isolated-baseline-object",
            ["cat-file", "commit", baseline["commit"]], repo=clone)
        source_commit = read(self.out / "baseline-commit.raw", 1048576)
        need(commit_raw == source_commit and
             hashlib.sha1(b"commit " + str(len(commit_raw)).encode("ascii") + b"\0" + commit_raw).hexdigest()
             == baseline["commit"], "ISOLATED_BASELINE_COMMIT_IDENTITY")
        roots = [line[5:] for line in commit_raw.split(b"\n\n", 1)[0].decode("utf-8").splitlines()
                 if line.startswith("tree ")]
        need(roots == [baseline["tree"]], "ISOLATED_BASELINE_ROOT")
        _, tree_raw = self.git("isolated-baseline-complete-tree",
            ["ls-tree", "-r", "-z", "--full-tree", baseline["tree"]], repo=clone, seconds=300)
        need(tree_raw == read(self.out / "baseline-tree.raw", 33554432),
             "ISOLATED_WHOLE_BASELINE_TREE")
        expected = parsed(read(self.out / "baseline-blob-custody.json", 1048576))
        need(expected["commit"] == baseline["commit"] and expected["tree"] == baseline["tree"],
             "ISOLATED_BASELINE_CUSTODY_JOIN")
        _, checked = self.proc("isolated-baseline-readable-blobs", [PYTHON, "-I", "-B",
            str(BUNDLE / "integration_controller.py"), "--mode", "git-input", "--git-kind", "check",
            "--repo", str(clone), "--input", str(self.private / "baseline-object-list.txt")],
            seconds=300, output_cap=33554432)
        need(pin(checked) == expected["complete_batch"], "ISOLATED_ALL_BASELINE_BLOBS_PRESENT")
        record = {"schema": SCHEMA + ".isolated-baseline-custody", "baseline": baseline,
                  "fetch_phase": fetch_phase["label"], "commit_object": pin(commit_raw),
                  "complete_tree": pin(tree_raw), "complete_blob_batch": pin(checked),
                  "source_availability": file_pin(self.out / "baseline-blob-custody.json", 1048576),
                  "unique_blobs": expected["unique_blobs"], "all_required_objects_present": True,
                  "source_checkout_mutated": False, "gate_predicates_changed": False,
                  "native_acceptance": None}
        write(self.out / "isolated-baseline-custody.json", encoded(record))
        STATE["isolated_baseline"] = record
        self.save()

    def candidate(self, plan, report):
        need(plan.get("base_commit") == FINAL_HEAD and plan.get("base_tree") == FINAL_TREE
             and plan.get("ordered_parents") == [FINAL_HEAD] and plan.get("actual_commit") is None
             and plan.get("actual_tree_created") is False, "INERT_EXACT_CANDIDATE_PLAN")
        ledger = self.out / "metadata" / "composed.manifest.json"
        ledger_pin = file_pin(ledger, LIMITS["member_bytes"])
        operation = plan.get("operation")
        need(isinstance(operation, dict) and set(operation) == {"action", "path", "mode", "before", "after"}
             and operation["action"] == "M" and operation["path"] == MANIFEST and operation["mode"] == "100644"
             and operation["after"] == ledger_pin and plan.get("authority") is None
             and plan.get("native_acceptance") is None, "ONE_FINAL_MAP_OPERATION")
        complete_pin(operation["before"], LIMITS["member_bytes"])
        need(0 < ledger_pin["bytes"] <= LIMITS["publication_blob_bytes"], "LEDGER_GIT_BLOB_FIT")
        clone = self.private / "candidate"
        self.git("isolated-clone", ["-c", "protocol.file.allow=always", "clone", "--local", "--no-hardlinks",
                 "--no-checkout", "--", str(self.repo), str(clone)], seconds=1200)
        self.hydrate_isolated_metadata_target(clone)
        self.git("isolated-checkout", ["checkout", "--detach", FINAL_HEAD], repo=clone, seconds=1200)
        self.hydrate_isolated_baseline(clone)
        _, before = self.git("isolated-baseline", ["rev-parse", SPEC["baseline"]["commit"] + "^{tree}"], repo=clone)
        verify_baseline(SPEC["baseline"]["commit"], before.strip().decode("ascii"), SPEC["baseline"])
        target = clone / MANIFEST
        need(target.is_file() and not target.is_symlink(), "MANIFEST_REGULAR_BEFORE")
        need(file_pin(target, LIMITS["member_bytes"]) ==
             operation["before"],
             "EXACT_UNAPPLIED_MAP_IN_CLONE")
        target.unlink()
        with ledger.open("rb") as src, target.open("xb") as dst:
            shutil.copyfileobj(src, dst, 1048576); dst.flush(); os.fsync(dst.fileno())
        target.chmod(0o644)
        need(file_pin(target, LIMITS["member_bytes"]) == ledger_pin, "INSTALLED_COMPLETE_MAP")
        _, blob = self.git("native-large-blob", ["hash-object", "-w", "--no-filters", str(target)], repo=clone, seconds=300)
        need(blob.strip().decode("ascii") == ledger_pin["git_blob"], "NATIVE_LARGE_BLOB_IDENTITY")
        self.git("single-index-entry", ["update-index", "--add", "--cacheinfo", "100644",
                 ledger_pin["git_blob"], MANIFEST], repo=clone)
        _, written = self.git("planned-tree", ["write-tree"], repo=clone)
        tree = written.strip().decode("ascii")
        need(tree == plan["tree"], "EXACT_COMPUTED_CANDIDATE_TREE")
        _, delta = self.git("single-leaf-delta", ["diff-tree", "--no-commit-id", "--name-status",
                 "-r", "-z", FINAL_HEAD, tree], repo=clone)
        unchanged_single_path(delta)
        message = self.private / "candidate-message.txt"
        write(message, ("Compose accepted intake tables and exact metadata owners in the preserved ledger\n\n"
             "Controller source: " + self.control["controller_source"]["git_blob"] + "\n"
             "DATA: " + self.control["input_DATA_adoption"]["git_blob"] + "\n"
             "Only docs/history/physical_migration.json changes. Gates remain separately reported.\n").encode("utf-8"))
        date = self.control["authority"]["issued_at"]
        commit_env = {"GIT_AUTHOR_NAME": "Repository preservation controller",
                      "GIT_AUTHOR_EMAIL": "preservation-controller@users.noreply.github.com",
                      "GIT_COMMITTER_NAME": "Repository preservation controller",
                      "GIT_COMMITTER_EMAIL": "preservation-controller@users.noreply.github.com",
                      "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date}
        _, result = self.git("detached-candidate", ["commit-tree", tree, "-p", FINAL_HEAD, "-F", str(message)],
                             repo=clone, env_extra=commit_env)
        commit = result.strip().decode("ascii")
        need(re.fullmatch("[0-9a-f]{40}", commit), "CANDIDATE_COMMIT_IDENTITY")
        _, commit_raw = self.git("candidate-object", ["cat-file", "commit", commit], repo=clone)
        verify_commit(commit_raw, commit, tree, FINAL_HEAD)
        self.git("candidate-head", ["checkout", "--detach", commit], repo=clone, seconds=1200)
        _, clean = self.git("candidate-clean", ["status", "--porcelain=v1", "-z", "--untracked-files=normal"], repo=clone)
        need(not clean, "CANDIDATE_CLEAN_WORKTREE")
        STATE["candidate"] = {"commit": commit, "tree": tree, "ordered_parents": [FINAL_HEAD],
                              "operation": dict(operation),
                              "ref_updated": False, "source_inverse": True, "native_acceptance": None}
        write(self.out / "candidate-commit.raw", commit_raw)
        write(self.out / "candidate.json", encoded(STATE["candidate"]))
        self.save()
        return clone, commit_env

    def gates_and_inventory(self, clone):
        gates = {}
        for label, path in (("physical-migration", "tools/physical_migration.py"),
                            ("preservation", "tools/audit_preservation.py")):
            phase, _ = self.proc("gate-" + label, [PYTHON, "-B", str(clone / path), "--check"],
                                 cwd=clone, seconds=1200, require=False)
            gates[label] = {"status": phase["status"], "exit_code": phase["exit_code"],
                            "phase": phase["label"], "streams": phase["streams"],
                            "cleanup": phase["cleanup"], "scope": STATE["candidate"]}
        STATE["canonical_gates"] = gates
        _, clean = self.git("gate-worktree-unchanged", ["status", "--porcelain=v1", "-z",
                              "--untracked-files=normal"], repo=clone)
        need(not clean, "CHECK_ONLY_GATES_CHANGED_SOURCE")
        phase, _ = self.git("tracked-index", ["ls-files", "--stage", "-z"], repo=clone, seconds=300)
        index_path = self.phases / (phase["label"] + ".stdout")
        self.proc("tracked-full-sha256", [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
            "--mode", "inventory", "--repo", str(clone), "--index", str(index_path),
            "--out", str(self.out / "tracked-files.jsonl")], cwd=clone, seconds=1200)
        inventory = parsed(read(self.out / "tracked-files.summary.json", 1048576))
        need(inventory.get("complete") is True and inventory.get("index_match_required") is True
             and inventory.get("files") == SPEC["target"]["derived_files"], "ACTUAL_TRACKED_CENSUS")
        STATE["tracked_inventory"] = inventory
        _, typed = self.git("candidate-typed-tree", ["ls-tree", "-r", "-t", "-z", "--full-tree",
                             STATE["candidate"]["tree"]], repo=clone, seconds=300)
        write(self.out / "candidate-typed-tree.raw", typed)
        bundle_check(self.control)
        STATE["status"] = ("EXACT_MAP_AND_CURRENT_TWO_GATES_PASS" if all(v["status"] == "PASS" for v in gates.values())
                           else "EXACT_MAP_EXPORTED_CANONICAL_GATE_FAILURES_RETAINED")
        STATE["full_generation"] = None
        STATE["final_context_acceptance"] = None
        self.save()
        return gates

    def publish(self, clone, commit_env):
        a = self.control["authority"]
        ref = publication_ref(a)
        need(utc(a["issued_at"]) <= dt.datetime.now(dt.timezone.utc) <= utc(a["expires_at"]),
             "PUBLICATION_AUTHORITY_STILL_CURRENT")
        remote = "https://github.com/" + SPEC["repository"] + ".git"
        publication_base = a["publication_base"]
        expected_advertisement = (publication_base["commit"] + "\t" + publication_base["ref"] + "\n").encode("ascii")
        _, advertised = self.git("publication-base-advertised",
            ["ls-remote", "--heads", remote, publication_base["ref"]], repo=clone, network=True)
        need(advertised == expected_advertisement, "EXACT_ADVERTISED_PUBLICATION_BASE")
        self.git("publication-base-fetch", ["fetch", "--no-tags", "--no-recurse-submodules", "--depth=64",
            remote, publication_base["commit"]], repo=clone, network=True, seconds=1200)
        _, base_raw = self.git("publication-base-object", ["cat-file", "commit", publication_base["commit"]], repo=clone)
        need(hashlib.sha1(b"commit " + str(len(base_raw)).encode("ascii") + b"\0" + base_raw).hexdigest()
             == publication_base["commit"], "LOCAL_ADVERTISED_COMMIT_IDENTITY")
        roots = [line[5:] for line in base_raw.split(b"\n\n", 1)[0].decode("utf-8").splitlines()
                 if line.startswith("tree ")]
        need(roots == [publication_base["tree"]], "LOCAL_ADVERTISED_TREE")
        self.git("publication-base-includes-target",
                 ["merge-base", "--is-ancestor", HEAD, publication_base["commit"]], repo=clone)
        write(self.out / "publication-base-commit.raw", base_raw)
        write(self.out / "publication-base.json", encoded({
            "publication_base": publication_base, "advertisement": pin(advertised),
            "target_ancestor": HEAD, "local_commit_verified": True,
            "fixed_depth_64_fetch": True, "additional_fetch_on_failure": False}))
        for phase in STATE["phases"]:
            phase_custody(phase, self.phases, phase["label"])
        bundle_check(self.control)
        files = bounded_files(self.out)
        custody = self.private / "custody-tree"; custody.mkdir(mode=0o700)
        catalog = []
        for number, row in enumerate(files):
            src = self.out / row["path"]
            zipped = self.private / ("custody-%04d.gz" % number)
            with src.open("rb") as stream, zipped.open("xb") as raw_destination:
                with gzip.GzipFile(filename="", mode="wb", fileobj=raw_destination, mtime=0, compresslevel=6) as dest:
                    shutil.copyfileobj(stream, dest, 65536)
            compressed_pin = file_pin(zipped, LIMITS["report_file_bytes"])
            need(file_pin(src, LIMITS["report_file_bytes"]) == row["identity"], "EVIDENCE_STABLE_DURING_GZIP")
            digest, git, count = hashlib.sha256(), hashlib.sha1(
                b"blob " + str(row["identity"]["bytes"]).encode("ascii") + b"\0"), 0
            with gzip.open(zipped, "rb") as inverse:
                while True:
                    block = inverse.read(65536)
                    if not block:
                        break
                    count += len(block); need(count <= row["identity"]["bytes"], "EVIDENCE_GZIP_INVERSE_CAP")
                    digest.update(block); git.update(block)
            need({"bytes": count, "sha256": digest.hexdigest(), "git_blob": git.hexdigest()} == row["identity"],
                 "WHOLE_EVIDENCE_GZIP_INVERSE")
            parts, offset = [], 0
            with zipped.open("rb") as source:
                while True:
                    block = source.read(LIMITS["publication_chunk_bytes"])
                    if not block:
                        break
                    name = "files/%04d/%04d.gzpart" % (number, len(parts))
                    write(custody / name, block, LIMITS["publication_chunk_bytes"])
                    parts.append({"path": name, "offset": offset, "identity": pin(block)})
                    offset += len(block)
            need(offset == compressed_pin["bytes"], "COMPLETE_CUSTODY_PARTS")
            catalog.append({"path": row["path"], "identity": row["identity"],
                            "compression": "gzip", "compressed_identity": compressed_pin,
                            "parts": parts, "whole_inverse_verified": True})
        catalog_record = {"schema": SCHEMA + ".Git-custody", "candidate": STATE["candidate"],
                          "source": self.control["controller_source"], "Root_DATA": self.control["input_DATA_adoption"],
                          "files": catalog, "scope": "Complete prepublication evidence; subsequent push receipt is in the run output.",
                          "canonical_gates": STATE["canonical_gates"], "full_generation": None,
                          "native_acceptance": None, "ref_before": None}
        write(custody / "catalog.json", encoded(catalog_record), LIMITS["metadata_file_bytes"])
        listing = []
        for path in sorted(custody.rglob("*")):
            if path.is_file():
                name = str(path.relative_to(custody)); safe_relative(name)
                value = file_pin(path, LIMITS["publication_blob_bytes"])
                listing.append({"path": name, "identity": value, "absolute": str(path)})
        need(0 < len(listing) <= LIMITS["publication_files"], "PUBLICATION_FILE_COUNT")
        new_bytes = sum(row["identity"]["bytes"] for row in listing) + STATE["candidate"]["operation"]["after"]["bytes"]
        need(new_bytes <= LIMITS["publication_new_bytes"], "PUBLICATION_NEW_BYTES")
        paths = self.private / "custody-paths.txt"
        write(paths, "".join(row["absolute"] + "\n" for row in listing).encode("utf-8"), LIMITS["metadata_file_bytes"])
        _, hashed = self.proc("custody-native-blobs", [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
            "--mode", "git-input", "--git-kind", "hash", "--repo", str(clone), "--input", str(paths)],
            cwd=clone, seconds=1200, output_cap=LIMITS["pack_bytes"])
        shas = hashed.decode("ascii").splitlines()
        need(shas == [r["identity"]["git_blob"] for r in listing], "ALL_LOCAL_CUSTODY_BLOB_IDENTITIES")
        index = self.private / "custody.index"
        index_env = {"GIT_INDEX_FILE": str(index)}
        self.git("empty-custody-tree", ["read-tree", "--empty"], repo=clone, env_extra=index_env)
        rows = self.private / "custody-index-input"
        write(rows, b"".join(b"100644 " + row["identity"]["git_blob"].encode("ascii") + b"\t" +
                            row["path"].encode("utf-8") + b"\0" for row in listing), LIMITS["metadata_file_bytes"])
        self.proc("custody-index", [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
            "--mode", "git-input", "--git-kind", "index", "--repo", str(clone),
            "--input", str(rows), "--index", str(index)], cwd=clone, seconds=300)
        _, tree_raw = self.git("custody-tree", ["write-tree"], repo=clone, env_extra=index_env)
        tree = tree_raw.strip().decode("ascii")
        message = self.private / "custody-message.txt"
        write(message, ("Retain complete accepted-ledger append evidence\n\n"
                        "Reviewable candidate: " + STATE["candidate"]["commit"] + "\n"
                        "No final or native acceptance is asserted.\n").encode("utf-8"))
        _, commit_raw = self.git("custody-commit", ["commit-tree", tree, "-p", STATE["candidate"]["commit"],
                                                  "-F", str(message)], repo=clone, env_extra=commit_env)
        commit = commit_raw.strip().decode("ascii")
        _, actual_commit = self.git("custody-object", ["cat-file", "commit", commit], repo=clone)
        verify_commit(actual_commit, commit, tree, STATE["candidate"]["commit"])
        revisions = self.private / "pack-revisions.txt"
        write(revisions, (commit + "\n^" + publication_base["commit"] + "\n").encode("ascii"))
        pack_prefix = self.private / "measured-pack"
        self.proc("measure-native-pack", [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
            "--mode", "git-input", "--git-kind", "pack", "--repo", str(clone),
            "--input", str(revisions), "--out", str(pack_prefix)], cwd=clone, seconds=1200,
            output_cap=LIMITS["pack_bytes"])
        packs = sorted(self.private.glob("measured-pack-*.pack"))
        need(len(packs) == 1, "ONE_MEASURED_PREFLIGHT_PACK")
        pack_pin = file_pin(packs[0], LIMITS["pack_bytes"])
        measured_fit(STATE["candidate"]["operation"]["after"]["bytes"], new_bytes, pack_pin["bytes"])
        self.git("verify-measured-pack", ["verify-pack", str(packs[0].with_suffix(".idx"))],
                 repo=clone, seconds=1200)
        remote = "https://github.com/" + SPEC["repository"] + ".git"
        _, old = self.git("fresh-custody-ref", ["ls-remote", "--heads", remote, ref], repo=clone, network=True)
        need(old == b"", "CUSTODY_REF_ALREADY_EXISTS")
        _, current_base_advertisement = self.git("publication-base-reread",
            ["ls-remote", "--heads", remote, publication_base["ref"]], repo=clone, network=True)
        need(current_base_advertisement == expected_advertisement, "PUBLICATION_BASE_CHANGED_BEFORE_PUSH")
        need(utc(a["issued_at"]) <= dt.datetime.now(dt.timezone.utc) <= utc(a["expires_at"]),
             "AUTHORITY_VALID_IMMEDIATELY_BEFORE_PUSH")
        prepared = {"schema": SCHEMA + ".publication", "status": "ONE_PUSH_RESERVED",
                    "candidate": STATE["candidate"], "custody_commit": commit, "custody_tree": tree,
                    "catalog": file_pin(custody / "catalog.json", LIMITS["metadata_file_bytes"]),
                    "expected_absent_ref": ref, "push_attempts": 1, "ordinary_Git": True,
                    "preflight_pack": pack_pin, "new_blob_payload_bytes": new_bytes,
                    "measured_actual_network_wire_bytes": None, "advertised_local_exclusion": publication_base,
                    "base_advertisement_before_push": pin(current_base_advertisement),
                    "existing_ref_rewrite": False, "main_ref_update": False, "native_acceptance": None}
        write(self.out / "publication.prepared.json", encoded(prepared))
        STATE["publication"] = prepared; self.save()
        # Empty expected-old is a creation-only compare-and-swap. It cannot replace an existing ref.
        phase, _ = self.git("sole-custody-push", ["push", "--porcelain", "--force-with-lease=" + ref + ":",
                              remote, commit + ":" + ref], repo=clone, network=True, seconds=1200, require=False)
        if phase["status"] != "PASS":
            STATE["publication"] = dict(prepared, status="PUSH_FAILED_OR_UNKNOWN_NO_RETRY", push_phase=phase)
            self.save()
            return False
        _, live = self.git("custody-readback", ["ls-remote", "--heads", remote, ref], repo=clone, network=True)
        need(live == (commit + "\t" + ref + "\n").encode("ascii"), "EXACT_CUSTODY_REF_READBACK")
        STATE["publication"] = dict(prepared, status="PUBLISHED_CUSTODY_REF_EXACT_READBACK", push_phase=phase,
                                     exact_ref_readback=pin(live))
        self.save()
        write(self.out / "publication.json", encoded(STATE["publication"]))
        print("P196_APPEND_PUBLICATION " + encoded(STATE["publication"]).decode("ascii").strip(), flush=True)
        return True

def bounded_files(root):
    rows, total = [], 0
    for directory, directories, files in os.walk(root, followlinks=False):
        for name in directories:
            p = Path(directory) / name
            need(p.is_dir() and not p.is_symlink(), "EVIDENCE_DIRECTORY")
        for name in files:
            path = Path(directory) / name
            relative = str(path.relative_to(root)); safe_relative(relative)
            identity = file_pin(path, LIMITS["report_file_bytes"])
            total += identity["bytes"]
            need(total <= LIMITS["report_total_bytes"] and len(rows) < LIMITS["report_files"],
                 "COMPLETE_EVIDENCE_BOUNDS")
            rows.append({"path": relative, "identity": identity})
    return sorted(rows, key=lambda r: r["path"])

def inventory(a):
    repo, out = Path(a.repo).resolve(strict=True), Path(a.out)
    entries = G.index_records(read(Path(a.index), 33554432))
    need(0 < len(entries) <= LIMITS["inventory_rows"], "TRACKED_ROW_CAP")
    _, summary = G.inventory(repo, entries, out, time.monotonic() + 1150, True)
    summary.update(schema=SCHEMA + ".tracked-inventory", identity=file_pin(out, LIMITS["inventory_bytes"]),
                   actual_fresh_census=True, native_binding_prior_row_cap=LIMITS["native_binding_prior_row_cap"],
                   fits_prior_native_row_cap=len(entries) <= LIMITS["native_binding_prior_row_cap"],
                   native_acceptance=None, final_context_acceptance=None)
    write(out.with_suffix(".summary.json"), encoded(summary))
    return 0

def git_input(a):
    repo = Path(a.repo).resolve(strict=True)
    input_path = Path(a.input).resolve(strict=True)
    read(input_path, LIMITS["metadata_file_bytes"])
    program = str(Path(shutil.which("git") or "").resolve(strict=True))
    command = [program, "-c", "core.hooksPath=/dev/null", "-c", "pack.threads=1",
               "-c", "pack.window=0", "-c", "pack.depth=0"]
    env = clean_environment(repo, input_path.parent)
    if a.git_kind == "hash":
        command += ["hash-object", "-w", "--no-filters", "--stdin-paths"]
    elif a.git_kind == "index":
        need(a.index is not None, "OWNED_INDEX_PATH")
        env["GIT_INDEX_FILE"] = str(Path(a.index).absolute())
        command += ["update-index", "-z", "--index-info"]
    elif a.git_kind == "check":
        command += ["cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)"]
    else:
        need(a.git_kind == "pack" and a.out is not None, "MEASURED_PACK_ARGUMENTS")
        prefix = Path(a.out).absolute()
        need(prefix.parent.is_dir() and not prefix.exists(), "FRESH_PACK_PREFIX")
        command += ["pack-objects", "--revs", "--delta-base-offset", str(prefix)]
    with input_path.open("rb") as source:
        process = subprocess.run(command, cwd=repo, env=env, stdin=source,
                                 stdout=sys.stdout, stderr=sys.stderr, close_fds=True, check=False)
    print("P196_GIT_INPUT_EXIT " + encoded({"git_kind": a.git_kind, "exit_code": process.returncode, "native_commands": 0}).decode("ascii").strip(), file=sys.stderr, flush=True)
    return process.returncode

def run(a):
    runtime = Runtime(a)
    runtime.owned_cases()
    runtime.required_objects()
    runtime.restore_data()
    runtime.metadata_owner_inputs()
    runtime.integrate()
    plan, report = runtime.compose_metadata()
    clone, commit_env = runtime.candidate(plan, report)
    gates = runtime.gates_and_inventory(clone)
    exact_context_fields(STATE)
    published = runtime.publish(clone, commit_env)
    bundle_check(runtime.control)
    STATE["finished_at"] = G.stamp()
    runtime.save()
    inventory_rows = bounded_files(runtime.out)
    write(runtime.out / "complete-output-inventory.json", encoded({
        "schema": SCHEMA + ".complete-output-inventory", "files": inventory_rows,
        "self_excluded": "complete-output-inventory.json", "native_acceptance": None}),
        LIMITS["metadata_file_bytes"])
    print("P196_APPEND_TERMINAL " + encoded({
        "status": STATE["status"], "candidate": STATE["candidate"],
        "tracked_inventory": STATE["tracked_inventory"], "canonical_gates": {
            k: {"status": v["status"], "exit_code": v["exit_code"]} for k, v in gates.items()},
        "publication": STATE["publication"]["status"] if STATE["publication"] else None,
        "full_generation": None, "native_acceptance": None,
        "next_required_context": "Complete current generation gates and any separately adopted later intake. No native acceptance is supplied."
    }).decode("ascii").strip(), flush=True)
    return 0 if published and all(v["status"] == "PASS" for v in gates.values()) else 1

def limits(mode):
    cpu = 7200 if mode == "run" else 1200
    for key, value in ((resource.RLIMIT_AS, 8589934592), (resource.RLIMIT_CPU, cpu),
                       (resource.RLIMIT_STACK, 67108864), (resource.RLIMIT_FSIZE, LIMITS["pack_bytes"]),
                       (resource.RLIMIT_NOFILE, 256), (resource.RLIMIT_CORE, 0)):
        soft, hard = resource.getrlimit(key)
        if mode != "run" and key == resource.RLIMIT_FSIZE and hard != resource.RLIM_INFINITY:
            value = min(value, hard)
        need(hard == resource.RLIM_INFINITY or hard >= value, "HOST_LIMIT_TOO_SMALL")
        resource.setrlimit(key, (value, value))
    def expired(signum, frame):
        raise G.Refusal("CONTROLLER_AGGREGATE_DEADLINE")
    signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, LIMITS["aggregate_seconds"] if mode == "run" else 1200)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", required=True,
                        choices=("run", "cases", "restore-input", "append", "inventory", "git-input"))
    for name in ("repo", "out", "private", "bootstrap", "index", "input", "catalog",
                 "selection-sha256", "inputs", "table", "profile", "profile-sha256",
                 "binding", "binding-sha256", "data", "input-adoption", "diagnostic"):
        parser.add_argument("--" + name)
    parser.add_argument("--suite", choices=("wrapper", "append", "metadata"))
    parser.add_argument("--git-kind", choices=("hash", "index", "pack", "check"))
    args = parser.parse_args()
    limits(args.mode)
    try:
        if args.mode == "cases": return cases(args)
        if args.mode == "restore-input": return restore_input(args)
        if args.mode == "append": return append_child(args)
        if args.mode == "inventory": return inventory(args)
        if args.mode == "git-input": return git_input(args)
        return run(args)
    except BaseException as exc:
        STATE.update(status="FAILED", exception_type=type(exc).__name__,
                     failure_code=str(exc) if isinstance(exc, G.Refusal) else "HOST_EXCEPTION",
                     finished_at=G.stamp())
        if args.mode == "run" and args.out and Path(args.out).is_dir():
            try:
                G.checkpoint(Path(args.out) / "execution.json", STATE, LIMITS["metadata_file_bytes"])
                write(Path(args.out) / "failure.json", encoded(STATE), LIMITS["metadata_file_bytes"])
            except BaseException:
                pass
        print("P196_APPEND_FAILURE " + encoded({
            "status": "FAILED", "exception_type": type(exc).__name__,
            "failure_code": STATE["failure_code"], "operation": STATE.get("current_operation"),
            "append_failure": STATE.get("append_failure"), "observer": STATE.get("append_observer"),
            "metadata_failure": STATE.get("metadata_failure"),
            "candidate": STATE.get("candidate"), "publication": STATE.get("publication"),
            "native_acceptance": None
        }).decode("ascii").strip(), file=sys.stderr, flush=True)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

if __name__ == "__main__":
    raise SystemExit(main())
