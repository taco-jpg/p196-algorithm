#!/usr/bin/env python3
"""Fixed post14d integration from already recovered Git carriers. No original or native request."""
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

SCHEMA = "p196.post14d.runtime-integration.v1"
SPEC_PIN = {"bytes":12291,"sha256":"3b3eb67baa8a237c3c071a7e2c895515c2e27dd747be44b4b6dfe190834bf23b","git_blob":"10bf575c79e20c1085db57bf7f56e2db017cffe6"}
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
    need(control.get("mode") == "fixed-map-and-two-gates"
         and control.get("full_generation") is False
         and control.get("later_intake_included") is False
         and control.get("native_commands") == 0, "CURRENT_CONTEXT_ONLY")
    for name in ("controller_source", "root_source_review", "independent_source_review",
                 "root_input_review", "post14d_source_adoption", "recovery_DATA_adoption",
                 "recovery_manifest", "actual_export_binding"):
        complete_pin(control.get(name), LIMITS["metadata_file_bytes"])
    need(control.get("member_inventory") == SPEC["member_inventory"], "MEMBER_INVENTORY_SELECTION")
    need(all(control.get(k) == p for k, p in SPEC["accepted_inputs"].items()), "EXACT_ACCEPTED_DATA_AND_SOURCE")
    a = control.get("authority")
    fields = {"enabled", "scope", "nonce", "issued_at", "expires_at", "activation_limit",
              "event_name", "controller_ref", "main_before", "owner_agent_id", "ownership_at_issue",
              "target", "original_artifact_requests", "original_log_requests", "native_commands",
              "custody_ref", "custody_expected_old", "custody_push_limit", "main_updates",
              "validation_ref_updates", "existing_ref_rewrites", "publication_base"}
    need(isinstance(a, dict) and set(a) == fields, "AUTHORITY_FIELDS")
    need(a["enabled"] is True and a["scope"] == "post14d-map-integration-and-fresh-custody"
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
    return {"controller": sha, "before": before, "run_id": int(environ["GITHUB_RUN_ID"]), "attempt": 1}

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

def zip_name(name):
    safe_relative(name)
    need(name.startswith("ledger-repair-evidence/") or name.startswith("p196-ledger-wire/"), "ORIGINAL_ZIP_ROOT")
    return name

def zip_metadata(info, row):
    zip_name(info.filename)
    need(not info.is_dir() and not row["directory"]
         and info.compress_type in (0, 8) and not info.flag_bits & 1
         and info.filename == row["path"] and info.file_size == row["bytes"]
         and info.compress_size == row["compressed_bytes"] and info.CRC == row["CRC32"]
         and info.flag_bits == row["flags"] and info.header_offset == row["header_offset"]
         and info.external_attr == row["external_attr"]
         and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
         and row["complete_CRC_checked"] is True
         and 0 <= info.file_size <= LIMITS["member_bytes"], "EXACT_REGULAR_MEMBER")
    complete_pin(row["identity"], LIMITS["member_bytes"])

def member_domain(rows, infos):
    need(0 < len(rows) <= LIMITS["zip_members"] and len(infos) == len(rows)
         and len({r["path"] for r in rows}) == len(rows)
         and len({i.filename for i in infos}) == len(infos), "COMPLETE_UNIQUE_MEMBER_DOMAIN")
    return True

def carrier_scope(manifest):
    need(manifest.get("schema") == "p196-ledger-recovery-manifest-v1"
         and manifest.get("complete") is True
         and manifest.get("source", {}).get("run_id") == SPEC["source_artifact"]["run_id"]
         and manifest["source"].get("head") == SPEC["source_artifact"]["head"]
         and manifest["source"].get("artifact_id") == SPEC["source_artifact"]["artifact_id"],
         "EXACT_RECOVERED_ORIGINAL_SOURCE")
    return True

def export_pins(binding):
    need(isinstance(binding, dict) and binding.get("export_outputs") == SPEC["export_outputs"],
         "SIX_EXACT_ORIGINAL_EXPORTS")
    need(binding.get("actual_export_candidate") is None and binding.get("execution_authority") is None,
         "DATA_NOT_EXECUTION_AUTHORITY")
    return binding["export_outputs"]

def extract_original(a):
    out = Path(a.out); out.mkdir(mode=0o700, exist_ok=False)
    original = Path(a.original)
    need(file_pin(original, LIMITS["archive_bytes"]) == SPEC["source_artifact"]["archive"],
         "WHOLE_ORIGINAL_ZIP")
    inv = parsed(read(BUNDLE / "member-inventory.json", LIMITS["metadata_file_bytes"]))
    need(inv.get("complete") is True and inv.get("members_executed") is False
         and inv.get("archive_identity") == SPEC["source_artifact"]["archive"], "EXACT_ORIGINAL_MEMBER_INVENTORY")
    rows = inv["members"]
    need(0 < len(rows) <= LIMITS["zip_members"]
         and len({r["path"] for r in rows}) == len(rows), "COMPLETE_MEMBER_DOMAIN")
    selected = {"ledger-repair-evidence/export/" + n: ("export/" + n, p)
                for n, p in SPEC["export_outputs"].items()}
    selected.update({n: ("original-reports/" + n.split("/", 1)[1], p)
                     for n, p in SPEC["historical_reports"].items()})
    total, observed = 0, []
    with zipfile.ZipFile(original, "r", allowZip64=True) as archive:
        infos = archive.infolist()
        member_domain(rows, infos)
        for info, row in zip(infos, rows):
            zip_metadata(info, row)
            total += info.file_size
            need(total <= LIMITS["total_member_bytes"], "MEMBER_TOTAL_CAP")
            expected = row["identity"]
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(info.file_size).encode("ascii") + b"\0")
            count, crc, destination, target = 0, 0, None, None
            if info.filename in selected:
                relative, wanted = selected[info.filename]
                need(expected == wanted, "SELECTED_MEMBER_PIN")
                target = out / relative; target.parent.mkdir(parents=True, exist_ok=True)
                destination = target.open("xb")
            try:
                with archive.open(info, "r") as member:
                    while True:
                        block = member.read(65536)
                        if not block:
                            break
                        count += len(block); need(count <= info.file_size, "MEMBER_EXPANSION_CAP")
                        sha.update(block); git.update(block); crc = zlib.crc32(block, crc)
                        if destination is not None:
                            destination.write(block)
                got = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
                need(count == info.file_size and got == expected and crc & 0xffffffff == info.CRC,
                     "COMPLETE_MEMBER_CRC_AND_IDENTITY")
            finally:
                if destination is not None:
                    destination.flush(); os.fsync(destination.fileno()); destination.close()
            observed.append({"path": info.filename, "identity": got, "CRC32": crc & 0xffffffff,
                             "retained_file": str(target.relative_to(out)) if target else None})
    need(total == inv["total_uncompressed_bytes"]
         and {p.name for p in (out / "export").iterdir()} == set(SPEC["export_outputs"]), "EXACT_SELECTED_MEMBER_CLOSURE")
    receipt = {"schema": SCHEMA + ".actual-offline-restoration", "status": "PASS",
               "original_zip": SPEC["source_artifact"]["archive"], "inventory": SPEC["member_inventory"],
               "complete_members": observed, "uncompressed_bytes": total, "member_execution": 0,
               "original_requests": 0, "native_commands": 0}
    write(out / "restoration.json", encoded(receipt))
    return 0

def cases(a):
    sys.path.insert(0, str(BUNDLE))
    target = "test_integrate_post14d.py" if a.suite == "post14d" else "test_integration_controller.py"
    module = load_module(BUNDLE / target, "owned_" + a.suite + "_cases")
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    tests = G.flatten_suite(suite)
    expected = SPEC["post14d_case_count"] if a.suite == "post14d" else SPEC["wrapper_case_count"]
    need(len(tests) == expected and len({t.id() for t in tests}) == expected, "EXACT_FIXTURE_COUNT")
    if a.suite == "wrapper":
        need(sorted(t._testMethodName for t in tests) == sorted(SPEC["wrapper_cases"]), "EXACT_WRAPPER_METHODS")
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
        need(self.phase_number <= 120, "BOUNDED_COMMAND_COUNT")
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
        for name, expected in (("target", {"commit": HEAD, "tree": TREE}),
                               ("fixed14d", SPEC["source_base"]), ("baseline", SPEC["baseline"])):
            phase, _ = self.git("probe-" + name, ["cat-file", "-e", expected["commit"] + "^{commit}"],
                                require=False)
            if phase["status"] != "PASS":
                self.git("fetch-" + name, ["fetch", "--no-tags", "--no-recurse-submodules", "--depth=1",
                         remote, expected["commit"]], network=True, seconds=1200)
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
        c = self.control
        for name, field in (("Root-DATA-adoption.json", "recovery_DATA_adoption"),
                            ("recovery-manifest.json", "recovery_manifest"),
                            ("actual-export-binding.json", "actual_export_binding"),
                            ("post14d-source-adoption.json", "post14d_source_adoption")):
            self.blob(name, c[field])
        self.blob("ownership.json", c["authority"]["ownership_at_issue"]["receipt"])
        binding = parsed(read(self.inputs / "actual-export-binding.json", 1048576))
        export_pins(binding)
        need(binding.get("Root_export_DATA_adoption") == c["recovery_DATA_adoption"]
             and binding.get("specification") == SPEC["bundle_files"]["post14d-spec.json"],
             "GENUINE_CURRENT_DATA_BINDING")
        manifest = parsed(read(self.inputs / "recovery-manifest.json", 1048576))
        carrier_scope(manifest)
        rows = [r for r in manifest["chunks"] if r["kind"] == "original-zip"]
        need(0 < len(rows) <= LIMITS["gzip_chunks"], "ORIGINAL_GZIP_CARRIER_DOMAIN")
        chunks = self.inputs / "chunks"; chunks.mkdir(mode=0o700)
        seen = set()
        for row in rows:
            expected = complete_pin(row["text_identity"], LIMITS["chunk_carrier_bytes"])
            need(expected["git_blob"] not in seen, "DISTINCT_CARRIER_IDENTITIES")
            seen.add(expected["git_blob"])
            self.api.blob(expected, chunks / (expected["git_blob"] + ".json"))
        self.proc("restore-original", [PYTHON, "-I", "-B", str(BUNDLE / "restore.py"),
                  "--manifest", str(self.inputs / "recovery-manifest.json"), "--chunks", str(chunks),
                  "--output", str(self.out / "restored"), "--kind", "original-zip"],
                  seconds=900, memory=1073741824)
        self.proc("inspect-original", [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
                  "--mode", "extract", "--original", str(self.out / "restored" / "original.zip"),
                  "--out", str(self.out / "original-data")], seconds=900, memory=1073741824)
        for name, expected in SPEC["export_outputs"].items():
            need(file_pin(self.out / "original-data" / "export" / name, LIMITS["member_bytes"]) == expected,
                 "WHOLE_SELECTED_EXPORT")
        return binding

    def owned_cases(self):
        for name in ("wrapper", "post14d"):
            self.proc("cases-" + name, [PYTHON, "-I", "-B", str(BUNDLE / "integration_controller.py"),
                "--mode", "cases", "--suite", name, "--out", str(self.out / (name + "-cases.json"))],
                cwd=BUNDLE, seconds=300, memory=8589934592)
            result = parsed(read(self.out / (name + "-cases.json"), 1048576))
            need(result.get("complete") is True and result.get("successful") is True
                 and result.get("count") == (SPEC["post14d_case_count"] if name == "post14d" else SPEC["wrapper_case_count"]) and result.get("failures") == result.get("errors") == result.get("skips") == 0,
                 "EXACT_SELECTED_ACTUAL_OWNED_CASES")
        bundle_check(self.control)

    def integrate(self):
        binding = self.control["actual_export_binding"]
        self.proc("post14d-integration", [PYTHON, "-I", "-B", str(BUNDLE / "integrate_post14d.py"),
            "--repo", str(self.repo), "--inputs", str(BUNDLE),
            "--fixed-export", str(self.out / "original-data" / "export"),
            "--binding", str(self.inputs / "actual-export-binding.json"), "--binding-sha256", binding["sha256"],
            "--export-adoption", str(self.inputs / "Root-DATA-adoption.json"),
            "--export-plan", str(BUNDLE / "export-plan.json"),
            "--export-execution", str(BUNDLE / "export-execution.json"), "--out", str(self.out / "integration")],
            seconds=900, memory=4294967296, output_cap=201326592)
        terminal = parsed(read(self.out / "integration" / "terminal.json", 1048576))
        need(terminal.get("status") == "SUCCESS" and terminal.get("actual_export_authenticated") is True,
             "ACTUAL_COMPLETE_INTEGRATION")
        expected_names = {"fixed14d.manifest.json", "integrated.manifest.json", "integration.patches.json",
                          "source-pairs.jsonl", "operation-accounting.json", "candidate-plan.json", "integration-report.json"}
        need(set(terminal["outputs"]) == expected_names, "EXACT_INTEGRATION_OUTPUT_DOMAIN")
        for name, expected in terminal["outputs"].items():
            need(file_pin(self.out / "integration" / name, LIMITS["member_bytes"]) == expected,
                 "COMPLETE_INTEGRATION_OUTPUT")
        need({p.name for p in (self.out / "integration").iterdir()} == expected_names | {"terminal.json"},
             "NO_EXTRA_INTEGRATION_OUTPUT")
        report = parsed(read(self.out / "integration" / "integration-report.json", LIMITS["metadata_file_bytes"]))
        need(report.get("whole_manifest_inverse") is True and report.get("repository_mutated") is False
             and report.get("git_objects_created") is False and report.get("refs_changed") is False
             and report.get("historical_approval_records") == 227 and report.get("native_commands") == 0,
             "REVIEWED_WHOLE_INVERSE_AND_LITERAL_APPROVALS")
        plan = parsed(read(self.out / "integration" / "candidate-plan.json", LIMITS["metadata_file_bytes"]))
        return plan, report

    def candidate(self, plan, report):
        need(plan.get("base_commit") == HEAD and plan.get("base_tree") == TREE
             and plan.get("ordered_parents") == [HEAD] and plan.get("actual_commit") is None
             and plan.get("actual_tree_created") is False, "INERT_EXACT_CANDIDATE_PLAN")
        ledger = self.out / "integration" / "integrated.manifest.json"
        ledger_pin = file_pin(ledger, LIMITS["member_bytes"])
        need(0 < ledger_pin["bytes"] <= LIMITS["publication_blob_bytes"], "LEDGER_GIT_BLOB_FIT")
        clone = self.private / "candidate"
        self.git("isolated-clone", ["-c", "protocol.file.allow=always", "clone", "--local", "--no-hardlinks",
                 "--no-checkout", "--", str(self.repo), str(clone)], seconds=1200)
        self.git("isolated-checkout", ["checkout", "--detach", HEAD], repo=clone, seconds=1200)
        _, before = self.git("isolated-baseline", ["rev-parse", SPEC["baseline"]["commit"] + "^{tree}"], repo=clone)
        verify_baseline(SPEC["baseline"]["commit"], before.strip().decode("ascii"), SPEC["baseline"])
        target = clone / MANIFEST
        need(target.is_file() and not target.is_symlink(), "MANIFEST_REGULAR_BEFORE")
        need(file_pin(target, LIMITS["member_bytes"]) ==
             parsed(read(BUNDLE / "post14d-spec.json", 1048576))["fixed_export"]["manifest_before"],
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
                 "-r", "-z", HEAD, tree], repo=clone)
        unchanged_single_path(delta)
        message = self.private / "candidate-message.txt"
        write(message, ("Integrate reviewed physical ledger from recovered fixed export\n\n"
             "Controller source: " + self.control["controller_source"]["git_blob"] + "\n"
             "DATA: " + self.control["recovery_DATA_adoption"]["git_blob"] + "\n"
             "Only docs/history/physical_migration.json changes. Gates remain separately reported.\n").encode("utf-8"))
        date = self.control["authority"]["issued_at"]
        commit_env = {"GIT_AUTHOR_NAME": "Repository preservation controller",
                      "GIT_AUTHOR_EMAIL": "preservation-controller@users.noreply.github.com",
                      "GIT_COMMITTER_NAME": "Repository preservation controller",
                      "GIT_COMMITTER_EMAIL": "preservation-controller@users.noreply.github.com",
                      "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date}
        _, result = self.git("detached-candidate", ["commit-tree", tree, "-p", HEAD, "-F", str(message)],
                             repo=clone, env_extra=commit_env)
        commit = result.strip().decode("ascii")
        need(re.fullmatch("[0-9a-f]{40}", commit), "CANDIDATE_COMMIT_IDENTITY")
        _, commit_raw = self.git("candidate-object", ["cat-file", "commit", commit], repo=clone)
        verify_commit(commit_raw, commit, tree, HEAD)
        self.git("candidate-head", ["checkout", "--detach", commit], repo=clone, seconds=1200)
        _, clean = self.git("candidate-clean", ["status", "--porcelain=v1", "-z", "--untracked-files=normal"], repo=clone)
        need(not clean, "CANDIDATE_CLEAN_WORKTREE")
        STATE["candidate"] = {"commit": commit, "tree": tree, "ordered_parents": [HEAD],
                              "operation": {"action": "M", "path": MANIFEST, "after": ledger_pin},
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
                          "source": self.control["controller_source"], "Root_DATA": self.control["recovery_DATA_adoption"],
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
        write(message, ("Retain complete post14d integration evidence\n\n"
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
        print("P196_INTEGRATION_PUBLICATION " + encoded(STATE["publication"]).decode("ascii").strip(), flush=True)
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
    plan, report = runtime.integrate()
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
    print("P196_INTEGRATION_TERMINAL " + encoded({
        "status": STATE["status"], "candidate": STATE["candidate"],
        "tracked_inventory": STATE["tracked_inventory"], "canonical_gates": {
            k: {"status": v["status"], "exit_code": v["exit_code"]} for k, v in gates.items()},
        "publication": STATE["publication"]["status"] if STATE["publication"] else None,
        "full_generation": None, "native_acceptance": None,
        "next_required_context": "Later intake plus exact ledger extension and complete generation gates."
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
    parser.add_argument("--mode", required=True, choices=("run", "cases", "extract", "inventory", "git-input"))
    parser.add_argument("--repo"); parser.add_argument("--out"); parser.add_argument("--private")
    parser.add_argument("--bootstrap"); parser.add_argument("--original")
    parser.add_argument("--suite", choices=("wrapper", "post14d")); parser.add_argument("--index")
    parser.add_argument("--input"); parser.add_argument("--git-kind", choices=("hash", "index", "pack", "check"))
    args = parser.parse_args()
    limits(args.mode)
    try:
        if args.mode == "cases": return cases(args)
        if args.mode == "extract": return extract_original(args)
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
        print("P196_INTEGRATION_FAILURE " + encoded({
            "status": "FAILED", "exception_type": type(exc).__name__,
            "failure_code": STATE["failure_code"], "candidate": STATE.get("candidate"),
            "publication": STATE.get("publication"), "native_acceptance": None
        }).decode("ascii").strip(), file=sys.stderr, flush=True)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

if __name__ == "__main__":
    raise SystemExit(main())
