#!/usr/bin/env python3
"""Fixed existing-artifact DATA recovery. No native, provider, or Git operation."""
import ast, base64, hashlib, io, json, os, pathlib, re, resource, select, signal, stat, time, zipfile
import hashlib as hh
import json as jj
import re as rr
import urllib.error, urllib.parse, urllib.request
from urllib.parse import parse_qsl, urlsplit, urlunsplit

REPO = "taco-jpg/p196-algorithm"
BRANCH = "main"
PACKET = "research/checkpoints/direct196-5c8c/b3410-repair03-failure-data05"
WORKFLOW_PATH = ".github/workflows/p196-b3410-repair03-failure-data05.yml"
PREFIX = b"P196_EXISTING_FAILURE_DATA_V1 "
SCOPES = ["b3410-repair03"]
SPECS = {
  "b3410-repair03": {
    "run_id": 52747628366,
    "job_id": 163256265963,
    "attempt": 1,
    "head": "8c76b16defae46141f136b4dd065b2ce36220528",
    "artifact_id": 18239234512,
    "artifact_bytes": 2936231,
    "artifact_sha256": "785048ce6cb38d709cc2e63b759483a6b173733a0f80d0763a63978c1902ef13",
    "regular_files": 22,
    "workflow_path": ".github/workflows/p196-direct196-b3410.yml",
    "runner": {
      "bytes": 128290,
      "sha256": "5e96e0e04ccd796796c68445414e5d3e44a35d745dbc0aa63c7b872c277a5c2b",
      "git_blob_sha1": "a5a7c31caa570c89513a1f3e87fbf79025bf9cc2"
    },
    "workflow": {
      "bytes": 6903,
      "sha256": "898eb6551131f3b228e037a54594059e5783f6b30f273d78dde6ac2d13303e88",
      "git_blob_sha1": "1d050a4de059a794167f9ae114ccc97332ff8b74"
    },
    "source_log_bytes": 2377,
    "source_stage_elapsed_ns": 3451914937
  }
}
MAX_API = 512 * 1024
MAX_MEMBER = 8 * 1024 * 1024
MAX_TOTAL = 16 * 1024 * 1024
MAX_ENTRIES = 32
MAX_WIRE = 16 * 1024 * 1024
MAX_RECORD = 65536
CHUNK = 32768
START_NS = BOOTSTRAP_START_NS
DEADLINE_NS = START_NS + 210 * 10**9
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
SCOPE = os.environ.get("P196_DATA_SCOPE", "")
API = "https://api.github.com/repos/" + REPO
ROOT = pathlib.Path(OUTPUT_ROOT)
HTTP_OBSERVATIONS = []

class RecoveryError(RuntimeError):
    pass

def require(ok, label):
    if not ok:
        raise RecoveryError(label)

def remaining():
    left = (DEADLINE_NS - time.monotonic_ns()) / 10**9
    require(left > 0, "CUMULATIVE_DATA_DEADLINE")
    task = ACTIVATION.get("task")
    require(isinstance(task, dict) and type(task.get("expiresAt")) is int and
            time.time_ns() // 1000000 < task["expiresAt"], "CURRENT_DATA_LEASE")
    return left

def interrupted(_signum, _frame):
    raise RecoveryError("CUMULATIVE_DATA_DEADLINE")

def digest(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def exact_write(name, raw):
    require(name in {"original.zip", "LEAN_VERIFICATION.public.json",
                     "BOOTSTRAP.public.json", "INVENTORY.json", "RECOVERY_STATUS.json"},
            "FIXED_LOCAL_OUTPUT")
    require(len(raw) <= MAX_TOTAL, "LOCAL_OUTPUT_BOUND")
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, allow_nan=False,
                       sort_keys=True, indent=2) + "\n").encode("ascii")

def reject_constant(_value):
    raise RecoveryError("JSON_NONFINITE_NUMBER")

def strict_json(raw):
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=unique, parse_constant=reject_constant)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

HTTP = urllib.request.build_opener(NoRedirect())

def safe_http(error, phase):
    observation = {"phase": phase, "http_status": error.code}
    for key, header in (("rate_limit_remaining", "X-RateLimit-Remaining"),
                        ("rate_limit_reset", "X-RateLimit-Reset")):
        value = error.headers.get(header) if error.headers else None
        if isinstance(value, str) and re.fullmatch(r"[0-9]{1,20}", value):
            observation[key] = value
    for key, header in (("rate_limit_resource", "X-RateLimit-Resource"),
                        ("retry_after", "Retry-After"), ("server_date", "Date")):
        value = error.headers.get(header) if error.headers else None
        if isinstance(value, str) and len(value) <= 128 and re.fullmatch(r"[A-Za-z0-9 ,:+/-]+", value):
            if TOKEN not in value:
                observation[key] = value
    HTTP_OBSERVATIONS.append(observation)

def read_response(response, limit):
    require(response.status == 200, "HTTP_STATUS")
    require(response.headers.get("Content-Encoding") in (None, "", "identity"),
            "NO_HTTP_CONTENT_TRANSFORM")
    raw = bytearray()
    while True:
        remaining()
        part = response.read(min(65536, limit + 1 - len(raw)))
        if not part:
            break
        raw.extend(part)
        require(len(raw) <= limit, "HTTP_BODY_BOUND")
    return bytes(raw)

def get_api(path, spec):
    allowed = {"/actions/runs/" + str(spec["run_id"]),
               "/actions/jobs/" + str(spec["job_id"]),
               "/actions/artifacts/" + str(spec["artifact_id"])}
    require(path in allowed, "EXACT_METADATA_ENDPOINT")
    request = urllib.request.Request(API + path, method="GET", headers={
        "Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-fixed-original-failure-DATA01"})
    try:
        with HTTP.open(request, timeout=min(30, remaining())) as response:
            raw = read_response(response, MAX_API)
    except urllib.error.HTTPError as error:
        safe_http(error, "FIXED_API_METADATA")
        error.close()
        raise RecoveryError("FIXED_METADATA_HTTP_ERROR") from None
    value = strict_json(raw)
    require(isinstance(value, dict), "METADATA_OBJECT")
    return value, digest(raw)

def archive_bytes(spec):
    request = urllib.request.Request(
        API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip", method="GET",
        headers={"Authorization": "Bearer " + TOKEN,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "P196-fixed-original-failure-DATA01"})
    try:
        response = HTTP.open(request, timeout=min(30, remaining()))
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            safe_http(error, "FIXED_ARCHIVE_API")
            error.close()
            raise RecoveryError("FIXED_ARCHIVE_HTTP_ERROR") from None
        location = error.headers.get("Location")
        error.close()
        require(isinstance(location, str) and len(location) <= 32768 and
                not any(character in location for character in "\r\n\0"), "STORAGE_REDIRECT")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.username is None and parsed.password is None and
                parsed.port in (None, 443) and isinstance(parsed.hostname, str) and
                parsed.hostname.endswith(".blob.core.windows.net") and
                parsed.path.startswith("/") and parsed.fragment == "", "STORAGE_ORIGIN")
        # No API token is forwarded. This opener also rejects a second redirect.
        storage_request = urllib.request.Request(location, method="GET", headers={
            "User-Agent": "P196-fixed-original-failure-DATA01"})
        try:
            response = HTTP.open(storage_request, timeout=min(40, remaining()))
        except urllib.error.HTTPError as error:
            safe_http(error, "FIXED_ARCHIVE_STORAGE")
            error.close()
            raise RecoveryError("FIXED_STORAGE_HTTP_ERROR") from None
    with response:
        raw = read_response(response, spec["artifact_bytes"])
    require(len(raw) == spec["artifact_bytes"] and
            hashlib.sha256(raw).hexdigest() == spec["artifact_sha256"], "EXACT_ORIGINAL_ZIP")
    return raw

def read_zip(raw, spec):
    members, inventory, seen, total = {}, [], set(), 0
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos = archive.infolist()
        require(1 <= len(infos) <= MAX_ENTRIES, "ZIP_ENTRY_BOUND")
        for item in infos:
            remaining()
            name = item.filename
            directory = item.is_dir()
            normalized = name[:-1] if directory else name
            path = pathlib.PurePosixPath(normalized)
            require(isinstance(name, str) and name == item.orig_filename and
                    0 < len(name) <= 240 and re.fullmatch(r"[A-Za-z0-9_./-]+", name) and
                    normalized == str(path) and not path.is_absolute() and
                    ".." not in path.parts and normalized not in ("", ".") and
                    normalized not in seen, "ZIP_CANONICAL_UNIQUE_PATH")
            seen.add(normalized)
            mode = item.external_attr >> 16
            require(not (item.flag_bits & (1 | 64)) and
                    item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "ZIP_ENCRYPTION_COMPRESSION")
            require(0 <= item.header_offset < len(raw) and
                    0 <= item.compress_size <= len(raw) and
                    0 <= item.file_size <= MAX_MEMBER and
                    total + item.file_size <= MAX_TOTAL, "ZIP_SIZE_BOUND")
            if directory:
                require(item.file_size == 0 and stat.S_IFMT(mode) in (0, stat.S_IFDIR),
                        "ZIP_DIRECTORY")
            else:
                require(stat.S_IFMT(mode) in (0, stat.S_IFREG), "ZIP_REGULAR_FILE_ONLY")
            with archive.open(item, "r") as stream:
                body = bytearray()
                while True:
                    remaining()
                    part = stream.read(min(65536, item.file_size + 1 - len(body)))
                    if not part:
                        break
                    body.extend(part)
                    require(len(body) <= item.file_size, "ZIP_STREAM_BOUND")
            body = bytes(body)
            require(len(body) == item.file_size, "ZIP_MEMBER_SIZE")
            total += len(body)
            inventory.append({"path": name, "directory": directory,
                              "compressed_bytes": item.compress_size, "compression": item.compress_type,
                              "crc32": format(item.CRC, "08x"), "external_attr": item.external_attr,
                              "flag_bits": item.flag_bits, **digest(body)})
            if not directory:
                members[normalized] = body
    require(len(members) == spec["regular_files"], "ORIGINAL_REGULAR_FILE_COUNT")
    return members, inventory, total

def checked_public_json(raw):
    parsed = strict_json(raw)
    require(isinstance(parsed, dict), "ORIGINAL_JSON_OBJECT")
    _same_parsed, public, redactions = sanitize_receipt(raw)
    strict_json(public)
    require(TOKEN.encode("utf-8") not in public, "NO_CURRENT_TOKEN")
    return parsed, public, redactions

def check_original(members, spec):
    required = ("LEAN_VERIFICATION.json", "control/BOOTSTRAP.json", "control/HOSTED_RUNNER.py",
                "control/WORKFLOW.yml", "control/ACTIVATION.json")
    require(all(path in members for path in required), "REQUIRED_ORIGINAL_MEMBERS")
    runner, workflow = members[required[2]], members[required[3]]
    require(digest(runner) == spec["runner"] and digest(workflow) == spec["workflow"],
            "ORIGINAL_EXECUTABLE_IDENTITIES")
    tree = ast.parse(runner.decode("utf-8", errors="strict"))
    literals = [node.value for node in tree.body if isinstance(node, ast.Assign) and
                len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and
                node.targets[0].id == "TARGETS"]
    require(len(literals) == 1, "AUTHENTICATED_TARGET_LITERAL")
    targets = ast.literal_eval(literals[0])
    require(isinstance(targets, list) and len(targets) == 1 and
            isinstance(targets[0], dict) and isinstance(targets[0].get("module"), str),
            "ORIGINAL_SINGLE_TARGET")
    report, public_receipt, receipt_redactions = checked_public_json(members[required[0]])
    bootstrap, public_bootstrap, bootstrap_redactions = checked_public_json(members[required[1]])
    activation = strict_json(members[required[4]])
    github = report["github"]
    require(github["GITHUB_REPOSITORY"] == REPO and github["GITHUB_SHA"] == spec["head"] and
            github["GITHUB_REF_NAME"] == BRANCH and github["GITHUB_RUN_ID"] == str(spec["run_id"]) and
            github["GITHUB_RUN_ATTEMPT"] == str(spec["attempt"]), "ORIGINAL_RECEIPT_RUN")
    target = targets[0]
    module = target["module"]
    require(report["target_order"] == [module] and
            report["canonical_pool_admission"] is False and report["accepted_modules"] == [] and
            report["component_verified_prefix"] == [],
            "ORIGINAL_FAILED_LEAF_NO_ADMISSION")
    require(isinstance(report.get("failure"), dict) and
            report.get("status") == "FAILED_PARTIAL_0_ADMITTED",
            "ORIGINAL_FAILURE_RETAINED")
    require(len(report["modules"]) == 1 and report["modules"][0]["module"] == module and
            report["modules"][0]["accepted"] is False and
            report["modules"][0]["status"] == "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED",
            "ORIGINAL_TARGET_COMPILE_FAILED")
    require("runtime_inputs_unchanged" not in report or
            report["runtime_inputs_unchanged"] is None or
            type(report["runtime_inputs_unchanged"]) is bool,
            "ORIGINAL_RUNTIME_OBSERVATION_SCHEMA")
    if "generated_objects_preserved" in report:
        generated = report["generated_objects_preserved"]
        require(isinstance(generated, list) and
                all(isinstance(row, dict) and row.get("module") == module and
                    row.get("component_accepted") is False for row in generated),
                "ORIGINAL_GENERATED_OBJECTS_NEVER_ADMITTED")
    stages = report["stages"]
    expected = [("setup01_unpack_lean", "tooling", "unpack"),
                ("setup02_build_official_checker", "tooling", "build_checker"),
                ("01_" + module + "_compile", "leaf", "compile")]
    require(isinstance(stages, list) and len(stages) == len(expected),
            "ORIGINAL_EXACT_TOOLING_AND_COMPILE_PREFIX")
    for stage, (label, role, kind) in zip(stages, expected):
        require(isinstance(stage, dict) and
                (stage.get("label"), stage.get("role"), stage.get("kind")) == (label, role, kind) and
                stage.get("started") is True, "ORIGINAL_STAGE_IDENTITY")
        if role == "tooling":
            require(stage.get("status") == "PASS" and
                    type(stage.get("returncode")) is int and stage["returncode"] == 0,
                    "ORIGINAL_TOOLING_COMPLETED")
    leaf = stages[-1]
    require(leaf.get("status") == "FAILED_ACTUAL_STAGE" and
            type(leaf.get("returncode")) is int and leaf["returncode"] == 1 and
            leaf.get("query_status") == "NOT_EVALUATED" and
            leaf.get("rejection_reasons") == ["actual_nonzero_returncode"] and
            leaf.get("timed_out") is False and leaf.get("protected_unchanged") is True and
            type(leaf.get("stage_elapsed_ns")) is int and
            leaf["stage_elapsed_ns"] == spec["source_stage_elapsed_ns"],
            "ORIGINAL_ACTUAL_SOURCE_COMPILE_ONE")
    command = leaf.get("command")
    require(isinstance(command, list) and command[-1] == target["source_path"] and
            "-DwarningAsError=true" in command and "-DautoImplicit=false" in command and
            "-o" in command, "ORIGINAL_STRICT_SOURCE_COMMAND")
    for kind in ("source", "imported_axiom", "audit"):
        name = "source/" + target[kind + "_path"]
        require(name in members, "ORIGINAL_EXACT_SOURCE_AND_AUDITS_PRESENT")
        identity = digest(members[name])
        require([identity["bytes"], identity["sha256"]] == target[kind + "_pin"] and
                identity["git_blob_sha1"] == target[kind + "_git_sha1"],
                "ORIGINAL_EXACT_SOURCE_AND_AUDIT_IDENTITIES")
    log = leaf.get("log")
    log_path = "logs/01_" + module + "_compile.log"
    require(isinstance(log, dict) and log.get("path") == log_path and log_path in members,
            "ORIGINAL_COMPLETE_COMPILE_LOG_PRESENT")
    raw_log = members[log_path]
    require(type(log.get("bytes")) is int and len(raw_log) == log["bytes"] == spec["source_log_bytes"] and
            hashlib.sha256(raw_log).hexdigest() == log.get("sha256"),
            "ORIGINAL_COMPLETE_RAW_LOG_RECEIPT_BINDING")
    require(type(report.get("controlled_subprocesses_started")) is int and
            report["controlled_subprocesses_started"] == 3 and
            type(report.get("p196_verification_subprocesses_started")) is int and
            report["p196_verification_subprocesses_started"] == 1,
            "ORIGINAL_TOOLING_AND_ONE_LEAF_COUNTERS")
    for key in ("accepted_provider_stage_reruns_started", "accepted_source_recompilations_started",
                "accepted_provider_replays_started", "provider_reconstruction_attempts"):
        require(type(report.get(key)) is int and report[key] == 0, "ORIGINAL_ZERO_PROVIDER_COUNTER")
    require(activation["activation_id"] == report["activation_id"] and
            activation["approved_runner_sha256"] == spec["runner"]["sha256"] and
            activation["approved_workflow_sha256"] == spec["workflow"]["sha256"],
            "ORIGINAL_ACTIVATION_CODE_JOIN")
    require(bootstrap["status"] == "BOOTSTRAP_EXACT_FILES_READY" and
            bootstrap["native_started"] is False and
            type(bootstrap["started_monotonic_ns"]) is int and
            type(report.get("current_runner_charge_ns")) is int and
            report["current_runner_charge_ns"] >= 0 and
            isinstance(report.get("current_runner_charge_seconds"), str) and
            isinstance(report.get("charge_scope"), str), "ORIGINAL_BOOTSTRAP_AND_TIMING_FIELDS")
    rows = [row for row in bootstrap["downloads"] if isinstance(row.get("url"), str) and
            row["url"].endswith("/HOSTED_RUNNER.py")]
    require(len(rows) == 1 and rows[0]["bytes"] == spec["runner"]["bytes"] and
            rows[0]["sha256"] == spec["runner"]["sha256"], "BOOTSTRAP_ORIGINAL_RUNNER_JOIN")
    # The bootstrap flag alone does not count later stages. Original absent fields remain absent.
    return public_receipt, public_bootstrap, receipt_redactions, bootstrap_redactions

def validate_current():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
            re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")), "CURRENT_MAIN_SINGLE_ATTEMPT")
    require(SCOPE in SPECS and isinstance(TOKEN, str) and 16 <= len(TOKEN) <= 4096,
            "EXACT_SCOPE_AND_MASKED_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and ACTIVATION["status"] == "ROOT_APPROVED_FIXED_FAILURE_DATA01" and
            ACTIVATION["scopes"] == SCOPES and ACTIVATION["native_runs"] == 0 and
            ACTIVATION["provider_runs"] == 0 and ACTIVATION["git_writes"] == 0 and
            ACTIVATION["combined_original_archive_bytes"] == 2936231 and
            ACTIVATION["fixed_specs"] == SPECS and ACTIVATION["branch"] == BRANCH,
            "EXACT_CURRENT_DATA_ACTIVATION")
    task = ACTIVATION["task"]
    require(isinstance(task, dict) and task.get("agentNumber") == 797 and task.get("owner") == "bowen" and
            task.get("status") == "active" and task.get("resultEventId") is None and
            type(task.get("fence")) is int and task["fence"] >= 1 and
            isinstance(task.get("taskId"), str) and bool(task["taskId"].strip()) and
            task["taskId"] == ACTIVATION["approved_task_id"] and
            type(task.get("expiresAt")) is int and
            isinstance(ACTIVATION.get("activation_id"), str) and bool(ACTIVATION["activation_id"].strip()),
            "CURRENT_ROOT797_FENCED_CLAIM")
    require(ACTIVATION["approved_controller"] == digest(WORKER_SOURCE) and
            ACTIVATION["approved_workflow"] == digest(WORKFLOW_SOURCE) and
            ACTIVATION["current_data_review"] == digest(REVIEW_SOURCE), "CURRENT_REVIEW_AND_CODE_BINDINGS")
    require(ACTIVATION["output_contract"] == "receipt_bootstrap_inventory_original_zip_only" and
            ACTIVATION["component_admission"] is False, "DATA_ONLY_OUTPUT_CONTRACT")
    remaining()

def make_lines(documents, manifest):
    bundle_id = digest(manifest)["sha256"]
    records = [{"kind": "META", "scope": SCOPE, "bundle_id": bundle_id,
                "artifact_id": SPECS[SCOPE]["artifact_id"], "documents": [
                    {"path": name, **digest(raw), "parts": (len(raw) + CHUNK - 1) // CHUNK}
                    for name, raw in documents]}]
    for name, raw in documents:
        for index, offset in enumerate(range(0, len(raw), CHUNK)):
            chunk = raw[offset:offset + CHUNK]
            records.append({"kind": "PART", "scope": SCOPE, "bundle_id": bundle_id,
                            "path": name, "index": index, "offset": offset, **digest(chunk),
                            "base64": base64.b64encode(chunk).decode("ascii")})
    records.append({"kind": "DONE", "scope": SCOPE, "bundle_id": bundle_id,
                    "document_count": len(documents), "prior_records": len(records),
                    "native_calls": 0, "provider_calls": 0, "git_writes": 0,
                    "component_admission": False})
    lines = [PREFIX + json.dumps(record, ensure_ascii=True, allow_nan=False, sort_keys=True,
                                  separators=(",", ":")).encode("ascii") + b"\n" for record in records]
    require(all(len(line) <= MAX_RECORD for line in lines) and
            sum(len(line) for line in lines) <= MAX_WIRE, "COMPLETE_STDOUT_WIRE_BOUND")
    return lines, bundle_id

def emit_lines(lines):
    old = os.get_blocking(1)
    try:
        os.set_blocking(1, False)
        for line in lines:
            view = memoryview(line)
            while view:
                _read, ready, _error = select.select([], [1], [], min(1.0, remaining()))
                if not ready:
                    continue
                try:
                    count = os.write(1, view)
                except BlockingIOError:
                    continue
                require(count > 0, "STDOUT_CLOSED")
                view = view[count:]
    finally:
        os.set_blocking(1, old)

def main():
    validate_current()
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_TOTAL, MAX_TOTAL))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    signal.signal(signal.SIGALRM, interrupted)
    signal.setitimer(signal.ITIMER_REAL, remaining())
    spec = SPECS[SCOPE]
    run, run_pin = get_api("/actions/runs/" + str(spec["run_id"]), spec)
    require(run["id"] == spec["run_id"] and run["head_sha"] == spec["head"] and
            run["head_branch"] == BRANCH and run["status"] == "completed" and run["conclusion"] == "failure" and
            run["run_attempt"] == spec["attempt"] and run["path"] == spec["workflow_path"],
            "EXACT_ORIGINAL_RUN")
    job, job_pin = get_api("/actions/jobs/" + str(spec["job_id"]), spec)
    require(job["id"] == spec["job_id"] and job["run_id"] == spec["run_id"] and
            job["head_sha"] == spec["head"] and job["run_attempt"] == spec["attempt"] and
            job["status"] == "completed" and job["conclusion"] == "failure", "EXACT_ORIGINAL_JOB")
    metadata, artifact_pin = get_api("/actions/artifacts/" + str(spec["artifact_id"]), spec)
    require(metadata["id"] == spec["artifact_id"] and metadata["expired"] is False and
            metadata["workflow_run"]["id"] == spec["run_id"] and
            metadata["workflow_run"]["head_sha"] == spec["head"] and
            metadata["size_in_bytes"] == spec["artifact_bytes"] and
            metadata["digest"] == "sha256:" + spec["artifact_sha256"], "EXACT_ORIGINAL_ARTIFACT")
    archive = archive_bytes(spec)
    exact_write("original.zip", archive)
    members, member_rows, raw_total = read_zip(archive, spec)
    receipt, bootstrap, receipt_redactions, bootstrap_redactions = check_original(members, spec)
    pre_export_elapsed_ns = time.monotonic_ns() - START_NS
    manifest_object = {
        "schema": "p196.fixed-original-failure-data.v1", "scope": SCOPE, "spec": spec,
        "original_archive": digest(archive), "original_archive_local_path": "original.zip",
        "api_body_identities": {"run": run_pin, "job": job_pin, "artifact": artifact_pin},
        "member_count": len(member_rows), "regular_file_count": len(members),
        "uncompressed_total_bytes": raw_total, "members": member_rows,
        "public_documents": [
            {"path": "LEAN_VERIFICATION.public.json", "original_member": "LEAN_VERIFICATION.json",
             "original": digest(members["LEAN_VERIFICATION.json"]), "public": digest(receipt),
             "signed_url_redactions": receipt_redactions},
            {"path": "BOOTSTRAP.public.json", "original_member": "control/BOOTSTRAP.json",
             "original": digest(members["control/BOOTSTRAP.json"]), "public": digest(bootstrap),
             "signed_url_redactions": bootstrap_redactions}],
        "redaction_contract": "Only signed-URL JSON string spans may change; all other bytes and numeric tokens remain exact. Original bytes remain in the exact ZIP.",
        "original_native_status": "FAILED_SOURCE_COMPILE",
        "original_runtime_inputs_unchanged_present": "runtime_inputs_unchanged" in strict_json(receipt),
        "original_runtime_inputs_unchanged": strict_json(receipt).get("runtime_inputs_unchanged"),
        "original_charge_source": "Complete original LEAN_VERIFICATION.json fields; no original duration inferred or charged by this DATA job.",
        "current_data_pre_export_elapsed_ns": pre_export_elapsed_ns,
        "current_data_pre_export_scope": "Bootstrap entry through archive validation and public-document preparation; excludes manifest encoding, stdout emission, final status write, and artifact upload.",
        "native_calls": 0, "provider_calls": 0, "git_writes": 0, "component_admission": False}
    manifest = json_bytes(manifest_object)
    reject_credentials(manifest)
    require(TOKEN.encode("utf-8") not in manifest, "NO_TOKEN_IN_INVENTORY")
    exact_write("LEAN_VERIFICATION.public.json", receipt)
    exact_write("BOOTSTRAP.public.json", bootstrap)
    exact_write("INVENTORY.json", manifest)
    documents = [("LEAN_VERIFICATION.public.json", receipt),
                 ("BOOTSTRAP.public.json", bootstrap), ("INVENTORY.json", manifest)]
    lines, bundle_id = make_lines(documents, manifest)
    emit_lines(lines)
    elapsed = time.monotonic_ns() - START_NS
    exact_write("RECOVERY_STATUS.json", json_bytes({
        "schema": "p196.fixed-original-failure-data-status.v1", "scope": SCOPE,
        "status": "COMPLETE_DATA_ONLY", "bundle_id": bundle_id,
        "current_data_through_stdout_elapsed_ns": elapsed,
        "current_duration_scope": "Bootstrap entry through successful stdout stream; excludes this final status write and artifact upload.",
        "native_calls": 0, "provider_calls": 0, "git_writes": 0, "component_admission": False}))

secret_pattern = rr.compile(
    rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
    rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
    rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
    rb"(?:password|passwd|client_secret|access_token|private_key)"
    rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
secret_keys = {"authorization", "proxy-authorization", "password", "passwd",
               "secret", "token", "cookie", "access_token", "client_secret",
               "private_key", "credentials"}

def need(ok):
    if not ok:
        raise ValueError("PUBLIC_EXPORT_REJECTED")

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result)
        result[key] = value
    return result

def is_signed(value):
    need(len(value) <= 32768)
    parsed = urlsplit(value)
    if parsed.scheme.lower() not in ("http", "https"):
        return False
    need(parsed.username is None and parsed.password is None)
    keys = [key.casefold() for key, _ in parse_qsl(parsed.query, keep_blank_values=True)]
    keys += [key.casefold() for key, _ in parse_qsl(parsed.fragment, keep_blank_values=True)]
    return any(key in {"sig", "signature", "token", "access_token", "jwt"} or
               key.startswith(("x-amz-", "x-goog-")) for key in keys)

def reject_credentials(raw):
    need(secret_pattern.search(raw) is None)
    for match in rr.finditer(rb"https?://[^\s\"'<>\\\x00-\x20]+", raw):
        need(not is_signed(match.group().decode("ascii", errors="strict")))

def sanitize_receipt(original):
    text = original.decode("utf-8", errors="strict")
    receipt = jj.loads(text, object_pairs_hook=unique)
    replacements, changes = [], []
    for token in rr.finditer(r'"(?:[^"\\]|\\.)*"', text):
        value = jj.loads(token.group())
        if value.startswith(("http://", "https://")) and is_signed(value):
            parsed = urlsplit(value)
            public = urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
            changes.append({
                "original_url_sha256": hh.sha256(value.encode("utf-8")).hexdigest(),
                "original_url_bytes": len(value.encode("utf-8")),
                "public_url": public,
                "public_url_sha256": hh.sha256(public.encode("utf-8")).hexdigest(),
                "removed_components": [key for key, present in
                                       (("query", parsed.query), ("fragment", parsed.fragment))
                                       if present],
                "original_json_character_span": [token.start(), token.end()]})
            replacements.append((token.start(), token.end(), jj.dumps(public, ensure_ascii=True)))
    public_text = text
    for start, end, replacement in reversed(replacements):
        public_text = public_text[:start] + replacement + public_text[end:]
    raw = public_text.encode("utf-8")
    stack = [jj.loads(public_text, object_pairs_hook=unique)]
    while stack:
        value = stack.pop()
        if isinstance(value, dict):
            for key, item in value.items():
                if key.casefold() in secret_keys:
                    need(item in (None, False, "", "[REDACTED]"))
                stack.append(item)
        elif isinstance(value, list):
            stack.extend(value)
        elif isinstance(value, str):
            reject_credentials(value.encode("utf-8"))
    reject_credentials(raw)
    return receipt, raw, changes

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        failure = {"schema": "p196.fixed-original-failure-data-status.v1",
                   "scope": SCOPE if SCOPE in SPECS else None, "status": "DATA_RECOVERY_FAILED",
                   "error_type": type(error).__name__, "http_observations": HTTP_OBSERVATIONS,
                   "native_calls": 0, "provider_calls": 0, "git_writes": 0,
                   "component_admission": False}
        if isinstance(error, RecoveryError):
            failure["guard"] = str(error)
        try:
            exact_write("RECOVERY_STATUS.json", json_bytes(failure))
        except Exception:
            pass
        print("P196_FIXED_DATA_FAILED " + json.dumps(failure, sort_keys=True), flush=True)
        raise SystemExit(1)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
