#!/usr/bin/env python3
"""Recover one completed native public export only; no proof or provider execution."""
import base64, hashlib, json, os, pathlib, re, resource, select, signal, time, zlib
import urllib.error, urllib.parse, urllib.request
REPO = "taco-jpg/p196-algorithm"
BRANCH = "main"
PACKET = "research/checkpoints/base-one-six-twelve-thirteen-next-ports-repair02-public-data06"
WORKFLOW_PATH = ".github/workflows/p196-native272repair02-public-data06.yml"
PREFIX = b"P196_EXISTING_PUBLIC_LOG_DATA_V1 "
PUBLIC_PREFIX = b"P196_PUBLIC_EVIDENCE_V1 "
SCOPES = ["272repair02-public-log"]
SPECS = {
  "272repair02-public-log": {
    "run_id": 52753315348,
    "job_id": 163275457984,
    "attempt": 1,
    "head": "c18729841280ad255caf71387f27bcac6ceec87b",
    "artifact_id": 18241469966,
    "artifact_bytes": 7190745,
    "artifact_sha256": "c12b59028c522464ac5906268b296d43cedbf2b87304a735b53eecbe5a5404dc",
    "workflow_path": ".github/workflows/p196-base-one-six-twelve-thirteen-next-ports-core.yml",
    "runner_path": "research/checkpoints/base-one-six-twelve-thirteen-next-ports-core-hosted272/HOSTED_RUNNER.py",
    "runner": {
      "bytes": 78754,
      "sha256": "9979ef7e8b7a5f74581b9ed392ecc42d34857a57a3e42de8d4ca3c515d93651c",
      "git_blob_sha1": "019b2f746806d15c0ac52c81d7f947c66075a417"
    },
    "workflow": {
      "bytes": 6937,
      "sha256": "09c6577dcbc21af239cd21e6b7c6b7dcc3814a9eb3c0a9104c9d379c55c41ba5",
      "git_blob_sha1": "f7989ebec30a4261e55547339a15c67816764bad"
    },
    "module": "OneEightLow111BaseOneSixTwelveThirteenNextPortsCore"
  }
}
MAX_API = 512 * 1024
MAX_RAW_LOG = 20 * 1024 * 1024
MAX_PUBLIC_WIRE = 16 * 1024 * 1024
MAX_COMPRESSED = 3 * 1024 * 1024
MAX_TOTAL = 16 * 1024 * 1024
MAX_WIRE = 5 * 1024 * 1024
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

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, allow_nan=False,
                       sort_keys=True, indent=2) + "\n").encode("ascii")

def reject_constant(_value):
    raise RecoveryError("JSON_NONFINITE_NUMBER")

def strict_json(raw):
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=unique, parse_constant=reject_constant)


def unique(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "UNIQUE_JSON_KEYS")
        value[key] = item
    return value

def exact_write(name, raw):
    require(name in {"PUBLIC_EXPORT.log", "PUBLIC_EXPORT.zlib", "INVENTORY.json", "RECOVERY_STATUS.json"},
            "FIXED_LOCAL_OUTPUT")
    require(len(raw) <= MAX_TOTAL, "LOCAL_OUTPUT_BOUND")
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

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


def original_code(spec):
    pins = {}
    for kind, field, limit in (("runner", "runner_path", 100000), ("workflow", "workflow_path", 20000)):
        url = "https://raw.githubusercontent.com/" + REPO + "/" + spec["head"] + "/" + spec[field]
        request = urllib.request.Request(url, method="GET", headers={"User-Agent": "P196-original-public-DATA04"})
        with HTTP.open(request, timeout=min(30, remaining())) as response:
            raw = read_response(response, limit)
        require(digest(raw) == spec[kind], "EXACT_ORIGINAL_EXECUTABLE")
        pins[kind] = digest(raw)
    return pins

def original_log(spec):
    request = urllib.request.Request(API + "/actions/jobs/" + str(spec["job_id"]) + "/logs",
        method="GET", headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "P196-original-public-DATA04"})
    try:
        response = HTTP.open(request, timeout=min(30, remaining()))
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            safe_http(error, "FIXED_ORIGINAL_LOG_API")
            error.close()
            raise RecoveryError("FIXED_ORIGINAL_LOG_HTTP_ERROR") from None
        location = error.headers.get("Location")
        error.close()
        require(isinstance(location, str) and len(location) <= 32768 and
                not any(c in location for c in "\r\n\0"), "STORAGE_REDIRECT")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.username is None and parsed.password is None and
                parsed.port in (None, 443) and isinstance(parsed.hostname, str) and
                parsed.hostname.endswith(".blob.core.windows.net") and
                parsed.path.startswith("/") and parsed.fragment == "", "STORAGE_ORIGIN")
        # The masked API token is never forwarded to storage. A second redirect is rejected.
        request = urllib.request.Request(location, method="GET",
                    headers={"User-Agent": "P196-original-public-DATA04"})
        try:
            response = HTTP.open(request, timeout=min(40, remaining()))
        except urllib.error.HTTPError as error:
            safe_http(error, "FIXED_ORIGINAL_LOG_STORAGE")
            error.close()
            raise RecoveryError("FIXED_ORIGINAL_LOG_STORAGE_HTTP_ERROR") from None
    with response:
        return read_response(response, MAX_RAW_LOG)

def public_export(raw, spec):
    lines = []
    for line in raw.splitlines():
        remaining()
        at = line.find(PUBLIC_PREFIX)
        if at >= 0:
            record = line[at:].rstrip(b"\r") + b"\n"
            require(len(record) <= 600000 and all(c < 128 for c in record), "ORIGINAL_PUBLIC_RECORD")
            lines.append(record)
    require(3 <= len(lines) <= 600 and sum(map(len, lines)) <= MAX_PUBLIC_WIRE,
            "COMPLETE_BOUNDED_ORIGINAL_PUBLIC_STREAM")
    events = [strict_json(line[len(PUBLIC_PREFIX):]) for line in lines]
    first, last = events[0], events[-1]
    require(first.get("event") == "BEGIN" and last.get("event") == "END" and
            all(e.get("event") == "CHUNK" for e in events[1:-1]), "SINGLE_COMPLETE_ORIGINAL_EXPORT")
    manifest = first["manifest"]
    canonical = json.dumps(manifest, ensure_ascii=True, allow_nan=False, sort_keys=True,
                           separators=(",", ":")).encode("ascii")
    bundle = hashlib.sha256(canonical).hexdigest()
    require(first["bundle_id"] == last["bundle_id"] == last["manifest_sha256"] == bundle and
            all(e["bundle_id"] == bundle for e in events[1:-1]), "ORIGINAL_EXPORT_MANIFEST_JOIN")
    prefix = b"".join(lines[:-1])
    require(len(prefix) == last["wire_bytes_before_end"] and
            hashlib.sha256(prefix).hexdigest() == last["stream_sha256_before_end"],
            "ORIGINAL_EXACT_COMPLETE_PUBLIC_WIRE")
    require(manifest["admitted_modules"] == manifest["target_order"] == [spec["module"]] and
            manifest["file_count"] == last["files"] == len(manifest["files"]) == 5 and
            manifest["total_chunks"] == last["chunks"] == len(events)-2 and
            manifest["provider_file_exports"] == 0, "EXACT_ORIGINAL_LEAF_EXPORT_ONLY")
    roles = [row["role"] for row in manifest["files"]]
    require(roles.count("complete_public_receipt") == 1 and roles.count("admitted_leaf_object") == 1,
            "ORIGINAL_COMPLETE_RECEIPT_AND_OBJECT")
    wire = b"".join(lines)
    require(TOKEN.encode("utf-8") not in wire, "NO_CURRENT_TOKEN_IN_PUBLIC_EXPORT")
    return wire, manifest, bundle

def validate_current():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
            re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")), "CURRENT_MAIN_SINGLE_ATTEMPT")
    require(SCOPE in SPECS and isinstance(TOKEN, str) and 16 <= len(TOKEN) <= 4096,
            "EXACT_SCOPE_AND_MASKED_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and ACTIVATION["status"] == "ROOT_APPROVED_FIXED_PUBLIC_LOG_DATA06" and
            ACTIVATION["scopes"] == SCOPES and ACTIVATION["native_runs"] == 0 and
            ACTIVATION["provider_runs"] == 0 and ACTIVATION["git_writes"] == 0 and
            ACTIVATION["combined_original_archive_bytes"] == 7190745 and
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
    require(ACTIVATION["output_contract"] == "original_public_export_zlib_and_inventory_only" and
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
            run["head_branch"] == BRANCH and run["status"] == "completed" and
            run["conclusion"] == "success" and run["run_attempt"] == spec["attempt"] and
            run["path"] == spec["workflow_path"], "EXACT_ORIGINAL_SUCCESS_RUN")
    job, job_pin = get_api("/actions/jobs/" + str(spec["job_id"]), spec)
    require(job["id"] == spec["job_id"] and job["run_id"] == spec["run_id"] and
            job["head_sha"] == spec["head"] and job["run_attempt"] == spec["attempt"] and
            job["status"] == "completed" and job["conclusion"] == "success",
            "EXACT_ORIGINAL_SUCCESS_JOB")
    meta, artifact_pin = get_api("/actions/artifacts/" + str(spec["artifact_id"]), spec)
    require(meta["id"] == spec["artifact_id"] and meta["expired"] is False and
            meta["workflow_run"]["id"] == spec["run_id"] and meta["workflow_run"]["head_sha"] == spec["head"] and
            meta["size_in_bytes"] == spec["artifact_bytes"] and
            meta["digest"] == "sha256:" + spec["artifact_sha256"], "EXACT_ORIGINAL_ARTIFACT_METADATA")
    code_pins = original_code(spec)
    raw = original_log(spec)
    wire, original_manifest, original_bundle = public_export(raw, spec)
    compressed = zlib.compress(wire, 9)
    require(len(compressed) <= MAX_COMPRESSED and zlib.decompress(compressed) == wire,
            "BOUNDED_LOSSLESS_PUBLIC_EXPORT_COMPRESSION")
    inventory = {"schema": "p196.fixed-original-public-log-data06.v1", "scope": SCOPE, "spec": spec,
        "original_job_log": digest(raw), "original_public_export": digest(wire),
        "original_public_manifest": original_manifest, "original_public_bundle_id": original_bundle,
        "original_executable_pins": code_pins,
        "api_body_identities": {"run": run_pin, "job": job_pin, "artifact": artifact_pin},
        "codec": "zlib-deflate", "compressed_public_export": digest(compressed),
        "current_data_pre_export_elapsed_ns": time.monotonic_ns() - START_NS,
        "current_data_time_is_separate": True, "native_calls": 0, "provider_calls": 0,
        "git_writes": 0, "component_admission": False,
        "qualification": "Only the exact original public exporter stream is copied and losslessly compressed. Full per-file/query/object validation remains the receiver's task. No original charge is inferred or added here."}
    manifest = json_bytes(inventory)
    exact_write("PUBLIC_EXPORT.log", wire)
    exact_write("PUBLIC_EXPORT.zlib", compressed)
    exact_write("INVENTORY.json", manifest)
    lines, bundle = make_lines([("PUBLIC_EXPORT.zlib", compressed), ("INVENTORY.json", manifest)], manifest)
    emit_lines(lines)
    exact_write("RECOVERY_STATUS.json", json_bytes({"status": "COMPLETE_DATA_ONLY", "bundle_id": bundle,
        "current_data_through_stdout_elapsed_ns": time.monotonic_ns()-START_NS,
        "native_calls": 0, "provider_calls": 0, "git_writes": 0, "component_admission": False}))

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        failure = {"status": "FAILED_DATA_ONLY", "error_type": type(error).__name__,
            "http_observations": HTTP_OBSERVATIONS, "native_calls": 0,
            "provider_calls": 0, "git_writes": 0, "component_admission": False}
        if isinstance(error, RecoveryError):
            failure["guard"] = str(error)
        try:
            exact_write("RECOVERY_STATUS.json", json_bytes(failure))
        except Exception:
            pass
        print("P196_FIXED_PUBLIC_DATA_FAILED " + json.dumps(failure, sort_keys=True), flush=True)
        raise SystemExit(1)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
