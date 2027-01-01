#!/usr/bin/env python3
"""Original job-log byte recovery only. No source, object, proof, or receipt execution."""
import base64
import hashlib
import json
import os
import pathlib
import re
import sys
import urllib.error
import urllib.parse
import urllib.request

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-host-recovery-r173"
RUN_ID = "53139947498"
RUN_ATTEMPT = "1"
HEAD = "4a8beca7d8043b04f6f9d1bb7de8f5b3bbd0fbc3"
JOB_ID = "164555193087"
JOB_NAME = "exact-native"
ORIGINAL_WORKFLOW = ".github/workflows/research-serotine95-durable-history.yml"
ORIGINAL = {
    "repository": REPO, "branch": BRANCH, "run_id": RUN_ID,
    "run_attempt": RUN_ATTEMPT, "head": HEAD, "job_id": JOB_ID,
    "job_name": JOB_NAME, "workflow_path": ORIGINAL_WORKFLOW,
}
KIND = "ORIGINAL_JOB_LOG_RECOVERY_ONLY"
SCHEMA = "p196-original-job-log-parts-v1"
PREFIX = "P196_JOB_LOG_CARRIER_V1 "
MAX_LOG_BYTES = 32 * 1024**2
PART_BYTES = 2 * 1024**2
MAX_PARTS = 16
RAW_CHUNK = 9216
MAX_METADATA_BYTES = 256 * 1024
MAX_PLAN_BYTES = 32768
MAX_OUTPUT_BYTES = 3 * 1024**2
API = "https://api.github.com"
API_REPO = "/repos/" + REPO
API_PATHS = {
    API_REPO + "/actions/runs/" + RUN_ID + "/attempts/" + RUN_ATTEMPT,
    API_REPO + "/actions/jobs/" + JOB_ID,
    API_REPO + "/actions/jobs/" + JOB_ID + "/logs",
}
REDIRECT_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com",
                     ".githubusercontent.com", ".amazonaws.com")

class RecoveryError(Exception):
    pass

def require(condition, code):
    if not condition:
        raise RecoveryError(code)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode("ascii") + data).hexdigest()}

def duplicate_reject(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def load_json(data):
    def reject_constant(_):
        raise RecoveryError("NONFINITE_JSON")
    return json.loads(data.decode("utf-8"), object_pairs_hook=duplicate_reject,
                      parse_constant=reject_constant)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

# No automatic redirects, cookie storage, netrc lookup, or environment proxy.
OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())

def bounded_read(response, maximum):
    require(response.headers.get("Content-Encoding", "identity").lower() == "identity",
            "UNEXPECTED_CONTENT_ENCODING")
    length = response.headers.get("Content-Length")
    if length is not None:
        require(re.fullmatch(r"[0-9]+", length) is not None and int(length) <= maximum,
                "RESPONSE_DECLARED_LIMIT")
    data = response.read(maximum + 1)
    require(len(data) <= maximum, "RESPONSE_LIMIT")
    if length is not None:
        require(len(data) == int(length), "RESPONSE_LENGTH")
    return data

def api_request(path, token):
    require(path in API_PATHS, "API_PATH")
    request = urllib.request.Request(API + path, method="GET", headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + token,
        "X-GitHub-Api-Version": "2022-11-28",
        "Accept-Encoding": "identity",
        "User-Agent": "P196-original-job-log-carrier",
    })
    return OPENER.open(request, timeout=120)

def api_json(path, token):
    with api_request(path, token) as response:
        require(response.status == 200, "API_STATUS")
        raw = bounded_read(response, MAX_METADATA_BYTES)
    require(token.encode("utf-8") not in raw, "RECOVERY_CREDENTIAL_IN_METADATA")
    value = load_json(raw)
    require(isinstance(value, dict), "METADATA_OBJECT")
    return value, raw

def validate_redirect(url):
    require(isinstance(url, str) and 0 < len(url) <= 16384, "REDIRECT_SIZE")
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.hostname
            and parsed.username is None and parsed.password is None
            and parsed.port in (None, 443) and not parsed.fragment,
            "REDIRECT_URL")
    require(any(parsed.hostname.lower().endswith(suffix) for suffix in REDIRECT_SUFFIXES),
            "REDIRECT_HOST")
    return url

def download_original_log(token):
    path = API_REPO + "/actions/jobs/" + JOB_ID + "/logs"
    try:
        response = api_request(path, token)
    except urllib.error.HTTPError as error:
        try:
            require(error.code == 302, "LOG_REDIRECT_STATUS")
            location = error.headers.get("Location")
            require(isinstance(location, str), "LOG_REDIRECT_MISSING")
        finally:
            error.close()
    else:
        response.close()
        raise RecoveryError("LOG_REDIRECT_REQUIRED")
    for _ in range(4):
        location = validate_redirect(location)
        # A distinct request has no token, Authorization, Cookie, or Referer header.
        request = urllib.request.Request(location, method="GET", headers={
            "Accept": "text/plain", "Accept-Encoding": "identity",
            "User-Agent": "P196-original-job-log-carrier",
        })
        try:
            response = OPENER.open(request, timeout=120)
        except urllib.error.HTTPError as error:
            try:
                require(error.code in (302, 303, 307, 308), "LOG_HTTP_STATUS")
                following = error.headers.get("Location")
                require(isinstance(following, str), "LOG_REDIRECT_MISSING")
                location = urllib.parse.urljoin(location, following)
            finally:
                error.close()
            continue
        with response:
            require(response.status == 200, "LOG_DOWNLOAD_STATUS")
            data = bounded_read(response, MAX_LOG_BYTES)
        require(0 < len(data) <= MAX_LOG_BYTES, "LOG_SIZE")
        require(token.encode("utf-8") not in data, "RECOVERY_CREDENTIAL_IN_LOG")
        return data
    raise RecoveryError("LOG_REDIRECT_LIMIT")

def authenticate_metadata(token):
    run, run_raw = api_json(API_REPO + "/actions/runs/" + RUN_ID + "/attempts/" + RUN_ATTEMPT, token)
    job, job_raw = api_json(API_REPO + "/actions/jobs/" + JOB_ID, token)
    require(str(run.get("id")) == RUN_ID and str(run.get("run_attempt")) == RUN_ATTEMPT
            and run.get("head_sha") == HEAD and run.get("head_branch") == BRANCH
            and run.get("repository", {}).get("full_name") == REPO
            and run.get("path") == ORIGINAL_WORKFLOW and run.get("status") == "completed",
            "ORIGINAL_RUN_IDENTITY")
    require(str(job.get("id")) == JOB_ID and str(job.get("run_id")) == RUN_ID
            and str(job.get("run_attempt")) == RUN_ATTEMPT and job.get("head_sha") == HEAD
            and job.get("head_branch") == BRANCH and job.get("name") == JOB_NAME
            and job.get("status") == "completed", "ORIGINAL_JOB_IDENTITY")
    projection = {
        "original": ORIGINAL,
        "run_status": run["status"], "run_conclusion": run.get("conclusion"),
        "job_status": job["status"], "job_conclusion": job.get("conclusion"),
        "job_started_at": job.get("started_at"), "job_completed_at": job.get("completed_at"),
    }
    metadata = {
        "projection": projection, "projection_pin": pin(canonical(projection).encode("ascii")),
        "run_response_pin": pin(run_raw), "job_response_pin": pin(job_raw),
    }
    return metadata, {"run": run_raw, "job": job_raw}

def recovery_identity():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "RECOVERY_REPOSITORY_BRANCH")
    head = os.environ.get("GITHUB_SHA", "")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "RECOVERY_HEAD")
    require(run_id.isdigit() and attempt.isdigit() and run_id != RUN_ID, "RECOVERY_RUN")
    return {"repository": REPO, "head": head, "run_id": run_id, "run_attempt": attempt}

def part_rows(data):
    require(0 < len(data) <= MAX_LOG_BYTES, "LOG_SIZE")
    rows = [{"index": index, "offset": offset, "pin": pin(data[offset:offset + PART_BYTES])}
            for index, offset in enumerate(range(0, len(data), PART_BYTES))]
    require(1 <= len(rows) <= MAX_PARTS, "PART_COUNT")
    return rows

def make_plan(data, metadata, recovery):
    return {
        "schema": SCHEMA, "execution_kind": KIND,
        "original": ORIGINAL, "recovery": recovery,
        "metadata": metadata, "full_log_pin": pin(data),
        "part_bytes": PART_BYTES, "maximum_log_bytes": MAX_LOG_BYTES,
        "raw_chunk_bytes": RAW_CHUNK, "parts": part_rows(data),
        "native_acceptance_interpreted": False,
    }

def validate_plan(plan, data, metadata, recovery):
    expected_keys = {"schema", "execution_kind", "original", "recovery", "metadata",
                     "full_log_pin", "part_bytes", "maximum_log_bytes",
                     "raw_chunk_bytes", "parts", "native_acceptance_interpreted"}
    require(isinstance(plan, dict) and set(plan) == expected_keys, "PLAN_SCHEMA")
    require(plan["schema"] == SCHEMA and plan["execution_kind"] == KIND
            and plan["original"] == ORIGINAL and plan["recovery"] == recovery
            and plan["native_acceptance_interpreted"] is False, "PLAN_IDENTITY")
    require(plan["part_bytes"] == PART_BYTES and plan["maximum_log_bytes"] == MAX_LOG_BYTES
            and plan["raw_chunk_bytes"] == RAW_CHUNK, "PLAN_LIMITS")
    require(plan["metadata"]["projection"] == metadata["projection"]
            and plan["metadata"]["projection_pin"] == metadata["projection_pin"],
            "ORIGINAL_METADATA_PROJECTION_CHANGED")
    require(plan["full_log_pin"] == pin(data), "ORIGINAL_LOG_PIN_CHANGED")
    require(plan["parts"] == part_rows(data), "ORIGINAL_PART_INVENTORY_CHANGED")

def records_bytes(records):
    output = b"".join((PREFIX + canonical(record) + "\n").encode("ascii") for record in records)
    require(len(output) <= MAX_OUTPUT_BYTES, "CARRIER_OUTPUT_LIMIT")
    return output

def metadata_records(plan, raw):
    yield {"kind": "plan", "plan": plan}
    for name in ("run", "job"):
        data = raw[name]
        expected = pin(data)
        yield {"kind": "metadata_begin", "name": name, "pin": expected}
        count = 0
        for offset in range(0, len(data), RAW_CHUNK):
            block = data[offset:offset + RAW_CHUNK]
            yield {"kind": "metadata_chunk", "name": name, "index": count,
                   "offset": offset, "bytes": len(block),
                   "data": base64.b64encode(block).decode("ascii")}
            count += 1
        yield {"kind": "metadata_end", "name": name, "chunks": count, "pin": expected}
    yield {"kind": "plan_end", "plan_pin": pin(canonical(plan).encode("ascii")),
           "native_acceptance_interpreted": False}

def prepare(data, metadata, raw, recovery):
    plan = make_plan(data, metadata, recovery)
    encoded = canonical(plan)
    require(len(encoded.encode("ascii")) <= MAX_PLAN_BYTES, "PLAN_OUTPUT_LIMIT")
    matrix = canonical({"include": [{"part": item["index"]} for item in plan["parts"]]})
    output = records_bytes(metadata_records(plan, raw))
    output_path = os.environ.get("GITHUB_OUTPUT", "")
    require(bool(output_path), "GITHUB_OUTPUT_REQUIRED")
    # Only compact metadata crosses job outputs. No original log bytes or signed URLs.
    with open(output_path, "a", encoding="ascii", newline="\n") as stream:
        stream.write("plan=" + encoded + "\n")
        stream.write("matrix=" + matrix + "\n")
    sys.stdout.buffer.write(output)
    sys.stdout.buffer.flush()

def emit_records(plan, data, metadata, index):
    require(type(index) is int and 0 <= index < len(plan["parts"]), "PART_INDEX")
    row = plan["parts"][index]
    selected = data[row["offset"]:row["offset"] + row["pin"]["bytes"]]
    require(pin(selected) == row["pin"], "SELECTED_PART_PIN")
    common = {"schema": SCHEMA, "execution_kind": KIND, "original": ORIGINAL,
              "recovery": plan["recovery"], "part": row,
              "full_log_pin": plan["full_log_pin"],
              "plan_pin": pin(canonical(plan).encode("ascii")),
              "native_acceptance_interpreted": False}
    yield {"kind": "part_begin", **common, "plan": plan, "observed_metadata": metadata}
    count = 0
    for offset in range(0, len(selected), RAW_CHUNK):
        block = selected[offset:offset + RAW_CHUNK]
        yield {"kind": "part_chunk", "part_index": index, "index": count,
               "offset": offset, "bytes": len(block),
               "data": base64.b64encode(block).decode("ascii")}
        count += 1
    yield {"kind": "part_end", **common, "chunks": count}

def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("prepare", "emit"), "MODE")
    recovery = recovery_identity()
    token = os.environ.pop("P196_RECOVERY_TOKEN", "")
    require(bool(token) and "\r" not in token and "\n" not in token, "RECOVERY_TOKEN_REQUIRED")
    metadata, raw = authenticate_metadata(token)
    data = download_original_log(token)
    if sys.argv[1] == "prepare":
        prepare(data, metadata, raw, recovery)
    else:
        encoded = os.environ.get("P196_RECOVERY_PLAN", "")
        require(0 < len(encoded.encode("utf-8")) <= MAX_PLAN_BYTES, "PLAN_INPUT_LIMIT")
        plan = load_json(encoded.encode("utf-8"))
        index = os.environ.get("P196_RECOVERY_PART", "")
        require(re.fullmatch(r"(?:[0-9]|1[0-5])", index) is not None, "PART_ARGUMENT")
        validate_plan(plan, data, metadata, recovery)
        output = records_bytes(emit_records(plan, data, metadata, int(index)))
        sys.stdout.buffer.write(output)
        sys.stdout.buffer.flush()

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Do not print exceptions, tracebacks, headers, bodies, tokens, or signed URLs.
        code = str(error) if isinstance(error, RecoveryError) else "UNEXPECTED_RECOVERY_FAILURE"
        if re.fullmatch(r"[A-Z0-9_]{1,80}", code) is None:
            code = "UNEXPECTED_RECOVERY_FAILURE"
        print(PREFIX + canonical({"kind": "recovery_failed", "execution_kind": KIND,
                                 "code": code, "native_acceptance_interpreted": False}), flush=True)
        sys.exit(1)
