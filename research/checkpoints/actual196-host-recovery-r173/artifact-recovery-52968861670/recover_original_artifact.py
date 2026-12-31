#!/usr/bin/env python3
"""ORIGINAL_ARTIFACT_RECOVERY_ONLY: authenticate original bytes, emit four bounded shards."""
import base64
import hashlib
import io
import json
import os
import pathlib
import re
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-host-recovery-r173"
RUN_ID = "52968861670"
RUN_ATTEMPT = "1"
HEAD = "818ac3758072176a40f5ae8cc9a27d9ea3670a94"
JOB_ID = 163999638832
ARTIFACT_ID = 18331342158
ARTIFACT_NAME = "root95-durable-history-52968861670-1"
ARCHIVE_BYTES = 2085702
ARCHIVE_SHA256 = "3f6f1479e88deb3f0b42fcd8971434e7b6489b843042c6ba0e2663f869edd852"
PARTITIONS = 4
RAW_CHUNK = 9216
MAX_FILE_BYTES = 12 * 1024**2
MAX_TOTAL_BYTES = 16 * 1024**2
MAX_FILES = 512
MAX_JSON_BYTES = 1024**2
MAX_PARTITION_BYTES = 5900000
ORIGINAL_PREFIX = "P196_RAW_EVIDENCE_V1 "
RECOVERY_PREFIX = "P196_ARTIFACT_RECOVERY_V1 "
META_PREFIX = "P196_ARTIFACT_RECOVERY_META_V1 "
API = "https://api.github.com"
API_REPO = "/repos/" + REPO
WORKFLOW_PATH = ".github/workflows/research-serotine95-original-artifact-recovery.yml"

class RecoveryError(Exception):
    pass

def require(condition, code):
    if not condition:
        raise RecoveryError(code)

def pin_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest()}

def canonical(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=True)

def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def load_json(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicate_keys,
                      parse_constant=lambda _: (_ for _ in ()).throw(RecoveryError("NONFINITE_JSON")))

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

OPENER = urllib.request.build_opener(NoRedirect())

def bounded_read(stream, maximum):
    data = stream.read(maximum + 1)
    require(len(data) <= maximum, "RESPONSE_LIMIT")
    return data

def api_request(path, token, accept="application/vnd.github+json"):
    require(path.startswith(API_REPO + "/actions/"), "API_PATH")
    request = urllib.request.Request(API + path, headers={
        "Accept": accept, "Authorization": "Bearer " + token,
        "X-GitHub-Api-Version": "2022-11-28",
        "Accept-Encoding": "identity", "User-Agent": "P196-original-artifact-recovery"})
    return OPENER.open(request, timeout=120)

def api_json(path, token):
    with api_request(path, token) as response:
        require(response.status == 200, "API_STATUS")
        return load_json(bounded_read(response, MAX_JSON_BYTES))

def validate_redirect(url):
    value = urllib.parse.urlsplit(url)
    require(value.scheme == "https" and value.hostname and value.username is None
            and value.password is None and value.port in (None, 443)
            and not value.fragment, "REDIRECT_URL")
    host = value.hostname.lower()
    require(any(host.endswith(suffix) for suffix in (
        ".blob.core.windows.net", ".actions.githubusercontent.com",
        ".githubusercontent.com", ".amazonaws.com")), "REDIRECT_HOST")
    return url

def artifact_download(token):
    path = API_REPO + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip"
    try:
        response = api_request(path, token, "application/vnd.github+json")
    except urllib.error.HTTPError as error:
        try:
            require(error.code in (302, 303, 307, 308), "ARTIFACT_REDIRECT_STATUS")
            location = error.headers.get("Location")
            require(isinstance(location, str), "ARTIFACT_REDIRECT_MISSING")
        finally:
            error.close()
    else:
        response.close()
        raise RecoveryError("ARTIFACT_REDIRECT_REQUIRED")
    for _ in range(4):
        location = validate_redirect(location)
        # A fresh request deliberately contains no Authorization or Cookie header.
        request = urllib.request.Request(location, headers={
            "Accept": "application/zip", "Accept-Encoding": "identity",
            "User-Agent": "P196-original-artifact-recovery"})
        try:
            response = OPENER.open(request, timeout=120)
        except urllib.error.HTTPError as error:
            try:
                require(error.code in (302, 303, 307, 308), "ARCHIVE_HTTP_STATUS")
                following = error.headers.get("Location")
                require(isinstance(following, str), "ARCHIVE_REDIRECT_MISSING")
                location = urllib.parse.urljoin(location, following)
            finally:
                error.close()
            continue
        with response:
            require(response.status == 200, "ARCHIVE_STATUS")
            length = response.headers.get("Content-Length")
            require(length is None or length == str(ARCHIVE_BYTES), "ARCHIVE_HTTP_LENGTH")
            data = bounded_read(response, ARCHIVE_BYTES)
        require(len(data) == ARCHIVE_BYTES, "ARCHIVE_BYTES")
        require(hashlib.sha256(data).hexdigest() == ARCHIVE_SHA256, "ARCHIVE_SHA256")
        return data
    raise RecoveryError("ARCHIVE_REDIRECT_LIMIT")

def authenticate_metadata(token):
    run = api_json(API_REPO + "/actions/runs/" + RUN_ID + "/attempts/" + RUN_ATTEMPT, token)
    require(str(run.get("id")) == RUN_ID and str(run.get("run_attempt")) == RUN_ATTEMPT
            and run.get("head_sha") == HEAD and run.get("head_branch") == BRANCH
            and run.get("repository", {}).get("full_name") == REPO
            and run.get("status") == "completed", "ORIGINAL_RUN_IDENTITY")
    artifact = api_json(API_REPO + "/actions/artifacts/" + str(ARTIFACT_ID), token)
    expected = artifact.get("workflow_run", {})
    require(artifact.get("id") == ARTIFACT_ID and artifact.get("name") == ARTIFACT_NAME
            and artifact.get("size_in_bytes") == ARCHIVE_BYTES
            and artifact.get("digest") == "sha256:" + ARCHIVE_SHA256
            and artifact.get("expired") is False
            and str(expected.get("id")) == RUN_ID and expected.get("head_sha") == HEAD
            and expected.get("head_branch") == BRANCH, "ORIGINAL_ARTIFACT_IDENTITY")
    job = api_json(API_REPO + "/actions/jobs/" + str(JOB_ID), token)
    require(job.get("id") == JOB_ID and str(job.get("run_id")) == RUN_ID
            and job.get("name") == "exact-native" and job.get("status") == "completed",
            "ORIGINAL_JOB_IDENTITY")

def safe_member(info):
    name = info.filename
    require(info.orig_filename == name and isinstance(name, str)
            and re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None,
            "ARCHIVE_MEMBER_NAME")
    parts = name[:-1].split("/") if info.is_dir() else name.split("/")
    require(all(part not in ("", ".", "..") for part in parts), "ARCHIVE_MEMBER_PATH")
    require(not pathlib.PurePosixPath(name).is_absolute(), "ARCHIVE_ABSOLUTE_PATH")
    kind = stat.S_IFMT(info.external_attr >> 16)
    require(kind in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG)),
            "ARCHIVE_MEMBER_KIND")
    require(not (info.flag_bits & 1) and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
            "ARCHIVE_MEMBER_ENCODING")
    require(0 <= info.file_size <= MAX_FILE_BYTES, "ARCHIVE_FILE_LIMIT")
    if info.is_dir():
        require(info.file_size == 0, "ARCHIVE_DIRECTORY_DATA")
    return name

def original_files(archive):
    files = {}
    declared_total = 0
    seen = set()
    with zipfile.ZipFile(io.BytesIO(archive), "r") as source:
        members = source.infolist()
        require(0 < len(members) <= MAX_FILES, "ARCHIVE_MEMBER_COUNT")
        for info in members:
            name = safe_member(info)
            require(name not in seen, "ARCHIVE_DUPLICATE_NAME")
            seen.add(name)
            if info.is_dir():
                continue
            declared_total += info.file_size
            require(declared_total <= MAX_TOTAL_BYTES, "ARCHIVE_TOTAL_LIMIT")
            with source.open(info, "r") as stream:
                data = bounded_read(stream, info.file_size)
            require(len(data) == info.file_size, "ARCHIVE_MEMBER_SIZE")
            files[name] = data
    require(0 < len(files) <= MAX_FILES and "FILE_INDEX.json" in files and "STATE.json" in files,
            "ORIGINAL_INDEX_REQUIRED")
    rows = [{"path": path, **pin_bytes(files[path])} for path in sorted(files)]
    observed = {row["path"]: {key: row[key] for key in ("bytes", "sha256", "git_blob")}
                for row in rows if row["path"] != "FILE_INDEX.json"}
    require(load_json(files["FILE_INDEX.json"]) == observed, "COMPLETE_ORIGINAL_FILE_INDEX")
    state = load_json(files["STATE.json"])
    require(state.get("head") == HEAD and str(state.get("run_id")) == RUN_ID
            and str(state.get("attempt")) == RUN_ATTEMPT, "ORIGINAL_STATE_IDENTITY")
    return files, rows

def original_records(files, rows):
    identity = {"repository": REPO, "head": HEAD, "run_id": RUN_ID, "run_attempt": RUN_ATTEMPT}
    manifest_pin = pin_bytes(canonical(rows).encode("ascii"))
    total = sum(row["bytes"] for row in rows)
    yield {"kind": "begin", "schema": "p196-original-evidence-raw-base64-v1", **identity,
           "scope": "COMPLETE_ORIGINAL_FILE_INDEX", "file_count": len(rows), "raw_bytes": total,
           "manifest_pin": manifest_pin, "chunk_raw_bytes": RAW_CHUNK,
           "maximum_raw_bytes": MAX_TOTAL_BYTES, "maximum_file_bytes": MAX_FILE_BYTES,
           "maximum_files": MAX_FILES, "native_acceptance_interpreted": False}
    for ordinal, row in enumerate(rows):
        expected = {key: row[key] for key in ("bytes", "sha256", "git_blob")}
        data = files[row["path"]]
        require(pin_bytes(data) == expected, "ORIGINAL_FILE_PIN")
        yield {"kind": "file", "ordinal": ordinal, "path": row["path"], "pin": expected}
        chunks = 0
        for offset in range(0, len(data), RAW_CHUNK):
            block = data[offset:offset + RAW_CHUNK]
            yield {"kind": "chunk", "ordinal": ordinal, "index": chunks,
                   "raw_bytes": len(block), "data": base64.b64encode(block).decode("ascii")}
            chunks += 1
        yield {"kind": "file_end", "ordinal": ordinal, "chunks": chunks}
    yield {"kind": "end", **identity, "file_count": len(rows), "raw_bytes": total,
           "manifest_pin": manifest_pin, "native_acceptance_interpreted": False}

def emit_partition(files, rows, partition):
    records = list(original_records(files, rows))
    original_lines = [(ORIGINAL_PREFIX + canonical(record) + "\n").encode("ascii") for record in records]
    shards = [[] for _ in range(PARTITIONS)]
    for sequence, record in enumerate(records):
        line = (RECOVERY_PREFIX + canonical({"sequence": sequence, "record": record}) + "\n").encode("ascii")
        shards[sequence % PARTITIONS].append(line)
    original_pin = pin_bytes(b"".join(original_lines))
    outputs = []
    for number, lines in enumerate(shards):
        common = {
            "execution_kind": "ORIGINAL_ARTIFACT_RECOVERY_ONLY",
            "original": {"repository": REPO, "run_id": RUN_ID, "run_attempt": RUN_ATTEMPT,
                         "head": HEAD, "job_id": JOB_ID},
            "artifact": {"id": ARTIFACT_ID, "name": ARTIFACT_NAME,
                         "bytes": ARCHIVE_BYTES, "sha256": ARCHIVE_SHA256},
            "recovery": {"run_id": os.environ["GITHUB_RUN_ID"],
                         "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                         "head": os.environ["GITHUB_SHA"]},
            "partition": number, "partitions": PARTITIONS,
            "record_count": len(records), "partition_record_count": len(lines),
            "partition_payload_pin": pin_bytes(b"".join(lines)),
            "ordered_record_stream_pin": original_pin,
            "file_count": len(rows), "raw_bytes": sum(row["bytes"] for row in rows),
            "manifest_pin": records[0]["manifest_pin"],
            "maximum_partition_output_bytes": MAX_PARTITION_BYTES,
            "native_acceptance_interpreted": False,
            "stream_description": "Original evidence records reconstructed from authenticated artifact bytes; not an original job log."
        }
        begin = (META_PREFIX + canonical({"kind": "recovery_begin", **common}) + "\n").encode("ascii")
        end = (META_PREFIX + canonical({"kind": "recovery_end", **common}) + "\n").encode("ascii")
        output = begin + b"".join(lines) + end
        require(len(output) < MAX_PARTITION_BYTES, "PARTITION_LOG_LIMIT")
        outputs.append(output)
    # All files, original pins, record orders 和 all four output sizes passed before any evidence is printed.
    sys.stdout.buffer.write(outputs[partition])
    sys.stdout.buffer.flush()

def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "RECOVERY_REPOSITORY_BRANCH")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")) is not None,
            "RECOVERY_HEAD")
    require(os.environ.get("GITHUB_RUN_ID", "").isdigit()
            and os.environ.get("GITHUB_RUN_ATTEMPT", "").isdigit(), "RECOVERY_RUN")
    require(len(sys.argv) == 2 and sys.argv[1] in ("0", "1", "2", "3"), "PARTITION_ARGUMENT")
    token = os.environ.get("P196_RECOVERY_TOKEN", "")
    require(bool(token) and "\r" not in token and "\n" not in token, "RECOVERY_TOKEN_REQUIRED")
    authenticate_metadata(token)
    archive = artifact_download(token)
    files, rows = original_files(archive)
    emit_partition(files, rows, int(sys.argv[1]))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Exception strings/tracebacks may contain signed URLs. Print only controlled codes.
        code = str(error) if isinstance(error, RecoveryError) else "UNEXPECTED_RECOVERY_FAILURE"
        print(META_PREFIX + canonical({
            "kind": "recovery_failed", "execution_kind": "ORIGINAL_ARTIFACT_RECOVERY_ONLY",
            "error_type": type(error).__name__, "code": code,
            "native_acceptance_interpreted": False}), flush=True)
        sys.exit(1)
