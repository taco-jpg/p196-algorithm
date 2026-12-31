#!/usr/bin/env python3
"""Extract two existing original evidence archives. No Lean or project execution."""
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import resource
import signal
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
PREFIX = "research/checkpoints/ffba-left-tail-verified52/root361-original-template-evidence01"
WORKFLOW = ".github/workflows/ffba-original-template-evidence01.yml"
ORIGINAL_RUN = 52952057812
ORIGINAL_JOB = 163943894537
ORIGINAL_HEAD = "044c041cc1064a9834766319ee1a577fc4da761a"
ORIGINAL_MANIFEST = "63a6b86fb6fb2d0da3bd05b43d44416091917e81"
SOURCE = {"bytes": 31470, "git_blob": "75326d41c3f3d568cc32e86bc9aa5cdeb5f3e49d",
          "sha256": "76ad132fec23f9da8733f72a6baf22c3dbfe68d402a8165766bd8d163549d2ed"}
MODULE = "P196.SaturatedProfile.TemplateStep"
ARTIFACTS = [
    {
        "id": 18323558401,
        "name": "ffba-carry-original-runs-fresh-52952057812-target003-result",
        "bytes": 12692,
        "sha256": "f675ea46e69b1cabf66a772cf8feffabedd9bf9221fa77bf4d679c0121adb3e8",
        "member": "target003-result.tar.gz",
        "role": "result"
    },
    {
        "id": 18324366945,
        "name": "ffba-carry-original-runs-fresh-52952057812-target003-compile",
        "bytes": 752928,
        "sha256": "8990dc0d8b12d52e1a09944a963da2445ce4e5c6d4e84d6186d6687f6d42f9da",
        "member": "target003-compile.tar.gz",
        "role": "compile"
    }
]
LIMITS = {"deadline_seconds": 180, "request_seconds": 45, "network_requests": 9,
          "api_requests": 7, "json_bytes": 1048576, "tar_bytes": 16777216,
          "member_bytes": 8388608, "tar_members": 32, "output_bytes": 16777216,
          "chunk_bytes": 3072, "address_space_bytes": 2147483648, "cpu_seconds": 150}
START = time.monotonic()
NETWORK = 0
API_READS = 0
OUTPUT = 0
BLOCKED = None
COLLECTED = []
RESULT_RECEIPT = None

class EvidenceError(Exception):
    pass

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

OPENER = urllib.request.build_opener(NoRedirect())

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def require(ok, label):
    if not ok:
        raise EvidenceError(label)

def emit(record, final=False):
    global OUTPUT
    line = json.dumps(record, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    size = len(line.encode()) + 1
    ceiling = LIMITS["output_bytes"] if final else LIMITS["output_bytes"] - 16384
    require(OUTPUT + size <= ceiling, "Bounded evidence output limit")
    OUTPUT += size
    print(line, flush=True)

def emit_file(label, data, artifact_id, member=None):
    ident = identity(data)
    chunk_size = LIMITS["chunk_bytes"]
    count = (len(data) + chunk_size - 1) // chunk_size
    emit({"record": "FFBA_ORIGINAL_FILE_BEGIN_V1", "label": label,
          "artifact_id": artifact_id, "member": member, "identity": ident,
          "encoding": "base64", "parts": count})
    for part in range(count):
        raw = data[part * chunk_size:(part + 1) * chunk_size]
        emit({"record": "FFBA_ORIGINAL_FILE_PART_V1", "label": label, "part": part,
              "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "base64": base64.b64encode(raw).decode("ascii")})
    emit({"record": "FFBA_ORIGINAL_FILE_END_V1", "label": label,
          "identity": ident, "parts": count})

def remaining():
    value = LIMITS["deadline_seconds"] - (time.monotonic() - START)
    require(value > 0, "Aggregate evidence-read deadline")
    return min(float(LIMITS["request_seconds"]), value)

def response(url, authenticated, label, limit, redirect=False):
    global NETWORK, API_READS, BLOCKED
    require(BLOCKED is None, "Network stopped after original operation HTTP failure")
    require(NETWORK < LIMITS["network_requests"], "Network request budget")
    parts = urllib.parse.urlsplit(url)
    require(parts.scheme == "https" and not parts.username and not parts.password, "HTTPS target")
    headers = {"User-Agent": "ffba-original-evidence-reader", "Accept": "application/vnd.github+json"}
    if authenticated:
        require(url.startswith(API + "/"), "Authenticated URL outside exact repository")
        require(API_READS < LIMITS["api_requests"], "API read budget")
        API_READS += 1
        headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
        headers["X-GitHub-Api-Version"] = "2022-11-28"
    else:
        host = (parts.hostname or "").lower()
        allowed = (host.endswith(".blob.core.windows.net") or
                   host.endswith(".actions.githubusercontent.com") or
                   host.endswith(".githubusercontent.com") or
                   host.endswith(".s3.amazonaws.com") or
                   (".s3." in host and host.endswith(".amazonaws.com")))
        require(allowed, "Unexpected anonymous artifact host")
        headers = {"User-Agent": "ffba-original-evidence-reader"}
    NETWORK += 1
    request = urllib.request.Request(url, headers=headers, method="GET")
    try:
        with OPENER.open(request, timeout=remaining()) as opened:
            require(opened.status == 200, label + ": unexpected response status")
            value = opened.read(limit + 1)
            require(len(value) <= limit, label + ": response size limit")
            return value, None
    except urllib.error.HTTPError as error:
        code = error.code
        if redirect and code in (302, 303, 307, 308):
            location = error.headers.get("Location")
            error.close()
            require(bool(location), label + ": missing artifact redirect")
            return None, location
        BLOCKED = {"label": label, "http_status": code,
                   "retry_after": error.headers.get("Retry-After"),
                   "policy": "STOP_NO_RETRY_NO_ALTERNATE_CREDENTIAL"}
        error.close()
        raise EvidenceError(label + ": actual HTTP failure " + str(code)) from None
    except (urllib.error.URLError, TimeoutError, OSError) as error:
        raise EvidenceError(label + ": transport exception " + type(error).__name__) from None

def api_json(path, label):
    data, redirect = response(API + path, True, label, LIMITS["json_bytes"])
    require(redirect is None, label + ": JSON redirect forbidden")
    return json.loads(data)

def safe_name(name):
    require(name and not name.startswith("/") and "\\" not in name and "\0" not in name,
            "Unsafe original archive name")
    parts = name.split("/")
    require(all(part not in ("", ".", "..") for part in parts), "Unsafe archive components")
    return name

def unpack(spec, outer):
    with zipfile.ZipFile(io.BytesIO(outer)) as archive:
        files = [info for info in archive.infolist() if not info.is_dir()]
        require(len(files) == 1, "Original outer ZIP must have one file")
        info = files[0]
        safe_name(info.filename)
        require(info.filename == spec["member"] or info.filename.endswith("/" + spec["member"]),
                "Original inner archive name")
        mode = (info.external_attr >> 16) & 0o170000
        require(mode in (0, 0o100000) and not info.flag_bits & 1, "ZIP link or encryption forbidden")
        require(info.file_size <= LIMITS["tar_bytes"], "Inner archive size limit")
        inner = archive.read(info)
    with gzip.GzipFile(fileobj=io.BytesIO(inner)) as compressed:
        tar_bytes = compressed.read(LIMITS["tar_bytes"] + 1)
    require(len(tar_bytes) <= LIMITS["tar_bytes"], "Expanded tar limit")
    extracted = {}
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as archive:
        members = archive.getmembers()
        require(len(members) <= LIMITS["tar_members"], "Tar member count limit")
        for item in members:
            name = safe_name(item.name)
            require(item.isfile() and not item.issym() and not item.islnk(), "Nonregular tar member")
            require(name not in extracted, "Duplicate original tar member")
            require(0 <= item.size <= LIMITS["member_bytes"], "Tar member size limit")
            stream = archive.extractfile(item)
            require(stream is not None, "Missing tar member bytes")
            data = stream.read(LIMITS["member_bytes"] + 1)
            require(len(data) == item.size, "Tar member length mismatch")
            extracted[name] = data
    return identity(inner), extracted

def receipt_binding(receipt):
    require(receipt["module"] == MODULE and receipt["source"] == SOURCE, "Original receipt source binding")
    require(receipt["input_manifest"]["git_blob"] == ORIGINAL_MANIFEST, "Original receipt manifest")
    require(receipt["source_commit"] == ORIGINAL_HEAD, "Original receipt head")
    entry = receipt["original_entry"]
    require(str(entry["run_id"]) == str(ORIGINAL_RUN) and entry["attempt"] == 1
            and entry["head"] == ORIGINAL_HEAD, "Original entry binding")

def inspect(spec, files):
    global RESULT_RECEIPT
    required = "complete_receipt.json" if spec["role"] == "result" else "compile_receipt.json"
    require(required in files, "Original receipt missing")
    receipt = json.loads(files[required].decode("utf-8"))
    receipt_binding(receipt)
    stage_labels = {"compile": "target003-compile",
                    "official_checker": "target003-official-checker",
                    "imported_axiom_audit": "target003-imported-audit"}
    stages = receipt.get("stages", {})
    require("compile" in stages and set(stages) <= set(stage_labels),
            "Unexpected original stage names")
    if spec["role"] == "result":
        for stage_name, stage in stages.items():
            require(stage["label"] == stage_labels[stage_name], "Original stage label")
            for stream in ("stdout", "stderr"):
                name = "logs/" + stage["label"] + "." + stream + ".txt"
                require(name in files and identity(files[name]) == stage[stream + "_identity"],
                        "Original result stream identity")
        if receipt.get("imported_audit_source_utf8") is not None:
            require("imported_audit.lean" in files
                    and files["imported_audit.lean"] == receipt["imported_audit_source_utf8"].encode("utf-8"),
                    "Original imported audit text")
        RESULT_RECEIPT = receipt
    else:
        source_name = "source/P196/SaturatedProfile/TemplateStep.lean"
        object_name = "object/P196/SaturatedProfile/TemplateStep.olean"
        require(source_name in files and identity(files[source_name]) == SOURCE,
                "Original compile source identity")
        require(RESULT_RECEIPT is not None, "Result receipt must precede compile object")
        expected_object = RESULT_RECEIPT.get("object")
        require(receipt.get("object") == expected_object, "Original receipt object consistency")
        if expected_object is not None:
            require(object_name in files and identity(files[object_name]) == expected_object,
                    "Same original object identity")
        else:
            require(object_name not in files, "Unexpected unrecorded original object")
        require(receipt["stages"]["compile"]["label"] == stage_labels["compile"],
                "Original compile label")
        require(receipt["stages"]["compile"]["stdout_identity"] == identity(files["compile.stdout.txt"])
                and receipt["stages"]["compile"]["stderr_identity"] == identity(files["compile.stderr.txt"]),
                "Original compile stream identity")
    emit({"record": "FFBA_ORIGINAL_RECEIPT_FIELDS_V1", "artifact_id": spec["id"],
          "receipt_member": required, "receipt_identity": identity(files[required]),
          "literal_status": receipt.get("status"),
          "literal_verification_status": receipt.get("verification_status"),
          "object": receipt.get("object"),
          "stages": {name: {"exit_code": stage.get("exit_code"),
                            "process_created": stage.get("process_created"),
                            "elapsed_seconds": stage.get("elapsed_seconds")}
                     for name, stage in stages.items()},
          "stage_presence": {name: name in stages for name in stage_labels},
          "inline_axiom_audit": receipt.get("inline_axiom_audit"),
          "imported_axiom_audit": receipt.get("imported_axiom_audit"),
          "imported_api_type_checks": receipt.get("imported_api_type_checks"),
          "collector_verification_promotion": False,
          "collector_compiler_invocations": 0})

def preflight():
    require(len(sys.argv) == 3, "Manifest and ACTIVATE paths required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/main"
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Original push attempt only")
    manifest_bytes = Path(sys.argv[1]).read_bytes()
    manifest = json.loads(manifest_bytes)
    activation_bytes = Path(sys.argv[2]).read_bytes()
    activation = json.loads(activation_bytes)
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(manifest["status"] == "ROOT_FROZEN_EVIDENCE_ONLY", "Unfrozen evidence operation")
    require(manifest["limits"] == LIMITS and manifest["artifacts"] == ARTIFACTS, "Changed finite evidence scope")
    require(manifest["original_run"] == {"id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB,
                                       "head": ORIGINAL_HEAD, "attempt": 1}, "Changed original run")
    require(manifest["source"] == SOURCE and manifest["prefix"] == PREFIX, "Changed source or prefix")
    require(identity(Path(__file__).read_bytes()) == manifest["controller"], "Controller identity")
    require(identity(Path(WORKFLOW).read_bytes()) == manifest["workflow"], "Workflow identity")
    require(activation["status"] == "ACTIVATE_EVIDENCE_EXTRACTION_ONLY"
            and activation["manifest"] == identity(manifest_bytes), "Activation manifest binding")
    require(activation["project_source_entries"] == 0
            and activation["original_run_id"] == ORIGINAL_RUN, "No project entry permission")
    require(event["after"] == os.environ["GITHUB_SHA"]
            and event["before"] == activation["static_parent"], "ACTIVATE parent binding")
    current = api_json("/commits/" + os.environ["GITHUB_SHA"], "activation-commit")
    require(current["sha"] == os.environ["GITHUB_SHA"]
            and len(current["parents"]) == 1
            and current["parents"][0]["sha"] == activation["static_parent"],
            "Exact activation commit and sole parent required")
    files = current.get("files", [])
    require(len(files) == 1 and files[0]["filename"] == PREFIX + "/ACTIVATE.json"
            and files[0]["status"] == "added"
            and files[0]["sha"] == identity(activation_bytes)["git_blob"],
            "One added exact ACTIVATE blob required")
    return identity(manifest_bytes)

def main():
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    manifest_id = preflight()
    emit({"record": "FFBA_EVIDENCE_ONLY_START_V1", "collector_run": os.environ["GITHUB_RUN_ID"],
          "collector_head": os.environ["GITHUB_SHA"], "manifest": manifest_id,
          "original_run": ORIGINAL_RUN, "source": SOURCE, "project_source_entries": 0,
          "original_uploader_message": "Uploader authorization/rate block; no further network publication",
          "original_underlying_http_status": "UNOBSERVED"})
    original = api_json("/actions/runs/" + str(ORIGINAL_RUN), "original-run")
    require(original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1
            and original["status"] == "completed" and original["conclusion"] == "failure",
            "Original terminal run mismatch")
    job = api_json("/actions/jobs/" + str(ORIGINAL_JOB), "original-job")
    require(job["run_id"] == ORIGINAL_RUN and job["head_sha"] == ORIGINAL_HEAD
            and job["status"] == "completed", "Original job mismatch")
    for spec in ARTIFACTS:
        metadata = api_json("/actions/artifacts/" + str(spec["id"]), "artifact-metadata-" + str(spec["id"]))
        require(metadata["id"] == spec["id"] and metadata["name"] == spec["name"]
                and metadata["size_in_bytes"] == spec["bytes"]
                and metadata["digest"] == "sha256:" + spec["sha256"] and not metadata["expired"],
                "Original artifact identity mismatch")
        require(metadata["workflow_run"]["id"] == ORIGINAL_RUN
                and metadata["workflow_run"]["head_sha"] == ORIGINAL_HEAD, "Original artifact run mismatch")
        outer, location = response(API + "/actions/artifacts/" + str(spec["id"]) + "/zip",
                                   True, "artifact-download-" + str(spec["id"]), spec["bytes"], True)
        if location is not None:
            outer, unexpected = response(location, False, "artifact-bytes-" + str(spec["id"]), spec["bytes"])
            require(unexpected is None, "Second artifact redirect forbidden")
        require(len(outer) == spec["bytes"] and hashlib.sha256(outer).hexdigest() == spec["sha256"],
                "Original outer archive hash mismatch")
        emit_file("archive-" + str(spec["id"]) + ".zip", outer, spec["id"])
        inner_id, files = unpack(spec, outer)
        emit({"record": "FFBA_ORIGINAL_ARCHIVE_INDEX_V1", "artifact_id": spec["id"],
              "outer": identity(outer), "inner_member": spec["member"], "inner": inner_id,
              "members": {name: identity(data) for name, data in files.items()}})
        for name, data in files.items():
            emit_file(str(spec["id"]) + ":" + name, data, spec["id"], name)
        inspect(spec, files)
        COLLECTED.append({"artifact_id": spec["id"], "outer": identity(outer), "inner": inner_id,
                          "members": len(files), "binding": "MATCHED_ORIGINAL"})
    return "ORIGINAL_EVIDENCE_EXTRACTED_NO_PROOF_REEXECUTION"

if __name__ == "__main__":
    status = "EVIDENCE_OPERATION_FAILED"
    error = None
    code = 1
    signal.signal(signal.SIGALRM, signal.SIG_DFL)
    signal.setitimer(signal.ITIMER_REAL,
                     max(0.001, LIMITS["deadline_seconds"] - (time.monotonic() - START)))
    try:
        status = main()
        code = 0
    except Exception as failure:
        error = {"type": type(failure).__name__,
                 "message": str(failure) if isinstance(failure, EvidenceError) else "Non-network parsing exception"}
    finally:
        emit({"record": "FFBA_EVIDENCE_ONLY_FINAL_V1", "status": status, "error": error,
              "collected": COLLECTED, "observed_new_operation_http_failure": BLOCKED,
              "network_requests": NETWORK, "api_requests": API_READS,
              "elapsed_seconds": time.monotonic() - START, "project_source_entries": 0,
              "compiler_calls": 0, "checker_calls": 0, "provider_replays": 0,
              "network_writes": 0, "artifact_uploads": 0, "ref_or_main_mutations": 0}, final=True)
    raise SystemExit(code)
