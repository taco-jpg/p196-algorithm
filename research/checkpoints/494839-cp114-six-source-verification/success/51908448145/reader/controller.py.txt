#!/usr/bin/env python3
"""One read-only acquisition of the exact successful remaining-two original evidence."""
import base64
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import resource
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "evidence"
MARKER = "P196_CP114_DATA_INTAKE_RECORD="
LOG_BYTES = 0
ACQUISITION = {}
CFG = {}
OWNED_OUTPUT = False

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(data):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def dump(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def save_json(name, value):
    data = dump(value)
    path = OUT / name
    temporary = path.with_name(path.name + ".pending")
    temporary.write_bytes(data)
    os.replace(temporary, path)
    return data

def emit(kind, name, data):
    global LOG_BYTES
    require(len(data) <= 262144, "record raw-byte bound")
    record = {"kind": kind, "name": name, "pin": pin(data),
              "base64": base64.b64encode(data).decode("ascii")}
    line = MARKER + json.dumps(record, sort_keys=True, separators=(",", ":"))
    LOG_BYTES += len(line.encode()) + 1
    require(LOG_BYTES <= 16 * 1024 * 1024, "complete log-record bound")
    print(line, flush=True)

def member_name(name):
    require(isinstance(name, str) and 0 < len(name) <= 600, "member-name bound")
    require("\\" not in name and "\0" not in name and ":" not in name, "member-name characters")
    require(not name.startswith("/") and not name.endswith("/"), "regular member path")
    bits = name.split("/")
    require(all(x not in ("", ".", "..") for x in bits), "member path traversal")
    allowed = ("p196-cp114-six-source-fixtures/", "p196-cp114-six-source-control/",
               "p196-cp114-six-source-evidence/", "p196-cp114-six-source-work/new-lib/")
    require(name.startswith(allowed), "member outside original upload scope")
    require(str(PurePosixPath(name)) == name, "member path normalization")
    return name

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("unexpected metadata redirect")

class ArtifactRedirect(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.count = 0
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        self.count += 1
        parsed = urllib.parse.urlparse(newurl)
        host = (parsed.hostname or "").lower()
        allowed = (host == "api.github.com" or host.endswith(".blob.core.windows.net")
                   or host.endswith(".actions.githubusercontent.com")
                   or host.endswith(".s3.amazonaws.com")
                   or host.endswith(".githubusercontent.com"))
        require(self.count <= 3 and parsed.scheme == "https" and allowed
                and parsed.username is None and parsed.password is None,
                "artifact redirect boundary")
        # A storage redirect never receives the GitHub authorization header.
        return urllib.request.Request(newurl, headers={"User-Agent": "p196-read-only-evidence-intake",
                                                       "Accept": "application/octet-stream"})

def request(path, limit, artifact=False):
    require(path.startswith("/") and "://" not in path and "\n" not in path, "API path")
    url = "https://api.github.com/repos/" + CFG["repository"] + path
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
               "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "p196-read-only-evidence-intake"}
    handler = ArtifactRedirect() if artifact else NoRedirect()
    opener = urllib.request.build_opener(handler)
    req = urllib.request.Request(url, headers=headers)
    try:
        with opener.open(req, timeout=30) as response:
            require(response.status == 200, "unexpected HTTP status")
            data = response.read(limit + 1)
            require(len(data) <= limit, "HTTP response bound")
            return data
    except urllib.error.HTTPError as exc:
        raise RuntimeError("HTTP status " + str(exc.code)) from None
    except urllib.error.URLError:
        raise RuntimeError("HTTP transport failed; no automatic retry") from None

def metadata(path, name):
    data = request(path, 512 * 1024)
    value = json.loads(data)
    (OUT / name).write_bytes(data)
    return value

def check_context():
    require(CFG["schema"] == "p196-cp114-original-artifact-data-intake-inputs-v1", "configuration schema")
    require(CFG["ready"] is True, "inert configuration")
    require(os.environ.get("GITHUB_REPOSITORY") == CFG["repository"], "repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push only")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + CFG["branch"], "dedicated branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeated reader run refused")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            CFG["repository"] + "/" + CFG["workflow"] + "@refs/heads/" + CFG["branch"],
            "workflow identity")
    require(os.environ.get("GITHUB_RUN_ID") != str(CFG["original"]["run_id"]), "distinct data-only run")
    require(bool(os.environ.get("GH_TOKEN")), "read-only token absent")
    require(pin(Path(__file__).read_bytes()) == CFG["controller"], "controller bytes")
    require(CFG["limits"] == {"wall_seconds": 300, "address_space_bytes": 2147483648,
            "cpu_seconds": 120, "archive_bytes": 8388608, "members": 256,
            "member_bytes": 4194304, "total_member_bytes": 16777216,
            "base64_log_bytes": 16777216, "part_bytes": 262144}, "fixed bounds")

def authenticate_metadata():
    reader_path = "/actions/workflows/" + CFG["workflow"].rsplit("/", 1)[-1] + "/runs?branch="
    reader_path += urllib.parse.quote(CFG["branch"], safe="") + "&event=push&per_page=100"
    readers = metadata(reader_path, "READER_RUNS.json")
    require(readers["total_count"] == 1 and len(readers["workflow_runs"]) == 1,
            "a prior data-only reader run exists")
    current_reader = readers["workflow_runs"][0]
    require(str(current_reader["id"]) == os.environ["GITHUB_RUN_ID"]
            and current_reader["head_sha"] == os.environ["GITHUB_SHA"]
            and current_reader["run_attempt"] == 1, "first reader-run identity")
    original = CFG["original"]
    run = metadata("/actions/runs/" + str(original["run_id"]), "ORIGINAL_RUN.json")
    require(run["id"] == original["run_id"] and run["head_sha"] == original["head_sha"]
            and run["run_attempt"] == 1 and run["status"] == "completed"
            and run["conclusion"] == "success" and run["path"] == original["workflow"],
            "original run identity")
    require(run["head_branch"] == original["branch"], "original branch")
    job = metadata("/actions/jobs/" + str(original["job_id"]), "ORIGINAL_JOB.json")
    require(job["id"] == original["job_id"] and job["run_id"] == original["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "success", "original job")
    steps = {row["name"]: row for row in job["steps"]}
    for name in original["successful_steps"]:
        require(steps.get(name, {}).get("conclusion") == "success", "original successful step")
    artifact = metadata("/actions/artifacts/" + str(original["artifact_id"]), "ORIGINAL_ARTIFACT.json")
    require(artifact["id"] == original["artifact_id"] and artifact["name"] == original["artifact_name"]
            and artifact["size_in_bytes"] == original["zip"]["bytes"] and artifact["expired"] is False
            and artifact["digest"] == "sha256:" + original["zip"]["sha256"], "original artifact identity")
    require(artifact["workflow_run"]["id"] == original["run_id"]
            and artifact["workflow_run"]["head_sha"] == original["head_sha"], "artifact run binding")

def acquire_once():
    require(ACQUISITION["original_acquisition_attempts"] == 0, "second acquisition refused")
    ACQUISITION["original_acquisition_attempts"] = 1
    ACQUISITION["status"] = "ORIGINAL_DOWNLOAD_STARTED"
    save_json("ACQUISITION.json", ACQUISITION)
    data = request("/actions/artifacts/" + str(CFG["original"]["artifact_id"]) + "/zip",
                   CFG["limits"]["archive_bytes"], artifact=True)
    (OUT / "original.zip").write_bytes(data)
    identity = pin(data)
    require(identity["bytes"] == CFG["original"]["zip"]["bytes"]
            and identity["sha256"] == CFG["original"]["zip"]["sha256"], "original ZIP bytes")
    ACQUISITION["zip"] = identity
    ACQUISITION["status"] = "ORIGINAL_ZIP_AUTHENTICATED"
    save_json("ACQUISITION.json", ACQUISITION)
    return data

def inspect_once(data):
    require(ACQUISITION["original_zip_opens"] == 0, "second original ZIP open refused")
    ACQUISITION["original_zip_opens"] = 1
    save_json("ACQUISITION.json", ACQUISITION)
    rows, selected, seen = [], {}, set()
    total = 0
    with zipfile.ZipFile(io.BytesIO(data), "r") as archive:
        infos = archive.infolist()
        require(0 < len(infos) <= CFG["limits"]["members"], "ZIP entry count")
        for info in infos:
            name = member_name(info.filename)
            require(name not in seen, "duplicate ZIP member")
            seen.add(name)
            mode = info.external_attr >> 16
            require(not info.is_dir() and (stat.S_IFMT(mode) in (0, stat.S_IFREG)),
                    "non-regular ZIP member")
            require(not (info.flag_bits & 1), "encrypted ZIP member")
            require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP compression")
            require(0 <= info.file_size <= CFG["limits"]["member_bytes"], "member-size bound")
            total += info.file_size
            require(total <= CFG["limits"]["total_member_bytes"], "total member bound")
            with archive.open(info, "r") as stream:
                member = stream.read(info.file_size + 1)
            require(len(member) == info.file_size, "exact member length")
            identity = pin(member)
            rows.append({"path": name, "zip_crc32": info.CRC, "zip_mode": mode, **identity})
            if name in CFG["expected_members"]:
                require(identity == CFG["expected_members"][name], "expected member bytes: " + name)
                selected[name] = member
    require(set(selected) == set(CFG["expected_members"]), "missing exact expected members")
    new_members = {name for name in seen if name.startswith("p196-cp114-six-source-work/new-lib/")}
    require(new_members == set(CFG["new_library_members"]), "only two original successful outputs")
    result = json.loads(selected[CFG["result_path"]])
    require(result["schema"] == "p196-cp114-remaining-two-verification-result-v1"
            and result["status"] == "TWO_REMAINING_SOURCE_OFFICIAL_VERIFICATION_PASS"
            and result["activation"]["commit"] == CFG["original"]["head_sha"]
            and result["activation"]["run_id"] == str(CFG["original"]["run_id"])
            and result["native_invocations"] == 2 and result["official_subjects"] == 2
            and result["restored_original_count"] == 223
            and result["restored_prior_official_success_count"] == 4, "exact native result")
    require(result["successful_subjects"] == CFG["successful_subjects"], "two successes")
    require(result["ledger_changed"] is False and result["canonical_acceptance"] is False
            and result["old_source_compiles"] == 0 and result["old_proof_replays"] == 0
            and result["old_kernel_object_keys_recomputed"] == 0, "original native boundary")
    require(result["subjects"] == CFG["original_subject_records"], "complete original subject records")
    manifest = {"schema": "p196-cp114-original-artifact-member-manifest-v1",
                "original": CFG["original"], "zip": ACQUISITION["zip"],
                "files": rows, "file_count": len(rows), "file_bytes": total,
                "original_acquisition_attempts": 1, "original_zip_opens": 1,
                "inner_opens": 0, "native_invocations": 0}
    return selected, manifest

def main():
    global CFG, ACQUISITION, OWNED_OUTPUT
    os.umask(0o077)
    CFG = json.loads((ROOT / "INPUTS.json").read_bytes())
    OUT.mkdir(exist_ok=False)
    OWNED_OUTPUT = True
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024 * 1024, 64 * 1024 * 1024))
    check_context()
    ACQUISITION = {"schema": "p196-cp114-single-original-artifact-acquisition-v1",
                   "status": "AUTHENTICATING_METADATA", "original": CFG["original"],
                   "reader_run_id": os.environ["GITHUB_RUN_ID"],
                   "reader_run_attempt": 1, "reader_commit": os.environ["GITHUB_SHA"],
                   "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                   "original_acquisition_attempts": 0, "original_zip_opens": 0,
                   "inner_opens": 0, "native_invocations": 0, "old_proof_replays": 0,
                   "kernel_object_keys_recomputed": 0, "ledger_changed": False,
                   "canonical_acceptance": False}
    save_json("ACQUISITION.json", ACQUISITION)
    authenticate_metadata()
    data = acquire_once()
    selected, manifest = inspect_once(data)
    manifest_bytes = save_json("MEMBERS.json", manifest)
    ACQUISITION["status"] = "PASS_DATA_ONLY_EXACT_ORIGINAL_CUSTODY"
    ACQUISITION["ended_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    ACQUISITION["member_manifest"] = pin(manifest_bytes)
    ACQUISITION["selected_records"] = [
        {"path": name, **pin(selected[name])} for name in CFG["emit_members"]]
    ACQUISITION["selected_member_parts"] = []
    for number, name in enumerate(CFG["emit_members"]):
        member = selected[name]
        require(len(member) > 0, "selected original member is empty")
        parts = []
        for offset in range(0, len(member), CFG["limits"]["part_bytes"]):
            part = member[offset:offset + CFG["limits"]["part_bytes"]]
            parts.append({"part": len(parts), "offset": offset, **pin(part)})
        ACQUISITION["selected_member_parts"].append({
            "selected_index": number, "path": name, "whole": pin(member), "parts": parts})
    ACQUISITION["zip_parts"] = []
    for offset in range(0, len(data), CFG["limits"]["part_bytes"]):
        part = data[offset:offset + CFG["limits"]["part_bytes"]]
        ACQUISITION["zip_parts"].append({"part": len(ACQUISITION["zip_parts"]),
                                        "offset": offset, **pin(part)})
    receipt = save_json("ACQUISITION.json", ACQUISITION)
    # Exact original objects and stdout are copied; no proof code is executed.
    for row in ACQUISITION["selected_member_parts"]:
        number, name = row["selected_index"], row["path"]
        (OUT / ("selected-" + str(number) + ".bin")).write_bytes(selected[name])
        for part in row["parts"]:
            payload = selected[name][part["offset"]:part["offset"] + part["bytes"]]
            emit("selected-original-member-part",
                 str(number).zfill(3) + "/" + str(part["part"]).zfill(3) + ".bin", payload)
    emit("member-manifest", "MEMBERS.json", manifest_bytes)
    emit("acquisition-receipt", "ACQUISITION.json", receipt)
    for row in ACQUISITION["zip_parts"]:
        part = data[row["offset"]:row["offset"] + row["bytes"]]
        emit("opaque-original-zip-part", str(row["part"]).zfill(3) + ".bin", part)
    print("P196_CP114_DATA_INTAKE_COMPLETE=PASS", flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as exc:
        if OWNED_OUTPUT and OUT.is_dir():
            ACQUISITION["status"] = "FAILED_WITH_ORIGINAL_STATE_PRESERVED"
            ACQUISITION["error_type"] = type(exc).__name__
            # No signed URL, token or exception request object is serialized.
            ACQUISITION["error"] = str(exc)[:1000] if isinstance(exc, RuntimeError) else type(exc).__name__
            raw = save_json("ACQUISITION.json", ACQUISITION)
            try:
                emit("acquisition-failure", "ACQUISITION.json", raw)
            except BaseException:
                pass
        raise SystemExit(1)
