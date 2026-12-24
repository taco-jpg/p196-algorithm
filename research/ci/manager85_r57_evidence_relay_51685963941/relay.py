#!/usr/bin/env python3
"""Read-only, exact-artifact transport. No proof or repository operations."""
import argparse
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

SCHEMA = "manager85-original-evidence-relay-v1"
REPOSITORY = "taco-jpg/p196-algorithm"
SOURCE_RUN = 51685963941
SOURCE_JOB = 159772480554
SOURCE_ARTIFACT = 17808028835
SOURCE_HEAD = "eb476b243c6cafe84bf54c3945cae7e2b42caeb5"
RELAY_BRANCH = "research/manager85-r57-evidence-relay-51685963941"
API = "https://api.github.com"
MIB = 1024 * 1024
CHUNK = MIB
LIMIT = 150 * MIB
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
SHA1 = re.compile(r"[0-9a-f]{40}\Z")
STAGE = "initialization"

class RelayFailure(Exception):
    pass

def need(condition, code):
    if not condition:
        raise RelayFailure(code)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(RelayFailure("JSON_NONFINITE")))

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()

def atomic(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary = tempfile.mkstemp(prefix="." + path.name + ".", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)

def save(path, value):
    atomic(path, json_bytes(value))

def relative(name):
    need(isinstance(name, str) and name and len(name) <= 4096, "INVALID_MEMBER_NAME")
    need(not name.startswith("/") and "\\" not in name and ":" not in name
         and "\x00" not in name and all(ord(c) >= 32 and ord(c) != 127 for c in name),
         "UNSAFE_MEMBER_NAME")
    need(all(part not in ("", ".", "..") for part in name.split("/")), "UNSAFE_MEMBER_COMPONENT")
    return name

def row_for(name, raw):
    return {"path": name, "bytes": len(raw), "sha256": sha(raw)}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def opener():
    # No proxy credentials or redirect policy are inherited from the host.
    return urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())

def api_request(path, token):
    need(path.startswith("/repos/" + REPOSITORY + "/") and "?" not in path,
         "UNEXPECTED_API_PATH")
    return urllib.request.Request(API + path, method="GET", headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "manager85-exact-evidence-relay",
    })

def api_json(path, token, destination):
    try:
        with opener().open(api_request(path, token), timeout=60) as response:
            need(response.status == 200, "API_STATUS_NOT_200")
            raw = response.read(2 * MIB + 1)
            need(len(raw) <= 2 * MIB, "API_RESPONSE_EXCEEDS_BOUND")
    except urllib.error.HTTPError as error:
        raise RelayFailure("API_HTTP_" + str(error.code)) from None
    atomic(destination, raw)
    return decode(raw), row_for(destination.name, raw)

def authenticate(m, token, meta):
    global STAGE
    STAGE = "authenticate-source"
    prefix = "/repos/" + REPOSITORY + "/actions/"
    run, run_row = api_json(prefix + "runs/" + str(SOURCE_RUN), token, meta / "source-run.json")
    job, job_row = api_json(prefix + "jobs/" + str(SOURCE_JOB), token, meta / "source-job.json")
    artifact, artifact_row = api_json(prefix + "artifacts/" + str(SOURCE_ARTIFACT), token,
                                    meta / "source-artifact.json")
    source = m["source"]
    need(run["id"] == SOURCE_RUN and run["head_sha"] == SOURCE_HEAD
         and run["run_attempt"] == 1 and run["status"] == "completed"
         and run["conclusion"] == "success"
         and run["repository"]["id"] == source["repository_id"]
         and run["repository"]["full_name"] == REPOSITORY
         and run["head_repository"]["id"] == source["repository_id"]
         and run["head_branch"] == source["head_branch"]
         and run["path"] == source["workflow_path"]
         and run["workflow_id"] == source["workflow_id"], "SOURCE_RUN_IDENTITY_OR_SUCCESS_MISMATCH")
    need(job["id"] == SOURCE_JOB and job["run_id"] == SOURCE_RUN
         and job["status"] == "completed" and job["conclusion"] == "success"
         and job["name"] == "integration", "SOURCE_JOB_IDENTITY_OR_SUCCESS_MISMATCH")
    optional_job_fields = {}
    for key, expected in (("run_attempt", 1), ("head_sha", SOURCE_HEAD),
                          ("head_branch", source["head_branch"])):
        if key in job:
            need(job[key] == expected, "SOURCE_JOB_OPTIONAL_IDENTITY_MISMATCH")
            optional_job_fields[key] = job[key]
    a = source["artifact"]
    need(artifact["id"] == SOURCE_ARTIFACT and artifact["name"] == a["name"]
         and artifact["size_in_bytes"] == a["bytes"]
         and artifact["digest"] == "sha256:" + a["sha256"]
         and artifact["expired"] is False, "SOURCE_ARTIFACT_IDENTITY_MISMATCH")
    linked = artifact["workflow_run"]
    need(linked["id"] == SOURCE_RUN and linked["head_sha"] == SOURCE_HEAD
         and linked["repository_id"] == source["repository_id"]
         and linked["head_repository_id"] == source["repository_id"]
         and linked["head_branch"] == source["head_branch"], "ARTIFACT_SOURCE_RUN_MISMATCH")
    expected_url = API + prefix + "artifacts/" + str(SOURCE_ARTIFACT)
    need(artifact["url"] == expected_url and artifact["archive_download_url"] == expected_url + "/zip",
         "ARTIFACT_API_URL_MISMATCH")
    return {"run": run_row, "job": job_row, "artifact": artifact_row,
            "job_optional_identity_fields_present": optional_job_fields,
            "job_attempt_binding": "Exact source run currently has attempt 1; job.run_id matches; any job attempt field also matches."}

def redirect_location(value):
    need(isinstance(value, str) and 0 < len(value) <= 32768, "INVALID_REDIRECT_LOCATION")
    parsed = urllib.parse.urlsplit(value)
    need(parsed.scheme == "https" and parsed.hostname and not parsed.username
         and not parsed.password and not parsed.fragment and parsed.port in (None, 443),
         "UNSAFE_REDIRECT_LOCATION")
    need(not any(ord(c) < 32 or ord(c) == 127 for c in value), "UNSAFE_REDIRECT_CONTROL")
    return parsed.hostname

def download_zip(m, token, destination):
    global STAGE
    STAGE = "stream-original-zip"
    path = "/repos/" + REPOSITORY + "/actions/artifacts/" + str(SOURCE_ARTIFACT) + "/zip"
    original = m["source"]["artifact"]
    deadline = time.monotonic() + 900
    redirects = []
    request = api_request(path, token)
    response = None
    for hop in range(6):
        try:
            response = opener().open(request, timeout=60)
            need(response.status == 200, "ZIP_HTTP_STATUS_NOT_200")
            break
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                raise RelayFailure("ZIP_HTTP_" + str(error.code)) from None
            location = error.headers.get("Location")
            host = redirect_location(location)
            need(hop < 5 and time.monotonic() < deadline, "ZIP_REDIRECT_LIMIT")
            redirects.append({"status": error.code, "host": host, "authorization_forwarded": False})
            # New request, new opener, and NO Authorization header on every redirected hop.
            request = urllib.request.Request(location, method="GET",
                        headers={"User-Agent": "manager85-exact-evidence-relay"})
            error.close()
    need(response is not None, "ZIP_RESPONSE_MISSING")
    digest, total = hashlib.sha256(), 0
    partial = destination.with_suffix(".partial")
    try:
        with response, partial.open("xb") as stream:
            declared = response.headers.get("Content-Length")
            if declared is not None:
                need(declared.isdecimal() and int(declared) == original["bytes"],
                     "ZIP_HTTP_LENGTH_MISMATCH")
            while True:
                need(time.monotonic() < deadline, "ZIP_DOWNLOAD_DEADLINE")
                block = response.read(CHUNK)
                if not block:
                    break
                total += len(block)
                need(total <= original["bytes"], "ZIP_EXCEEDS_PINNED_SIZE")
                digest.update(block)
                stream.write(block)
            stream.flush()
            os.fsync(stream.fileno())
        need(total == original["bytes"] and digest.hexdigest() == original["sha256"],
             "ZIP_SIZE_OR_DIGEST_MISMATCH")
        os.replace(partial, destination)
    finally:
        if partial.exists():
            partial.unlink()
    return {"bytes": total, "sha256": digest.hexdigest(), "redirects": redirects,
            "signed_redirect_urls_retained": False,
            "cross_host_authorization_forwarded": False, "automatic_retries": 0}

def zip_entries(archive):
    infos = archive.infolist()
    need(0 < len(infos) <= 10000, "ZIP_MEMBER_COUNT_BOUND")
    names = set()
    selected = 0
    for info in infos:
        name = relative(info.filename)
        need(info.orig_filename == info.filename, "ZIP_FILENAME_NORMALIZATION")
        need(name not in names, "DUPLICATE_ZIP_MEMBER")
        names.add(name)
        mode = (info.external_attr >> 16) & 0xffff
        need(not info.is_dir() and not (info.external_attr & 0x10)
             and stat.S_IFMT(mode) in (0, stat.S_IFREG), "NONREGULAR_ZIP_MEMBER")
        need(not (info.flag_bits & 1) and info.file_size >= 0
             and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             "UNSUPPORTED_ZIP_MEMBER")
        if name != "candidate.bundle":
            need(info.file_size <= LIMIT, "NONBUNDLE_MEMBER_TOO_LARGE")
            selected += info.file_size
    need("candidate.bundle" in names and "artifact-inventory.json" in names,
         "ORIGINAL_BUNDLE_OR_INVENTORY_MISSING")
    need(selected <= LIMIT, "SELECTED_ORIGINAL_BYTES_EXCEED_150MIB")
    # A file cannot be another file's parent.
    for name in names:
        parts = name.split("/")
        need(all("/".join(parts[:i]) not in names for i in range(1, len(parts))),
             "ZIP_FILE_PARENT_COLLISION")
    return infos, selected

def bundle_header_record(raw):
    need(raw.endswith(b"\n\n") and len(raw) <= MIB, "BUNDLE_HEADER_INCOMPLETE")
    lines = raw[:-2].split(b"\n")
    need(lines[0] in (b"# v2 git bundle", b"# v3 git bundle"), "BUNDLE_MAGIC_MISMATCH")
    prerequisites, references, capabilities = [], [], []
    for line in lines[1:]:
        need(line and b"\r" not in line, "INVALID_BUNDLE_HEADER_LINE")
        if line.startswith(b"@"):
            need(lines[0] == b"# v3 git bundle", "V2_BUNDLE_CAPABILITY")
            capabilities.append({"line_base64": base64.b64encode(line).decode()})
            continue
        value = line[1:] if line.startswith(b"-") else line
        oid, separator, remainder = value.partition(b" ")
        need(separator and re.fullmatch(b"[0-9a-f]{40}", oid), "INVALID_BUNDLE_OBJECT_LINE")
        row = {"object": oid.decode(), "line_base64": base64.b64encode(line).decode(),
               "description_utf8_lossy": remainder.decode("utf-8", errors="replace")}
        (prerequisites if line.startswith(b"-") else references).append(row)
    need(references, "BUNDLE_REFERENCE_LIST_EMPTY")
    need(len({r["object"] for r in prerequisites}) == len(prerequisites),
         "BUNDLE_DUPLICATE_PREREQUISITE")
    return {"raw_header_file": "relaymetadata/candidate.bundle.header",
            "bytes": len(raw), "sha256": sha(raw),
            "complete_header": True, "version_line": lines[0].decode(),
            "prerequisites": prerequisites, "references": references, "capabilities": capabilities,
            "pack_body_retained": False,
            "recovery_requires_original_bundle_or_existing_exact_commit_objects": True}

def inspect_and_copy(m, original_zip, staging):
    global STAGE
    STAGE = "hash-and-preserve-every-member"
    original = staging / "original"
    metadata = staging / "relaymetadata"
    original.mkdir()
    rows, header = [], None
    with zipfile.ZipFile(original_zip, "r") as archive:
        infos, selected_bytes = zip_entries(archive)
        deadline = time.monotonic() + 900
        for info in infos:
            name = info.filename
            retain = name != "candidate.bundle"
            target = original / name
            stream_out = None
            temporary = None
            if retain:
                target.parent.mkdir(parents=True, exist_ok=True)
                fd, temporary = tempfile.mkstemp(prefix="." + target.name + ".", dir=target.parent)
                stream_out = os.fdopen(fd, "wb")
            digest, length, prefix = hashlib.sha256(), 0, bytearray()
            try:
                with archive.open(info, "r") as stream:
                    while True:
                        need(time.monotonic() < deadline, "MEMBER_HASH_DEADLINE")
                        block = stream.read(CHUNK)
                        if not block:
                            break
                        digest.update(block)
                        length += len(block)
                        need(length <= info.file_size, "MEMBER_EXCEEDS_DECLARED_SIZE")
                        if stream_out:
                            stream_out.write(block)
                        elif header is None:
                            prefix.extend(block)
                            marker = prefix.find(b"\n\n")
                            if marker >= 0:
                                need(marker + 2 <= MIB, "BUNDLE_HEADER_TOO_LARGE")
                                header = bytes(prefix[:marker + 2])
                                prefix.clear()
                            else:
                                need(len(prefix) < MIB, "BUNDLE_HEADER_TOO_LARGE")
                need(length == info.file_size, "MEMBER_DECLARED_SIZE_MISMATCH")
                if stream_out:
                    stream_out.flush()
                    os.fsync(stream_out.fileno())
                    stream_out.close()
                    stream_out = None
                    os.replace(temporary, target)
                    temporary = None
            finally:
                if stream_out:
                    stream_out.close()
                if temporary and os.path.exists(temporary):
                    os.unlink(temporary)
            rows.append({"path": name, "bytes": length, "sha256": digest.hexdigest(),
                         "crc32": f"{info.CRC:08x}", "retained": retain,
                         "destination": "original/" + name if retain else None})
    need(header is not None, "BUNDLE_HEADER_NOT_FOUND")
    inventory = decode((original / "artifact-inventory.json").read_bytes())
    need(set(inventory) == {"files", "runtime_binaries_included"}
         and inventory["runtime_binaries_included"] is False
         and isinstance(inventory["files"], list), "ORIGINAL_INVENTORY_SCHEMA")
    declared = {}
    for row in inventory["files"]:
        need(isinstance(row, dict) and set(row) == {"path", "bytes", "sha256"}, "INVENTORY_ROW_SCHEMA")
        name = relative(row["path"])
        need(name not in declared and name != "artifact-inventory.json", "INVENTORY_DUPLICATE_OR_SELF")
        need(type(row["bytes"]) is int and row["bytes"] >= 0
             and isinstance(row["sha256"], str) and SHA256.fullmatch(row["sha256"]),
             "INVENTORY_ROW_VALUE")
        declared[name] = row
    computed = {r["path"]: r for r in rows}
    need(set(declared) == set(computed) - {"artifact-inventory.json"}, "INVENTORY_MEMBER_SET_MISMATCH")
    for name, row in declared.items():
        need(row["bytes"] == computed[name]["bytes"] and row["sha256"] == computed[name]["sha256"],
             "INVENTORY_MEMBER_HASH_OR_SIZE_MISMATCH")
    for pin in m["source"]["frozen_control_files"]:
        need(pin["path"] in computed and computed[pin["path"]]["bytes"] == pin["bytes"]
             and computed[pin["path"]]["sha256"] == pin["sha256"], "FROZEN_SOURCE_CONTROL_MISMATCH")
    need(set(m["required_original_members"]) <= set(computed), "REQUIRED_ORIGINAL_MEMBER_MISSING")
    atomic(metadata / "candidate.bundle.header", header)
    bundle = bundle_header_record(header)
    bundle.update({"original_member": "candidate.bundle",
                   "bytes_of_complete_member": computed["candidate.bundle"]["bytes"],
                   "sha256_of_complete_member": computed["candidate.bundle"]["sha256"]})
    save(metadata / "candidate-bundle-omission.json", bundle)
    save(metadata / "computed-original-members.json", {
        "original_archive": m["source"]["artifact"],
        "member_count": len(rows), "original_inventory_rows": len(declared),
        "inventory_excludes_itself_by_source_controller_contract": True,
        "all_members_fully_read_and_crc_checked": True,
        "all_inventory_hashes_and_sizes_match": True,
        "selected_original_bytes": selected_bytes, "omitted_exactly": ["candidate.bundle"],
        "members": sorted(rows, key=lambda row: row["path"]),
    })
    return computed, bundle, selected_bytes

def bind_observed_candidate(m, staging, computed, bundle):
    global STAGE
    STAGE = "bind-observed-candidate-identity"
    original = staging / "original"
    expected = m["observed_candidate"]
    raw = (original / "candidate.commit").read_bytes()
    oid = hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    need(oid == expected["commit"], "RAW_CANDIDATE_COMMIT_ID_MISMATCH")
    header = raw.split(b"\n\n", 1)[0].splitlines()
    trees = [line[5:].decode("ascii") for line in header if line.startswith(b"tree ")]
    parents = [line[7:].decode("ascii") for line in header if line.startswith(b"parent ")]
    need(trees == [expected["tree"]] and parents == [SOURCE_HEAD], "CANDIDATE_TREE_OR_PARENT_MISMATCH")
    state = decode((original / "state.json").read_bytes())
    report = decode((original / "verification.json").read_bytes())
    capture = decode((original / "candidate-transport.json").read_bytes())
    publication = decode((original / "publication/publication.json").read_bytes())
    transport = decode((original / "finite-branch-transport.json").read_bytes())
    need(state["workflow_commit"] == SOURCE_HEAD and state["candidate_commit"] == oid
         and state["candidate_tree"] == expected["tree"]
         and state["manifest_sha256"] == m["source"]["manifest_sha256"],
         "STATE_CANDIDATE_IDENTITY_MISMATCH")
    need(report["source_commit"] == oid and report["base"] == m["source"]["base_commit"],
         "REPORT_CANDIDATE_IDENTITY_MISMATCH")
    need(capture["candidate_commit"] == oid and capture["candidate_tree"] == expected["tree"]
         and capture["parent"] == SOURCE_HEAD and capture["base_commit"] == m["source"]["base_commit"]
         and capture["raw_commit_sha256"] == sha(raw)
         and capture["bundle_bytes"] == computed["candidate.bundle"]["bytes"]
         and capture["bundle_sha256"] == computed["candidate.bundle"]["sha256"],
         "CAPTURE_CANDIDATE_OR_BUNDLE_MISMATCH")
    need(publication["candidate_commit"] == oid and publication["candidate_tree"] == expected["tree"]
         and publication["workflow_commit"] == SOURCE_HEAD, "PUBLICATION_CANDIDATE_MISMATCH")
    need(transport["expected_old"] == SOURCE_HEAD and transport["new"] == oid,
         "TRANSPORT_CANDIDATE_MISMATCH")
    need(any(row["object"] == oid for row in bundle["references"]), "BUNDLE_HEADER_DOES_NOT_ADVERTISE_H")
    result = {"candidate_commit": oid, "candidate_tree": expected["tree"], "sole_parent": SOURCE_HEAD,
              "source_base": m["source"]["base_commit"], "raw_commit_sha256": sha(raw),
              "artifact_binds_primary_observed_H": True,
              "proof_semantics_rechecked": False, "proof_acceptance_implied": False,
              "scope": "Byte, archive, source-control and candidate-identity transport only."}
    save(staging / "relaymetadata/candidate-identity-binding.json", result)
    return result

def execute(args):
    global STAGE
    manifest_raw = args.manifest.read_bytes()
    need(sha(manifest_raw) == args.expected_manifest, "RELAY_MANIFEST_DIGEST_MISMATCH")
    m = decode(manifest_raw)
    need(m["schema"] == SCHEMA and m["repository"] == REPOSITORY
         and m["relay_branch"] == RELAY_BRANCH, "RELAY_CONTRACT_MISMATCH")
    need(m["source"]["run_id"] == SOURCE_RUN and m["source"]["job_id"] == SOURCE_JOB
         and m["source"]["head_sha"] == SOURCE_HEAD and m["source"]["run_attempt"] == 1
         and m["source"]["artifact"]["id"] == SOURCE_ARTIFACT, "SOURCE_SCOPE_MISMATCH")
    need(m["selection"] == {"omit_exact_members": ["candidate.bundle"],
                           "max_selected_total_bytes": LIMIT, "max_other_member_bytes": LIMIT,
                           "max_bundle_header_bytes": MIB}, "SELECTION_POLICY_MISMATCH")
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_REF") == "refs/heads/" + RELAY_BRANCH
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "RELAY_EXECUTION_CONTEXT_MISMATCH")
    need(SHA1.fullmatch(os.environ.get("GITHUB_SHA", "")), "RELAY_HEAD_INVALID")
    need(SHA256.fullmatch(m["script"]["sha256"])
         and sha(Path(__file__).read_bytes()) == m["script"]["sha256"]
         and Path(__file__).stat().st_size == m["script"]["bytes"], "RELAY_SOURCE_CHANGED")
    token = os.environ.get("GH_TOKEN")
    need(isinstance(token, str) and token, "READ_ONLY_GITHUB_TOKEN_MISSING")
    work = args.work.absolute()
    need(work.is_dir() and not work.is_symlink(), "WORK_DIRECTORY_INVALID")
    output, staging = work / "compact", work / "compact.partial"
    need(not output.exists() and not staging.exists(), "OUTPUT_ALREADY_EXISTS")
    staging.mkdir()
    metadata = staging / "relaymetadata"
    metadata.mkdir()
    atomic(metadata / "relay-manifest.json", manifest_raw)
    atomic(metadata / "relay.py", Path(__file__).read_bytes())
    log = args.job_log.read_bytes()
    need(len(log) == m["source"]["job_log"]["bytes"]
         and sha(log) == m["source"]["job_log"]["sha256"], "ORIGINAL_JOB_LOG_CHANGED")
    atomic(metadata / "original-job.log", log)
    api_bindings = authenticate(m, token, metadata)
    zip_path = work / "original-artifact.zip"
    need(not zip_path.exists(), "ORIGINAL_ZIP_ALREADY_PRESENT")
    zip_record = download_zip(m, token, zip_path)
    save(metadata / "original-zip-verification.json", zip_record)
    computed, bundle, selected = inspect_and_copy(m, zip_path, staging)
    candidate = bind_observed_candidate(m, staging, computed, bundle)
    STAGE = "complete-transport-record"
    record = {
        "schema": SCHEMA, "status": "COMPLETE_EXACT_ORIGINAL_TRANSPORT",
        "completed_at": now(), "source": m["source"], "relay_manifest_sha256": sha(manifest_raw),
        "relay": {"repository": REPOSITORY, "branch": RELAY_BRANCH,
                  "head_sha": os.environ["GITHUB_SHA"],
                  "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": 1},
        "authenticated_api_responses": api_bindings, "original_zip": zip_record,
        "original_member_count": len(computed), "retained_original_count": len(computed) - 1,
        "omitted_original_members": ["candidate.bundle"], "selected_original_bytes": selected,
        "candidate_identity": candidate, "proof_acceptance_implied": False,
        "proof_or_checker_execution_count": 0, "repository_or_ref_write_count": 0,
        "old_module_compilation_count": None, "zero_compilation_inference": False,
        "limits": ["The bundle pack body is omitted; its complete digest, byte count, raw header and all prerequisites are retained.",
                   "The original ZIP is authenticated and fully inspected but is not re-uploaded.",
                   "Source proof receipts and claims are preserved unchanged; no new proof acceptance is issued.",
                   "Recovery of omitted Git pack objects requires the original archive or authenticated existing objects.",
                   "Source finite ref is not queried or restored. No current-main operation is attempted."],
    }
    save(metadata / "relay-result.json", record)
    retained_rows = []
    for path in sorted(staging.rglob("*")):
        if path.is_file():
            need(not path.is_symlink(), "OUTPUT_SYMLINK")
            raw = path.read_bytes()
            retained_rows.append(row_for(path.relative_to(staging).as_posix(), raw))
    save(metadata / "compact-inventory.json", {
        "self_excluded": "relaymetadata/compact-inventory.json",
        "files": retained_rows, "proof_acceptance_implied": False})
    total = sum(path.stat().st_size for path in staging.rglob("*") if path.is_file())
    need(total <= LIMIT, "COMPACT_TOTAL_EXCEEDS_150MIB")
    os.replace(staging, output)
    # The pinned full ZIP is deliberately outside compact/. Removal frees storage only.
    zip_path.unlink()
    print(json.dumps({"status": record["status"], "original_members": len(computed),
                      "retained_original_members": len(computed) - 1,
                      "compact_bytes": total, "proof_acceptance_implied": False}, sort_keys=True))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--job-log", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    try:
        execute(args)
    except BaseException as error:
        # Never print exception text/tracebacks: urllib errors can contain signed URLs.
        safe = str(error) if isinstance(error, RelayFailure) else type(error).__name__
        if not re.fullmatch(r"[A-Z][A-Z0-9_]*|[A-Za-z][A-Za-z0-9]*", safe):
            safe = "RELAY_FAILURE"
        result = {"status": "INCOMPLETE_NO_COMPACT_ARTIFACT", "stage": STAGE,
                  "error_code": safe, "proof_acceptance_implied": False}
        try:
            save(args.work / "relay-rejection.json", result)
        except BaseException:
            pass
        print(json.dumps(result, sort_keys=True))
        return 1
    return 0

if __name__ == "__main__":
    sys.exit(main())
