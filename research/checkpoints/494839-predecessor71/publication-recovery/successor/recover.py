#!/usr/bin/env python3
"""Publish already-authenticated current12 retention bytes from the sole backup."""
import base64, email.utils, hashlib, json, os, pathlib, re, stat, time
import urllib.error, urllib.parse, urllib.request, zipfile

BIND_RAW = (pathlib.Path(os.environ["RUNNER_TEMP"]) / "publication-recovery-binding.json").read_bytes()
B = json.loads(BIND_RAW)
ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-post14-34-publication-recovery-51779495733"
API = "https://api.github.com/repos/" + B["repository"]
TOKEN = os.environ["GH_TOKEN"]
assert hashlib.sha256(BIND_RAW).hexdigest() == os.environ["BINDING_SHA256"]
assert hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest() == os.environ["SCRIPT_SHA256"]
assert os.environ["GITHUB_REPOSITORY"] == B["repository"]
assert os.environ["GITHUB_REF_NAME"] == B["branch"]
assert os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0].endswith("/" + B["workflow"])
ROOT.mkdir(exist_ok=False)
START = time.monotonic()
RATE = {"last_mutation": 0.0, "not_before": 0.0, "remaining": None, "reset": None, "waited": 0.0}
STATE = {"backup_downloads": 0, "backup_authenticated": False, "original_zip_member_payload_reads": 0,
         "inner_archive_passes": 0, "object_key_recomputations": 0, "original_output_payload_hashes": 0,
         "prior_blob_readbacks_reused": 0, "new_blob_readbacks": 0, "ref_mutated": False,
         "compiler_invoked": False, "replay_invoked": False, "cache_installed": False,
         "ledger_modified": False, "acceptance_inferred": False}
ALLOWED_HEADERS = ("Retry-After", "X-RateLimit-Limit", "X-RateLimit-Remaining",
                   "X-RateLimit-Used", "X-RateLimit-Reset", "X-RateLimit-Resource",
                   "X-GitHub-Request-Id", "X-Accepted-GitHub-Permissions", "Date")

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}

def encoded(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def safe(name):
    need(isinstance(name,str) and name and "\\" not in name and "\x00" not in name,
         "invalid archive path")
    path=pathlib.PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and str(path)==name,
         "unsafe archive path")
    return path

def save(name, value):
    (ROOT / name).write_bytes(encoded(value))

def selected_headers(headers):
    return {key: headers[key] for key in ALLOWED_HEADERS if headers.get(key) is not None}

def observe_headers(headers):
    selected = selected_headers(headers)
    if "X-RateLimit-Remaining" in selected:
        RATE["remaining"] = int(selected["X-RateLimit-Remaining"])
    if "X-RateLimit-Reset" in selected:
        RATE["reset"] = float(selected["X-RateLimit-Reset"])
    if "Retry-After" in selected:
        value = selected["Retry-After"]
        try:
            end = time.time() + float(value)
        except ValueError:
            end = email.utils.parsedate_to_datetime(value).timestamp()
        RATE["not_before"] = max(RATE["not_before"], end)
    if RATE["remaining"] == 0 and RATE["reset"] is not None:
        RATE["not_before"] = max(RATE["not_before"], RATE["reset"] + 1)
    save("LAST_RATE_HEADERS.json", selected)
    return selected

def bounded_wait(until, reason):
    delay = max(0.0, until - time.time())
    need(RATE["waited"] + delay <= B["maximum_rate_wait_seconds"],
         "observed API backoff exceeds the fixed recovery wait allowance")
    need(time.monotonic() - START + delay + 60 < B["command_wall_limit_seconds"],
         "observed API backoff exceeds the fixed recovery wall allowance")
    if delay:
        record = {"reason": reason, "resume_after_epoch": until, "wait_seconds": delay,
                  "previous_wait_seconds": RATE["waited"]}
        save("RATE_WAIT.json", record)
        print("RECOVERY_RATE_WAIT " + json.dumps(record, sort_keys=True), flush=True)
        RATE["waited"] += delay
        while time.time() < until:
            time.sleep(min(30, max(0.0, until - time.time())))

def before_request(method):
    need(time.monotonic() - START < B["command_wall_limit_seconds"] - 30,
         "recovery command wall allowance exhausted")
    bounded_wait(RATE["not_before"], "observed Retry-After or exhausted-core reset")
    if method == "POST":
        delay = B["minimum_mutation_interval_seconds"] - (time.monotonic() - RATE["last_mutation"])
        if delay > 0:
            time.sleep(delay)
        RATE["last_mutation"] = time.monotonic()

def http_failure(error, method, path):
    body = error.read(131073)
    record = {"method": method, "repository_path": path, "http_status": error.code,
              "response_body": body[:131072].decode("utf-8", errors="replace"),
              "response_body_truncated": len(body) > 131072,
              "response_headers": selected_headers(error.headers),
              "automatic_retry": False, "further_api_requests_allowed": False,
              "original_403_cause": B["original_failure"]["cause"]}
    save("HTTP_ERROR.json", record)
    print("RECOVERY_HTTP_ERROR " + json.dumps(record, sort_keys=True), flush=True)
    raise RuntimeError("GitHub HTTP " + str(error.code) + "; recovery stopped with response evidence") from None

def api(path, method="GET", value=None, global_endpoint=False):
    need(method in ("GET", "POST"), "unapproved API method")
    need(path.startswith("/") and "://" not in path, "API path escaped repository")
    need(all(("/actions/artifacts/" + str(value)) not in path
             for value in B["original_artifact_ids_never_requested"]), "original artifact API request forbidden")
    if global_endpoint:
        need(path == "/rate_limit" and method == "GET", "unapproved global API endpoint")
        url = "https://api.github.com/rate_limit"
    else:
        allowed_get = (path.startswith("/git/blobs/") or path.startswith("/git/trees/")
                       or path.startswith("/git/commits/") or path.startswith("/actions/"))
        need((method == "GET" and allowed_get) or
             (method == "POST" and path in ("/git/blobs", "/git/trees", "/git/commits")),
             "unapproved repository API endpoint")
        need("/git/refs" not in path, "ref mutation is forbidden")
        url = API + path
    before_request(method)
    request = urllib.request.Request(url, data=None if value is None else encoded(value),
        method=method, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-publication-recovery-only"})
    try:
        with urllib.request.urlopen(request, timeout=60) as reply:
            observe_headers(reply.headers)
            return json.load(reply)
    except urllib.error.HTTPError as error:
        http_failure(error, method, path)

def ensure_budget(required):
    need(isinstance(required, int) and required > 0, "invalid API request reserve")
    for attempt in range(2):
        response = api("/rate_limit", global_endpoint=True)
        core = response["resources"]["core"]
        need(required <= core["limit"], "remaining publication exceeds the actual core limit")
        remaining = int(core["remaining"])
        if RATE["remaining"] is not None:
            remaining = min(remaining, RATE["remaining"])
        receipt = {"required": required, "available": remaining, "core": core,
                   "attempt": attempt, "automatic_http_error_retry": False}
        save("RATE_PREFLIGHT.json", receipt)
        print("RECOVERY_RATE_PREFLIGHT " + json.dumps(receipt, sort_keys=True), flush=True)
        if remaining >= required:
            return
        need(attempt == 0, "core allowance remains insufficient after its observed reset")
        bounded_wait(float(core["reset"]) + 1, "insufficient publication allowance at actual core reset")
    raise RuntimeError("API allowance unavailable")

def metadata_blob(expected):
    response = api("/git/blobs/" + expected["git_blob"])
    need(response["encoding"] == "base64" and response["sha"] == expected["git_blob"],
         "metadata Git response differs")
    data = base64.b64decode(response["content"])
    need(pin(data) == expected, "immutable metadata bytes differ")
    return data

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def download_backup():
    row = B["backup"]
    metadata = api("/actions/artifacts/" + str(row["id"]))
    need(metadata["id"] == row["id"] and metadata["name"] == row["artifact_name"]
         and metadata["size_in_bytes"] == row["bytes"] and not metadata["expired"]
         and metadata["digest"] == "sha256:" + row["sha256"], "backup artifact identity differs")
    need(metadata["workflow_run"]["id"] == row["run_id"]
         and metadata["workflow_run"]["head_sha"] == row["source_commit"],
         "backup belongs to a different recovery run")
    save("BACKUP_METADATA.json", metadata)
    path = "/actions/artifacts/" + str(row["id"]) + "/zip"
    before_request("GET")
    request = urllib.request.Request(API + path, headers={"Authorization": "Bearer " + TOKEN,
        "User-Agent": "p196-publication-recovery-only"})
    try:
        try:
            reply = urllib.request.build_opener(NoRedirect).open(request, timeout=60)
            observe_headers(reply.headers)
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                http_failure(error, "GET", path)
            observe_headers(error.headers)
            location = error.headers["Location"]
            need(urllib.parse.urlparse(location).scheme == "https", "backup redirect is not HTTPS")
            # The GitHub token is never forwarded to artifact storage.
            before_request("GET")
            reply = urllib.request.urlopen(urllib.request.Request(location, headers={
                "User-Agent": "p196-publication-recovery-only"}), timeout=180)
        destination = ROOT / "recovery-backup.zip"
        digest = hashlib.sha256()
        size = 0
        STATE["backup_downloads"] += 1
        need(STATE["backup_downloads"] == 1, "duplicate backup acquisition")
        with reply, destination.open("xb") as stream:
            for block in iter(lambda: reply.read(1 << 20), b""):
                size += len(block)
                need(size <= row["bytes"], "backup exceeds its exact byte bound")
                digest.update(block)
                stream.write(block)
        need(size == row["bytes"] and digest.hexdigest() == row["sha256"],
             "backup transport digest differs")
        STATE["backup_authenticated"] = True
        return destination
    except urllib.error.HTTPError as error:
        http_failure(error, "GET", "signed-backup-storage")

def recover_preserved_copy(transport):
    expected_names = {"backup.zip", "BACKUP_METADATA.json", "LAST_RATE_HEADERS.json",
                      "ORIGINAL_PUBLICATION_BOUNDARY.json", "RATE_PREFLIGHT.json",
                      "RECOVERY_FAILURE.json"}
    previous = ROOT / "previous-recovery"
    previous.mkdir()
    with zipfile.ZipFile(transport) as archive:
        members = {}
        for entry in archive.infolist():
            if entry.is_dir():
                safe(entry.filename.rstrip("/"))
                continue
            safe(entry.filename)
            need(entry.filename not in members and not entry.flag_bits & 1,
                 "duplicate or encrypted recovery-backup member")
            need(stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG),
                 "non-regular recovery-backup member")
            members[entry.filename] = entry
        need(set(members) == expected_names
             and len(members) == B["backup"]["expected_regular_files"],
             "preserved recovery-backup member set differs")
        records = {}
        for name in sorted(expected_names - {"backup.zip"}):
            need(members[name].file_size <= B["maximum_manifest_bytes"],
                 "previous recovery metadata oversized")
            raw = archive.read(name)
            (previous / name).write_bytes(raw)
            records[name] = json.loads(raw)
        old = B["retained_backup"]
        metadata = records["BACKUP_METADATA.json"]
        need(metadata["id"] == old["id"] and metadata["name"] == old["artifact_name"]
             and metadata["size_in_bytes"] == old["bytes"]
             and metadata["digest"] == "sha256:" + old["sha256"]
             and metadata["workflow_run"]["id"] == B["failed_retention_run_id"]
             and metadata["workflow_run"]["head_sha"] == B["failed_retention_source"],
             "previously acquired backup identity differs")
        boundary = records["ORIGINAL_PUBLICATION_BOUNDARY.json"]
        need(boundary["original_log"] == B["failed_retention_log"]
             and boundary["completed_readbacks"] == B["completed_sorted_blob_readbacks"]
             and boundary["failure"] == B["original_failure"],
             "previous original-publication boundary differs")
        failure = records["RECOVERY_FAILURE.json"]
        need(failure["status"] == "PUBLICATION_RECOVERY_STOPPED"
             and failure["error"] == "RuntimeError: remaining publication would require an unapproved backup member"
             and failure["state"]["backup_downloads"] == 1
             and failure["state"]["backup_authenticated"] is True
             and failure["state"]["new_blob_readbacks"] == 0
             and failure["state"]["original_zip_member_payload_reads"] == 0
             and failure["state"]["inner_archive_passes"] == 0
             and failure["http_error_record"] is None,
             "actual preceding recovery failure differs")
        need(members[B["retained_backup_member"]].file_size == old["bytes"],
             "preserved acquired-backup copy size differs")
        destination = ROOT / "backup.zip"
        digest = hashlib.sha256()
        count = 0
        with archive.open(B["retained_backup_member"]) as source, destination.open("xb") as target:
            for block in iter(lambda: source.read(1 << 20), b""):
                count += len(block)
                need(count <= old["bytes"], "preserved backup copy exceeds its exact bound")
                digest.update(block)
                target.write(block)
        need(count == old["bytes"] and digest.hexdigest() == old["sha256"],
             "preserved backup transport-copy digest differs")
    STATE["preserved_backup_copy_authenticated"] = True
    STATE["original_backup_artifact_reacquired"] = False
    save("PRESERVED_BACKUP_COPY.json", {"transport_artifact": B["backup"],
         "preserved_backup": old, "original_backup_artifact_reacquired": False,
         "original_zip_member_payload_reads": 0, "inner_archive_passes": 0,
         "previous_recovery_records_preserved": sorted(expected_names - {"backup.zip"})})
    return destination

def publication_readback(data, expected):
    need(len(data) == expected["bytes"], "retained copy size differs")
    response = api("/git/blobs", "POST",
                   {"content": base64.b64encode(data).decode(), "encoding": "base64"})
    need(response["sha"] == expected["git_blob"], "published retained-copy Git identity differs")
    result = api("/git/blobs/" + expected["git_blob"])
    need(result["encoding"] == "base64" and result["sha"] == expected["git_blob"]
         and result["size"] == expected["bytes"], "retained-copy readback identity differs")
    need(base64.b64decode(result["content"]) == data, "retained-copy readback bytes differ")
    # Original payload digests and object keys are inherited, never recomputed here.

def subtree(tree,path):
    for segment in pathlib.PurePosixPath(path).parts:
        rows=api("/git/trees/"+tree)["tree"]
        match=[row for row in rows if row["path"]==segment]
        if not match:
            return None
        need(len(match)==1 and match[0]["type"]=="tree","retention directory is not a tree")
        tree=match[0]["sha"]
    return tree

def original_log_proof():
    raw = metadata_blob(B["failed_retention_log"])
    text = raw.decode("utf-8")
    completed = [int(value) for value in re.findall(
        r"(?m)^\d{4}-\d\d-\d\dT\S+Z Authenticated Git blob readbacks: (\d+)\r?$", text)]
    need(completed == list(range(20, B["completed_sorted_blob_readbacks"] + 1, 20)),
         "original completed readback sequence differs")
    actual = [line.split("Z ", 1)[1] for line in text.splitlines()
              if re.match(r"^\d{4}-\d\d-\d\dT\S+Z ", line) and "\x1b" not in line]
    need(any(line == "RuntimeError: GitHub API request failed: 403" for line in actual),
         "original blob-readback HTTP failure differs")
    need(any("need(git_blob(expected)==data" in line for line in actual),
         "original failure is not bound to a Git blob readback")
    need(not any(line.startswith(("RETENTION_BLOBS_COMPLETE ", "RETENTION_TREE_BATCH "))
                 for line in actual), "original run progressed beyond the reviewed failure boundary")
    save("ORIGINAL_PUBLICATION_BOUNDARY.json",
         {"original_log": B["failed_retention_log"], "completed_readbacks": completed[-1],
          "failure": B["original_failure"], "no_new_authentication_claim": True})

def backup_manifest(archive):
    members = {}
    for entry in archive.infolist():
        if entry.is_dir():
            safe(entry.filename.rstrip("/"))
            continue
        safe(entry.filename)
        need(entry.filename not in members, "duplicate backup member")
        mode = entry.external_attr >> 16
        need(stat.S_IFMT(mode) in (0, stat.S_IFREG), "backup contains a non-regular member")
        need(not entry.flag_bits & 1, "encrypted backup member")
        members[entry.filename] = entry
    need(len(members) == B["retained_backup"]["expected_regular_files"], "preserved backup regular-file count differs")
    name = B["backup_retention_manifest_path"]
    need(name in members and members[name].file_size <= B["maximum_manifest_bytes"],
         "original retention manifest missing or oversized")
    raw = archive.read(name)
    manifest = json.loads(raw)
    need(manifest["schema"] == "p196-original-failure-artifact-retention-v1"
         and manifest["status"] == "ORIGINAL_FAILURE_BYTES_RETAINED_NOT_ACCEPTANCE"
         and manifest["original_source_commit"] == B["original_source_commit"]
         and manifest["original_run_id"] == B["original_native_run_id"]
         and manifest["original_job_id"] == B["original_native_job_id"]
         and manifest["retention_job_source"] == B["failed_retention_source"]
         and str(manifest["retention_job_run_id"]) == str(B["failed_retention_run_id"])
         and manifest["retention_root"] == B["retention_root"], "original retention manifest identity differs")
    need(all(manifest[key] is False for key in
             ("compiler_invoked", "replay_invoked", "cache_installed", "ledger_modified",
              "ref_mutated", "acceptance_inferred")), "original retention scope differs")
    need(manifest["inner_pass"]["completed"] is True
         and manifest["inner_pass"]["new_output_files_read"] == 84
         and manifest["inner_pass"]["new_object_keys_computed"] == 12
         and manifest["prior_foundation_output_files_rehashed"] == 0,
         "original successful inspection summary differs")
    files = dict(manifest["files"])
    need("RETENTION.json" not in files and 260 < len(files) < B["maximum_file_count"],
         "original retention file-map shape differs")
    files["RETENTION.json"] = pin(raw)
    for path, expected in files.items():
        safe(path)
        need(".git" not in pathlib.PurePosixPath(path).parts, "forbidden Git administrative path")
        need(set(expected) == {"bytes", "sha256", "git_blob"}
             and type(expected["bytes"]) is int and 0 <= expected["bytes"] <= B["maximum_retained_member_bytes"]
             and re.fullmatch("[0-9a-f]{40}", expected["git_blob"])
             and re.fullmatch("[0-9a-f]{64}", expected["sha256"]), "malformed original file pin")
        need(not any(str(parent) in files for parent in pathlib.PurePosixPath(path).parents
                     if str(parent) != "."), "retention file/directory prefix conflict")
    need(all(files.get(key) == expected for key, expected in B["authenticated_record_pins"].items()),
         "already authenticated original record pins differ")
    ordered = sorted(files)
    reused = ordered[:B["completed_sorted_blob_readbacks"]]
    remaining = ordered[B["completed_sorted_blob_readbacks"]:]
    need("RETENTION.json" in reused, "original manifest was not among completed readbacks")
    unexpected = [path for path in remaining if
                  not path.startswith(tuple(B["allowed_remaining_prefixes"]))
                  and path not in B["known_source_files"]]
    unavailable = []
    for path in remaining:
        if path in B["known_source_files"]:
            if files[path] != B["known_source_files"][path]:
                unavailable.append({"path": path, "pin": files[path],
                                    "reason": "known source-program pin differs"})
        else:
            member = members.get("retained/" + path)
            if member is None or member.file_size != files[path]["bytes"]:
                unavailable.append({"path": path, "pin": files[path],
                                    "reason": "backup member absent or size differs",
                                    "observed_bytes": None if member is None else member.file_size})
    (ROOT / "ORIGINAL_RETENTION.json").write_bytes(raw)
    save("RECOVERY_FILE_PLAN.json",
         {"original_retention_pin": files["RETENTION.json"], "original_file_count": len(files),
          "reused_original_readbacks": len(reused), "remaining_blob_readbacks": len(remaining),
          "reused_paths": reused, "remaining_paths": remaining, "files": files,
          "unexpected_remaining_paths": unexpected, "unavailable_remaining_paths": unavailable})
    print("RECOVERY_ORIGINAL_MANIFEST " + json.dumps(
        {"pin": files["RETENTION.json"], "file_count": len(files), "parent": B["original_source_commit"],
         "base_tree": B["original_source_tree"], "root": B["retention_root"],
         "reused_readbacks": len(reused), "remaining_readbacks": len(remaining),
         "unexpected_remaining_paths": [{"path": p, "pin": files[p]} for p in unexpected],
         "unavailable_remaining_paths": unavailable}, sort_keys=True), flush=True)
    need(not unexpected, "remaining publication would require an unapproved backup member")
    need(set(B["known_source_files"]) == {"reassemble.py", "retention_only.py"},
         "known-source recovery scope differs")
    need(not unavailable, "remaining retained-copy or known program mapping differs")
    STATE["prior_blob_readbacks_reused"] = len(reused)
    return files, remaining

def publish_tree(files):
    elements = [{"path": B["retention_root"] + "/" + name, "mode": "100644",
                 "type": "blob", "sha": expected["git_blob"]} for name, expected in sorted(files.items())]
    completion = {"status": "ALL_ORIGINAL_RETENTION_BLOBS_READ_BACK_TREE_PENDING",
                  "retention_pin": files["RETENTION.json"], "base_tree": B["original_source_tree"],
                  "parent": B["original_source_commit"], "root": B["retention_root"],
                  "file_count": len(files), "recovery_scope": dict(STATE)}
    save("BLOBS_COMPLETE.json", completion)
    print("RETENTION_BLOBS_COMPLETE " + json.dumps(completion, sort_keys=True), flush=True)
    need(subtree(B["original_source_tree"], B["retention_root"]) is None,
         "retention destination exists in the original source")
    tree = B["original_source_tree"]
    for start in range(0, len(elements), B["publication_tree_batch_size"]):
        batch = elements[start:start + B["publication_tree_batch_size"]]
        tree = api("/git/trees", "POST", {"base_tree": tree, "tree": batch})["sha"]
        progress = {"tree": tree, "completed_elements": min(start + len(batch), len(elements)),
                    "total_elements": len(elements), "original_retention_pin": files["RETENTION.json"]}
        save("TREE_BATCH_PROGRESS.json", progress)
        print("RETENTION_TREE_BATCH " + json.dumps(progress, sort_keys=True), flush=True)
    owned = subtree(tree, B["retention_root"])
    need(owned is not None, "published retention subtree missing")
    result = api("/git/trees/" + owned + "?recursive=1")
    need(result.get("truncated") is False, "retention tree readback truncated")
    observed = {row["path"]: row for row in result["tree"] if row["type"] == "blob"}
    need(set(observed) == set(files), "published original file set differs")
    for name, expected in files.items():
        need(observed[name]["sha"] == expected["git_blob"]
             and observed[name]["size"] == expected["bytes"]
             and observed[name]["mode"] == "100644", "published original tree entry differs")
    commit = api("/git/commits", "POST", {
        "message": "[skip ci] Recover publication of original current12 retention 51777016586",
        "tree": tree, "parents": [B["original_source_commit"]]})["sha"]
    readback = api("/git/commits/" + commit)
    need(readback["tree"]["sha"] == tree and
         [row["sha"] for row in readback["parents"]] == [B["original_source_commit"]],
         "unreferenced recovery commit differs")
    outcome = {"status": "ORIGINAL_RETENTION_PUBLICATION_RECOVERED_NOT_ACCEPTANCE",
               "commit": commit, "tree": tree, "owned_tree": owned, "parent": B["original_source_commit"],
               "retention_root": B["retention_root"], "retention_pin": files["RETENTION.json"],
               "file_count": len(files), "original_403": B["original_failure"],
               "backup": B["backup"], "state": dict(STATE),
               "key_receipts": {name: expected for name, expected in files.items()
                                if name in B["authenticated_record_pins"] or name == "actual-ledger.json"
                                or name.startswith("raw/partial/evidence/w20-prebuild-logs/")
                                or name in ("raw/partial/evidence/w20-resource-monitor.json.bin",
                                            "raw/partial/evidence/w20-prebuild-verification.json.bin")}}
    save("RECOVERY_RESULT.json", outcome)
    print("RETENTION_RECOVERY_RESULT " + json.dumps(outcome, sort_keys=True), flush=True)

def main():
    need(B["completed_sorted_blob_readbacks"] == 260 and B["publication_tree_batch_size"] == 100,
         "recovery scope constants differ")
    need(B["original_archive_downloads"] == B["original_zip_member_payload_reads"]
         == B["inner_archive_passes"] == B["object_key_recomputations"]
         == B["original_output_payload_hashes"] == 0, "original inspection repetition forbidden")
    ensure_budget(20)
    original = api("/git/commits/" + B["original_source_commit"])
    need(original["tree"]["sha"] == B["original_source_tree"], "original source tree differs")
    run = api("/actions/runs/" + str(B["failed_retention_run_id"]))
    need(run["head_sha"] == B["failed_retention_source"] and run["run_attempt"] == 1
         and run["status"] == "completed" and run["conclusion"] == "failure",
         "failed retention run differs")
    job = api("/actions/jobs/" + str(B["failed_retention_job_id"]))
    need(job["run_id"] == B["failed_retention_run_id"] and job["status"] == "completed"
         and job["conclusion"] == "failure", "failed retention job differs")
    original_log_proof()
    path = recover_preserved_copy(download_backup())
    with zipfile.ZipFile(path) as archive:
        files, remaining = backup_manifest(archive)
        batches = (len(files) + B["publication_tree_batch_size"] - 1) // B["publication_tree_batch_size"]
        ensure_budget(2 * len(remaining) + batches + 40)
        for number, name in enumerate(remaining, 1):
            if name in B["known_source_files"]:
                metadata_blob(files[name])
            else:
                data = archive.read("retained/" + name)
                publication_readback(data, files[name])
            STATE["new_blob_readbacks"] += 1
            progress = {"last_path": name, "new_readbacks": number,
                        "original_reused_readbacks": STATE["prior_blob_readbacks_reused"],
                        "total_original_files": len(files)}
            save("BLOB_PROGRESS.json", progress)
            if number % 20 == 0 or number == len(remaining):
                print("RECOVERY_BLOB_READBACK " + json.dumps(progress, sort_keys=True), flush=True)
    need(STATE["new_blob_readbacks"] + STATE["prior_blob_readbacks_reused"] == len(files),
         "original publication readback coverage incomplete")
    publish_tree(files)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        save("RECOVERY_FAILURE.json",
             {"status": "PUBLICATION_RECOVERY_STOPPED", "error": type(error).__name__ + ": " + str(error),
              "state": dict(STATE), "original_403": B["original_failure"],
              "http_error_record": "HTTP_ERROR.json" if (ROOT / "HTTP_ERROR.json").exists() else None})
        raise
