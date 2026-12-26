#!/usr/bin/env python3
"""Recover one already-completed native artifact; never execute its contents."""
import argparse
import base64
import datetime
import email.utils
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPOSITORY
MIB = 1024 * 1024
CHUNK = 4 * MIB
MAX_EXPANDED = 512 * MIB
MAX_READABLES = 8 * MIB
STARTED = time.monotonic()
DEADLINE = STARTED + 4500
STATE = {"schema": "R94_ORIGINAL_ARCHIVE_RECOVERY_LOCAL_STATE_V1",
         "phase": "initial", "requests": 0, "rate_wait_seconds": 0.0,
         "successful_original_zip_downloads": 0, "cache_reused": False,
         "published_blobs": {}, "redirects": [], "mathematical_acceptance": None}
WORK = None
OPENER = None

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode()

def unique_pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "duplicate JSON key")
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)

def pin(raw):
    return {"blob": git_blob(raw), "bytes": len(raw), "sha256": sha(raw)}

def exact(raw, expected, label):
    need(len(raw) == expected["bytes"] and sha(raw) == expected["sha256"] and
         git_blob(raw) == expected["blob"], "exact original bytes: " + label)

def safe_name(name):
    path = PurePosixPath(name)
    need(name and not path.is_absolute() and path.as_posix() == name and
         all(p not in ("", ".", "..") for p in path.parts) and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name), "confined member path")
    return name

def write_once(path, raw):
    need(not path.exists() and not path.is_symlink(), "output collision")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
    path.chmod(0o444)

def no_processes(event, args):
    if event in {"subprocess.Popen", "os.system", "os.fork", "os.forkpty",
                 "os.posix_spawn", "os.spawn", "os.exec", "pty.spawn"}:
        raise RuntimeError("custody stage cannot launch any child process")


def budget():
    need(time.monotonic() < DEADLINE - 20, "75-minute recovery budget exhausted")

def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")

def save_state():
    if WORK is None:
        return
    target = WORK / "recovery-state.json"
    temp = WORK / "recovery-state.tmp"
    with temp.open("wb") as stream:
        stream.write(json_bytes(STATE))
    os.replace(temp, target)

def phase(name):
    STATE["phase"] = name
    save_state()

def pause(seconds):
    need(seconds >= 0, "nonnegative bounded wait")
    until = time.monotonic() + seconds
    need(until < DEADLINE - 60, "rate reset exceeds remaining recovery budget")
    while time.monotonic() < until:
        budget()
        amount = min(50.0, until - time.monotonic())
        if amount > 0:
            time.sleep(amount)
            STATE["rate_wait_seconds"] += amount
            save_state()

class RateLimited(RuntimeError):
    def __init__(self, seconds, status):
        super().__init__("GitHub rate limit; authenticated quota retained")
        self.seconds = seconds
        self.status = status

class AmbiguousMutation(RuntimeError):
    pass

def rate_delay(error, body):
    retry = error.headers.get("Retry-After")
    remaining = error.headers.get("X-RateLimit-Remaining")
    reset = error.headers.get("X-RateLimit-Reset")
    message = body.decode("utf-8", errors="replace").lower()
    is_rate = (error.code == 429 or remaining == "0" or retry is not None or
               "rate limit" in message or "secondary rate" in message)
    if error.code not in (403, 429) or not is_rate:
        return None
    delays = []
    if retry is not None:
        try:
            delays.append(max(0.0, float(retry)))
        except ValueError:
            try:
                delays.append(max(0.0, email.utils.parsedate_to_datetime(retry).timestamp() - time.time()))
            except (ValueError, TypeError, OverflowError):
                raise RuntimeError("Malformed Retry-After; no quota workaround")
    if reset and (remaining == "0" or "rate limit" in message):
        try:
            delays.append(max(0.0, float(reset) - time.time()))
        except ValueError:
            raise RuntimeError("Malformed rate-reset header")
    need(bool(delays), "Rate limit without an authenticated reset/retry delay")
    return max(delays) + 2.0

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    max_redirections = 5
    max_repeats = 4

    def redirect_request(self, request, fp, code, message, headers, newurl):
        old = urllib.parse.urlsplit(request.full_url)
        new = urllib.parse.urlsplit(newurl)
        need(request.get_method() == "GET", "mutating API redirect forbidden")
        need(new.scheme == "https" and new.username is None and new.password is None,
             "HTTPS redirect without credentials required")
        host = (new.hostname or "").lower()
        allowed = (host in ("api.github.com", "github.com") or
                   host.endswith(".githubusercontent.com") or
                   host.endswith(".blob.core.windows.net") or
                   host.endswith(".amazonaws.com"))
        need(allowed, "unexpected artifact redirect host")
        result = super().redirect_request(request, fp, code, message, headers, newurl)
        if result is not None and old.netloc.lower() != new.netloc.lower():
            for header in ("Authorization", "Cookie", "Proxy-Authorization"):
                result.remove_header(header)
        STATE["redirects"].append({"from_host": old.hostname, "to_host": new.hostname,
                                   "cross_host_auth_stripped": old.netloc.lower() != new.netloc.lower()})
        return result

def api_request(route, method="GET", value=None):
    need(route.startswith("/") and not route.startswith("//"), "fixed repository route")
    token = os.environ.get("GITHUB_TOKEN")
    need(bool(token), "single GITHUB_TOKEN required")
    body = None if value is None else json_bytes(value)
    need(body is None or len(body) <= 12 * MIB, "bounded API request")
    return urllib.request.Request(API + route, data=body, method=method, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json"})

def open_response(route, method="GET", value=None, rate_retry=True):
    for attempt in range(96):
        budget()
        STATE["requests"] += 1
        need(STATE["requests"] <= 2048, "finite API request budget")
        try:
            response = OPENER.open(api_request(route, method, value), timeout=45)
            need(200 <= response.status < 300, "successful API status required")
            return response
        except urllib.error.HTTPError as error:
            body = error.read(8192)
            delay = rate_delay(error, body)
            if delay is not None:
                if not rate_retry:
                    raise RateLimited(delay, error.code)
                pause(delay)
                continue
            if method != "GET" and error.code >= 500:
                raise AmbiguousMutation("ambiguous mutating HTTP response")
            if method == "GET" and error.code >= 500 and attempt < 5:
                pause(min(50, 2 ** (attempt + 1)))
                continue
            raise RuntimeError("GitHub HTTP " + str(error.code) + " for " + method + " " + route)
        except (urllib.error.URLError, TimeoutError, OSError):
            if method != "GET":
                raise AmbiguousMutation("mutating connection outcome unknown")
            if attempt < 5:
                pause(min(50, 2 ** (attempt + 1)))
                continue
            raise RuntimeError("bounded authenticated GET failed")
    raise RuntimeError("finite rate-retry limit exhausted")

def api_json(route, method="GET", value=None, rate_retry=True):
    try:
        with open_response(route, method, value, rate_retry) as response:
            raw = response.read(16 * MIB + 1)
        need(len(raw) <= 16 * MIB, "bounded API response")
        return decode(raw)
    except (TimeoutError, OSError, urllib.error.URLError):
        if method != "GET":
            raise AmbiguousMutation("mutating response body incomplete")
        raise RuntimeError("authenticated metadata response incomplete")

def save_exact(path, raw):
    if path.exists():
        need(path.is_file() and not path.is_symlink() and path.read_bytes() == raw,
             "cached immutable output mismatch")
    else:
        write_once(path, raw)
    return pin(raw)

def local_file_pin(path):
    need(path.is_file() and not path.is_symlink(), "regular local file")
    raw = path.read_bytes()
    return pin(raw)

def ref_sha(branch):
    return api_json("/git/ref/heads/" + urllib.parse.quote(branch, safe=""))["object"]["sha"]

TREE_CACHE = {}
def git_tree(tree_sha):
    if tree_sha not in TREE_CACHE:
        result = api_json("/git/trees/" + tree_sha)
        need(result["sha"] == tree_sha and result.get("truncated") is False,
             "complete immutable Git tree")
        TREE_CACHE[tree_sha] = result
    return TREE_CACHE[tree_sha]

def tree_member(tree_sha, path):
    parts = safe_name(path).split("/")
    current = tree_sha
    for index, part in enumerate(parts):
        entries = git_tree(current)["tree"]
        matches = [entry for entry in entries if entry["path"] == part]
        need(len(matches) == 1, "exact tree member " + path)
        item = matches[0]
        if index + 1 < len(parts):
            need(item["type"] == "tree", "ancestor is a tree")
            current = item["sha"]
        else:
            return item

def protected_controls(manifest, root):
    observed = []
    for expected in manifest["protected_native_controls"]:
        path = root / safe_name(expected["path"])
        need(path.is_file() and not path.is_symlink(), "protected control present")
        raw = path.read_bytes()
        exact(raw, expected, expected["path"])
        observed.append(dict(pin(raw), path=expected["path"]))
    return observed

def no_external_process_claim():
    return {"compiler": 0, "Lean": 0, "official_checker": 0,
            "original_validator": 0, "proof_replays": 0, "child_processes": 0}

def bind_before_download(manifest, manifest_raw, root):
    phase("bind_source_and_original_metadata")
    expected_branch = "research/serotine94-remaining11-custody-20261224"
    expected_prefix = ("research/checkpoints/serotine94-ten-seventeen-six-20261224/"
                       "inputs/c103-remaining11-original-recovery/")
    need(manifest["repository"] == REPOSITORY, "fixed repository")
    need(manifest["recovery_branch"] == expected_branch, "fixed recovery branch")
    need(manifest["input_prefix"] == expected_prefix, "fixed recovery paths")
    need(manifest["publication_prefix"] == expected_prefix + "evidence/run-51887773514-1/",
         "fixed transport-only output scope")
    need(manifest["manifest_path"] == expected_prefix + "transport-manifest.json" and
         manifest["script"]["path"] == expected_prefix + "recovery_stage.py" and
         manifest["workflow"]["path"] == ".github/workflows/p196-r94-remaining11-custody.yml",
         "exact three recovery source paths")
    need(manifest["original_publication"]["exists"] is False and
         manifest["original_publication"]["recovery_schema_adapter_required"] is True,
         "original publication absent; transparent future adapter required")
    need(manifest["native_branch"] == "research/serotine94-ten-seventeen-one-verify-20261224",
         "fixed native branch")
    need(manifest["original"]["source_commit"] == "d12e1e48c710c2425fcd089d0576d8b343d2ac32",
         "fixed original source")
    need(manifest["original"]["run_id"] == 51887773514 and
         manifest["original"]["job_id"] == 160421828320 and
         manifest["original"]["attempt"] == 1 and
         manifest["original"]["artifact_id"] == 17888189171, "one exact completed original")
    need(manifest["original"]["archive_bytes"] == 8691172 and
         manifest["original"]["archive_sha256"] ==
         "9719472bc4c73378b9ab1bbf91fe349379d9d886b656c05967393675a3f0f789",
         "exact original ZIP identity")
    need(manifest["limits"] == {
        "address_space_bytes": 8 * 1024 ** 3, "stack_bytes": 64 * MIB, "cpus": 1,
        "expanded_bytes": MAX_EXPANDED, "readables_json_bytes": MAX_READABLES,
        "chunk_bytes": CHUNK, "original_file_count": 206,
        "script_wall_seconds": 4500, "rate_wait_increment_seconds": 50,
        "max_api_requests": 2048, "max_published_blobs": 300}, "fixed limits")
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
         os.environ.get("GITHUB_REF") == "refs/heads/" + expected_branch and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
         "one first-attempt push on the recovery branch")
    source_sha = os.environ.get("GITHUB_SHA", "")
    need(bool(re.fullmatch(r"[0-9a-f]{40}", source_sha)), "transport source SHA")
    need(sha(manifest_raw) == os.environ.get("RECOVERY_MANIFEST_SHA256"),
         "workflow-pinned manifest digest")
    script_path = root / safe_name(manifest["script"]["path"])
    need(Path(__file__).resolve() == script_path.resolve(), "exact invoked recovery script")
    exact(script_path.read_bytes(), manifest["script"], "recovery script")
    workflow_path = root / safe_name(manifest["workflow"]["path"])
    workflow_raw = workflow_path.read_bytes()
    manifest_digest = sha(manifest_raw).encode()
    need(workflow_raw.count(manifest_digest) == 1, "single manifest digest binding")
    normalized = workflow_raw.replace(manifest_digest, b"__MANIFEST_SHA256__")
    need(sha(normalized) == manifest["workflow"]["template_sha256"],
         "exact reviewed workflow template")
    actual_inputs = [
        dict(manifest["script"]),
        dict(pin(manifest_raw), path=manifest["manifest_path"]),
        dict(pin(workflow_raw), path=manifest["workflow"]["path"])]
    before_controls = protected_controls(manifest, root)
    for expected in manifest["protected_extra_files"]:
        exact((root / safe_name(expected["path"])).read_bytes(), expected, expected["path"])
    original = api_json("/git/commits/" + manifest["original"]["source_commit"])
    need(original["sha"] == manifest["original"]["source_commit"] and
         original["tree"]["sha"] == manifest["original"]["source_tree"] and
         [p["sha"] for p in original["parents"]] == [manifest["original"]["source_parent"]],
         "exact original source commit/tree/sole parent")
    transport = api_json("/git/commits/" + source_sha)
    need(transport["sha"] == source_sha and
         [p["sha"] for p in transport["parents"]] == [original["sha"]],
         "transport has sole original-source parent")
    comparison = api_json("/compare/" + original["sha"] + "..." + source_sha)
    expected_files = {p["path"]: p["blob"] for p in actual_inputs}
    need(comparison["base_commit"]["sha"] == original["sha"] and
         comparison["merge_base_commit"]["sha"] == original["sha"] and
         comparison["total_commits"] == 1 and comparison["ahead_by"] == 1 and
         comparison["behind_by"] == 0 and len(comparison["files"]) == 3,
         "bounded three-path transport source comparison")
    need({f["filename"]: f["sha"] for f in comparison["files"]} == expected_files and
         all(f["status"] == "added" for f in comparison["files"]),
         "only three new reviewed source files")
    for tree_sha in (original["tree"]["sha"], transport["tree"]["sha"]):
        root_entries = {x["path"]: x for x in git_tree(tree_sha)["tree"]}
        for name, expected in manifest["protected_root_trees"].items():
            need(root_entries[name]["type"] == "tree" and
                 root_entries[name]["sha"] == expected, "protected canonical tree " + name)
        for expected in manifest["protected_native_controls"] + manifest["protected_extra_files"]:
            entry = tree_member(tree_sha, expected["path"])
            need(entry["type"] == "blob" and entry["mode"] == "100644" and
                 entry["sha"] == expected["blob"] and entry["size"] == expected["bytes"],
                 "protected immutable file tree binding")
    for expected in actual_inputs:
        entry = tree_member(transport["tree"]["sha"], expected["path"])
        need(entry["type"] == "blob" and entry["mode"] == "100644" and
             entry["sha"] == expected["blob"] and entry["size"] == expected["bytes"],
             "transport source/workflow/manifest actual tree binding")
    need(ref_sha(expected_branch) == source_sha, "transport-source expected-head lease")
    need(ref_sha(manifest["native_branch"]) == original["sha"], "native branch remains original")
    run = api_json("/actions/runs/" + str(manifest["original"]["run_id"]))
    job = api_json("/actions/jobs/" + str(manifest["original"]["job_id"]))
    artifact = api_json("/actions/artifacts/" + str(manifest["original"]["artifact_id"]))
    need(run["id"] == manifest["original"]["run_id"] and run["head_sha"] == original["sha"] and
         run["run_attempt"] == 1 and run["head_branch"] == manifest["native_branch"] and
         run["status"] == "completed" and run["conclusion"] == "failure",
         "completed original failed run identity")
    need(job["id"] == manifest["original"]["job_id"] and
         job["run_id"] == run["id"] and job["head_sha"] == original["sha"] and
         job["run_attempt"] == 1 and job["status"] == "completed" and
         job["conclusion"] == "failure", "completed original job identity")
    need(artifact["id"] == manifest["original"]["artifact_id"] and
         artifact["size_in_bytes"] == manifest["original"]["archive_bytes"] and
         artifact["name"] == manifest["original"]["artifact_name"] and
         artifact["expired"] is False and artifact["workflow_run"]["id"] == run["id"] and
         artifact["workflow_run"]["head_sha"] == original["sha"] and
         artifact["workflow_run"]["head_branch"] == manifest["native_branch"],
         "authenticated exact original artifact metadata")
    need(artifact.get("digest") in (None, "sha256:" + manifest["original"]["archive_sha256"]),
         "artifact API digest must agree when provided")
    snapshots = {"original-run-metadata.json": run, "original-job-metadata.json": job,
                 "original-artifact-metadata.json": artifact,
                 "transport-source-metadata.json": {
                     "original_commit": original, "transport_commit": transport,
                     "comparison": comparison, "three_source_pins": actual_inputs,
                     "protected_controls": before_controls,
                     "protected_root_trees": manifest["protected_root_trees"]}}
    for name, value in snapshots.items():
        save_exact(WORK / "outputs" / name, json_bytes(value))
    STATE["source_sha"] = source_sha
    STATE["source_tree"] = transport["tree"]["sha"]
    STATE["source_bindings"] = actual_inputs
    STATE["original_artifact_api_digest"] = artifact.get("digest")
    save_state()
    return transport, before_controls

def obtain_original_zip(manifest):
    phase("obtain_one_original_zip")
    original = manifest["original"]
    cache = WORK / "cache" / "original.zip"
    if cache.exists():
        need(cache.is_file() and not cache.is_symlink() and
             cache.stat().st_size == original["archive_bytes"] and
             digest(cache) == original["archive_sha256"], "exact cached successful original ZIP")
        STATE["cache_reused"] = True
        save_state()
        return cache
    need(STATE["successful_original_zip_downloads"] == 0, "no duplicate successful acquisition")
    route = "/actions/artifacts/" + str(original["artifact_id"]) + "/zip"
    temp = WORK / "cache" / "original.zip.partial"
    for attempt in range(3):
        budget()
        try:
            total, hasher = 0, hashlib.sha256()
            with open_response(route) as response:
                with temp.open("wb") as out:
                    while True:
                        budget()
                        block = response.read(MIB)
                        if not block:
                            break
                        total += len(block)
                        need(total <= original["archive_bytes"], "original ZIP exceeds exact length")
                        hasher.update(block)
                        out.write(block)
            need(total == original["archive_bytes"] and
                 hasher.hexdigest() == original["archive_sha256"],
                 "complete original ZIP length and SHA256")
            os.replace(temp, cache)
            cache.chmod(0o444)
            STATE["successful_original_zip_downloads"] = 1
            STATE["original_zip"] = {"bytes": total, "sha256": hasher.hexdigest()}
            save_state()
            return cache
        except (urllib.error.URLError, TimeoutError, OSError):
            if attempt == 2:
                raise RuntimeError("bounded original download connection failure")
            if temp.exists():
                temp.unlink()
            pause(min(50, 2 ** (attempt + 1)))
    raise RuntimeError("original ZIP not acquired")

def extract_original(manifest, archive_path):
    phase("validate_and_preserve_original_members")
    target = WORK / "members"
    target.mkdir(exist_ok=True)
    files, directories, used, total = [], [], set(), 0
    with zipfile.ZipFile(archive_path, "r") as archive:
        entries = archive.infolist()
        need(len(entries) <= 1024, "bounded ZIP central directory")
        selected = []
        for item in entries:
            is_dir = item.is_dir()
            name = item.filename[:-1] if is_dir else item.filename
            safe_name(name)
            need(len(name.encode("utf-8")) <= 1024 and name not in used,
                 "unique bounded original member name")
            used.add(name)
            mode = (item.external_attr >> 16) & 0xFFFF
            filetype = stat.S_IFMT(mode)
            need(not (item.flag_bits & 1), "encrypted original member forbidden")
            need(filetype in (0, stat.S_IFREG, stat.S_IFDIR) and
                 (filetype != stat.S_IFDIR or is_dir) and
                 (filetype != stat.S_IFREG or not is_dir), "regular ZIP members only; no symlinks")
            need(item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "reviewed ZIP compression methods")
            if is_dir:
                need(item.file_size == 0, "empty directory member")
                directories.append({"name": name, "mode": mode})
            else:
                need(item.file_size >= 0 and item.compress_size >= 0, "member lengths")
                total += item.file_size
                need(total <= MAX_EXPANDED, "512 MiB expanded cap")
                selected.append((name, item, mode))
        need(len(selected) == manifest["limits"]["original_file_count"] == 206,
             "exact 206 original files")
        file_names = {name for name, _, _ in selected}
        for name in file_names:
            ancestors = list(PurePosixPath(name).parents)[:-1]
            need(all(parent.as_posix() not in file_names for parent in ancestors),
                 "no file/directory member collision")
        for name, item, mode in sorted(selected):
            budget()
            path = target / safe_name(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            need(not path.exists() and not path.is_symlink(), "original extraction collision")
            count, hasher, blob_hasher = 0, hashlib.sha256(), hashlib.sha1()
            blob_hasher.update(b"blob " + str(item.file_size).encode() + b"\0")
            with archive.open(item, "r") as src, path.open("xb") as out:
                while True:
                    budget()
                    block = src.read(MIB)
                    if not block:
                        break
                    count += len(block)
                    need(count <= item.file_size, "member expansion exceeds original length")
                    hasher.update(block)
                    blob_hasher.update(block)
                    out.write(block)
            need(count == item.file_size, "complete original member length")
            path.chmod(0o444)
            files.append({"name": name, "bytes": count, "sha256": hasher.hexdigest(),
                          "blob": blob_hasher.hexdigest(), "zip_compressed_bytes": item.compress_size,
                          "zip_crc32": "%08x" % item.CRC, "zip_mode": mode,
                          "zip_compression": item.compress_type, "zip_flags": item.flag_bits,
                          "zip_date_time": list(item.date_time)})
    by_name = {item["name"]: item for item in files}
    need("PUBLICATION.json" not in by_name, "no original root PUBLICATION was emitted")
    for expected in manifest["required_original_members"]:
        observed = by_name.get(expected["member"])
        need(observed is not None and observed["bytes"] == expected["bytes"] and
             observed["sha256"] == expected["sha256"] and
             (expected.get("blob") is None or observed["blob"] == expected["blob"]),
             "required original control/source/audit/diagnostic member " + expected["member"])
    index = {"schema": "R94_COMPLETE_ORIGINAL_MEMBER_METADATA_V1", "scope": "TRANSPORT_ONLY",
             "original_artifact": manifest["original"], "file_count": len(files),
             "expanded_bytes": total, "directories": directories, "members": files,
             "mathematical_acceptance": None}
    save_exact(WORK / "outputs" / "original-member-metadata.json", json_bytes(index))
    return files

def preserve_readables(files):
    phase("preserve_complete_utf8_originals")
    records, texts = [], {}
    for item in files:
        if PurePosixPath(item["name"]).suffix.lower() not in (".json", ".log", ".lean", ".txt", ".py"):
            continue
        raw = (WORK / "members" / safe_name(item["name"])).read_bytes()
        need(len(raw) == item["bytes"] and sha(raw) == item["sha256"], "original text member hash")
        text = raw.decode("utf-8", errors="strict")
        need(text.encode("utf-8") == raw, "complete reversible UTF8")
        key = item["sha256"]
        if key in texts:
            need(texts[key]["text"] == text and texts[key]["bytes"] == len(raw),
                 "exact duplicate text identity")
        else:
            texts[key] = {"bytes": len(raw), "blob": item["blob"], "text": text}
        records.append({"name": item["name"], "bytes": item["bytes"],
                        "sha256": key, "blob": item["blob"], "text_ref_sha256": key})
    value = {"schema": "R94_COMPLETE_DEDUPLICATED_ORIGINAL_UTF8_V1",
             "scope": "TRANSPORT_ONLY", "file_count": len(records),
             "unique_text_count": len(texts), "records": records, "utf8_texts": texts,
             "reconstruction": "For every record, UTF8-encode utf8_texts[text_ref_sha256].text; "
                               "length, SHA256 and Git blob must equal that record.",
             "mathematical_acceptance": None}
    raw = json_bytes(value)
    need(len(raw) <= MAX_READABLES, "complete readable-originals JSON exceeds 8 MiB; no truncation")
    save_exact(WORK / "outputs" / "readable-originals.json", raw)
    return {"bytes": len(raw), "sha256": sha(raw), "records": len(records),
            "unique_texts": len(texts), "complete": True}

def make_exact_member_tar(files):
    phase("make_deterministic_exact_member_carrier")
    output = WORK / "cache" / "original-members.tar.gz"
    need(not output.exists(), "carrier output collision")
    with output.open("xb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0, compresslevel=9) as gz:
            with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as archive:
                for item in files:
                    budget()
                    info = tarfile.TarInfo(item["name"])
                    info.size, info.mode, info.mtime = item["bytes"], 0o444, 0
                    info.uid, info.gid, info.uname, info.gname = 0, 0, "", ""
                    info.pax_headers = {}
                    with (WORK / "members" / safe_name(item["name"])).open("rb") as stream:
                        archive.addfile(info, stream)
    need(output.stat().st_size <= MAX_EXPANDED + 4 * MIB, "bounded deterministic carrier")
    observed = []
    expected = {item["name"]: item for item in files}
    with tarfile.open(output, mode="r:gz") as archive:
        for item in archive:
            budget()
            need(item.isfile() and item.name in expected and item.name not in observed,
                 "exact regular carrier members")
            binding = expected[item.name]
            need(item.size == binding["bytes"] and item.mode == 0o444 and item.mtime == 0 and
                 item.uid == 0 and item.gid == 0 and item.uname == "" and item.gname == "",
                 "normalized deterministic tar metadata")
            count, hasher = 0, hashlib.sha256()
            with archive.extractfile(item) as stream:
                for block in iter(lambda: stream.read(MIB), b""):
                    count += len(block)
                    need(count <= binding["bytes"], "carrier member bound")
                    hasher.update(block)
            need(count == binding["bytes"] and hasher.hexdigest() == binding["sha256"],
                 "carrier preserves each exact original member")
            observed.append(item.name)
    need(observed == [item["name"] for item in files], "all 206 original members, sorted exact")
    output.chmod(0o444)
    return output

def split_carrier(path, directory, manifest, format_name):
    offset, parts = 0, []
    with path.open("rb") as stream:
        while True:
            budget()
            raw = stream.read(CHUNK)
            if not raw:
                break
            name = directory + "/part-%03d.bin" % len(parts)
            save_exact(WORK / "outputs" / safe_name(name), raw)
            parts.append(dict(pin(raw), index=len(parts), offset=offset, member=name,
                              path=manifest["publication_prefix"] + name))
            offset += len(raw)
    need(offset == path.stat().st_size and len(parts) <= 130, "complete bounded carrier chunks")
    value = {"schema": "R94_EXACT_ORIGINAL_CARRIER_PARTS_V1", "scope": "TRANSPORT_ONLY",
             "format": format_name, "bytes": offset, "sha256": digest(path),
             "chunk_bytes": CHUNK, "parts": parts,
             "original_artifact_id": manifest["original"]["artifact_id"],
             "original_run_id": manifest["original"]["run_id"],
             "mathematical_acceptance": None}
    save_exact(WORK / "outputs" / (directory + ".json"), json_bytes(value))
    return value

def publish_blob(raw):
    budget()
    p = pin(raw)
    need(len(raw) <= MAX_READABLES, "bounded published Git blob")
    if p["blob"] in STATE["published_blobs"]:
        need(STATE["published_blobs"][p["blob"]] == p, "cached published blob identity")
        return p
    need(len(STATE["published_blobs"]) < 300, "finite content-addressed mutation budget")
    payload = {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}
    try:
        result = api_json("/git/blobs", "POST", payload)
        need(result["sha"] == p["blob"], "published content-addressed blob SHA")
    except AmbiguousMutation:
        result = api_json("/git/blobs/" + p["blob"])
        need(result["sha"] == p["blob"] and result["size"] == p["bytes"] and
             result["encoding"] == "base64", "resolve only exact expected content-addressed blob")
        recovered = base64.b64decode(result["content"])
        exact(recovered, p, "ambiguously published blob")
    STATE["published_blobs"][p["blob"]] = p
    save_state()
    return p

def collect_output_pins(manifest):
    result = []
    for path in sorted((WORK / "outputs").rglob("*")):
        if path.is_dir():
            continue
        need(path.is_file() and not path.is_symlink(), "regular recovery output")
        member = path.relative_to(WORK / "outputs").as_posix()
        safe_name(member)
        result.append(dict(local_file_pin(path), path=manifest["publication_prefix"] + member,
                           output_member=member))
    need(len(result) <= 300, "finite output set")
    return result

def publish_outputs(manifest, source, before_controls, recovery):
    phase("publish_content_addressed_recovery")
    need(ref_sha(manifest["recovery_branch"]) == source["sha"],
         "expected source lease before publication")
    need(ref_sha(manifest["native_branch"]) == manifest["original"]["source_commit"],
         "native branch unchanged before publication")
    need(protected_controls(manifest, Path(os.environ["GITHUB_WORKSPACE"]).resolve()) ==
         before_controls, "local protected controls unchanged")
    original_output_pins = collect_output_pins(manifest)
    report = {"schema": "R94_REMAINING11_ORIGINAL_RECOVERY_REPORT_V1",
              "status": "TRANSPORT_ONLY_ORIGINAL_BYTES_VERIFIED",
              "repository": REPOSITORY, "transport_source": source["sha"],
              "transport_tree": source["tree"]["sha"], "original": manifest["original"],
              "three_transport_source_pins": STATE["source_bindings"],
              "original_member_count": 206, "recovery": recovery,
              "outputs": original_output_pins,
              "protected_native_controls": before_controls,
              "protected_root_trees": manifest["protected_root_trees"],
              "original_workflow_conclusion": "failure",
              "original_publication": manifest["original_publication"],
              "later_native_consumer_requires_separate_recovery_schema_review": True,
              "original_stage_semantics": "Unmodified receipts only; not evaluated by this transport.",
              "proof_processes": no_external_process_claim(),
              "mathematical_acceptance": None, "canonical_active_integration": False,
              "original_native_branch_mutated": False}
    save_exact(WORK / "outputs" / "transport-report.json", json_bytes(report))
    before_publication = collect_output_pins(manifest)
    publication = {"schema": "R94_REMAINING11_ORIGINAL_RECOVERY_PUBLICATION_V1",
                   "status": "TRANSPORT_ONLY",
                   "repository": REPOSITORY, "branch": manifest["recovery_branch"],
                   "transport_source": source["sha"], "original": manifest["original"],
                   "original_publication": manifest["original_publication"],
                   "legacy_publication_envelope": False,
                   "later_native_consumer_requires_separate_recovery_schema_review": True,
                   "files": before_publication,
                   "readables": manifest["publication_prefix"] + "readable-originals.json",
                   "member_metadata": manifest["publication_prefix"] + "original-member-metadata.json",
                   "zip_parts": manifest["publication_prefix"] + "original-zip-parts.json",
                   "tar_gz_parts": manifest["publication_prefix"] + "original-carrier-parts.json",
                   "first_failure_copy": manifest["publication_prefix"] + "first-failure-original.log",
                   "mathematical_acceptance": None, "native_acceptance": None,
                   "canonical_active_integration": False}
    save_exact(WORK / "outputs" / "TRANSPORT_PUBLICATION.json", json_bytes(publication))
    entries = collect_output_pins(manifest)
    for item in entries:
        raw = (WORK / "outputs" / safe_name(item["output_member"])).read_bytes()
        exact(raw, item, item["output_member"])
        actual = publish_blob(raw)
        need(actual["blob"] == item["blob"], "all recovery files published exactly")
    phase("publish_recovery_tree_and_commit")
    need(ref_sha(manifest["recovery_branch"]) == source["sha"], "fresh transport source lease")
    tree = api_json("/git/trees", "POST", {
        "base_tree": source["tree"]["sha"],
        "tree": [{"path": p["path"], "mode": "100644", "type": "blob", "sha": p["blob"]}
                 for p in entries]})
    tree_sha = tree["sha"]
    actual_root = {x["path"]: x for x in git_tree(tree_sha)["tree"]}
    source_root = {x["path"]: x for x in git_tree(source["tree"]["sha"])["tree"]}
    need(set(actual_root) == set(source_root), "no new repository root path")
    for name, previous in source_root.items():
        if name != "research":
            need(actual_root[name] == previous, "all other root entries unchanged")
    for name, expected in manifest["protected_root_trees"].items():
        need(actual_root[name]["sha"] == expected, "protected canonical root after publication")
    for item in manifest["protected_native_controls"] + manifest["protected_extra_files"]:
        observed = tree_member(tree_sha, item["path"])
        need(observed["sha"] == item["blob"] and observed["size"] == item["bytes"],
             "native control/publisher retained in recovery tree")
    for item in entries:
        observed = tree_member(tree_sha, item["path"])
        need(observed["type"] == "blob" and observed["mode"] == "100644" and
             observed["sha"] == item["blob"] and observed["size"] == item["bytes"],
             "complete published recovery file map")
    message = ("[skip ci] R94 TRANSPORT_ONLY recover original remaining11 run " +
               str(manifest["original"]["run_id"]) + "-1")
    commit = api_json("/git/commits", "POST",
                      {"message": message, "tree": tree_sha, "parents": [source["sha"]]})
    need(commit["tree"]["sha"] == tree_sha and
         [p["sha"] for p in commit["parents"]] == [source["sha"]],
         "recovery commit tree and sole transport-source parent")
    comparison = api_json("/compare/" + source["sha"] + "..." + commit["sha"])
    need(comparison["base_commit"]["sha"] == source["sha"] and
         comparison["merge_base_commit"]["sha"] == source["sha"] and
         comparison["ahead_by"] == 1 and comparison["behind_by"] == 0 and
         comparison["total_commits"] == 1 and len(comparison["files"]) == len(entries),
         "complete one-commit recovery comparison")
    need({f["filename"]: f["sha"] for f in comparison["files"]} ==
         {p["path"]: p["blob"] for p in entries} and
         all(f["status"] == "added" for f in comparison["files"]),
         "only declared new recovery paths; zero replacements")
    STATE["prepared_evidence_commit"] = commit["sha"]
    STATE["prepared_evidence_tree"] = tree_sha
    STATE["publication_pin"] = next(p for p in entries if p["output_member"] == "TRANSPORT_PUBLICATION.json")
    save_state()
    route = "/git/refs/heads/" + urllib.parse.quote(manifest["recovery_branch"], safe="")
    for _ in range(96):
        need(ref_sha(manifest["native_branch"]) == manifest["original"]["source_commit"],
             "native branch retained before final transport ref")
        observed = ref_sha(manifest["recovery_branch"])
        need(observed == source["sha"], "nonforce expected transport-source lease")
        try:
            response = api_json(route, "PATCH", {"sha": commit["sha"], "force": False},
                                rate_retry=False)
            need(response["object"]["sha"] == commit["sha"], "exact recovery ref response")
            break
        except RateLimited as limit:
            pause(limit.seconds)
        except AmbiguousMutation:
            need(ref_sha(manifest["recovery_branch"]) == commit["sha"],
                 "ambiguous ref mutation unresolved; no retry")
            break
    else:
        raise RuntimeError("finite ref rate-retry budget exhausted")
    need(ref_sha(manifest["recovery_branch"]) == commit["sha"], "exact recovery post-ref")
    need(ref_sha(manifest["native_branch"]) == manifest["original"]["source_commit"],
         "original native branch still exact")
    STATE["publication_complete"] = True
    STATE["phase"] = "TRANSPORT_ONLY_COMPLETE"
    save_state()
    outcome = {"schema": "R94_ORIGINAL_RECOVERY_FINITE_REF_OUTCOME_V1",
               "status": "TRANSPORT_ONLY_COMPLETE", "branch": manifest["recovery_branch"],
               "expected_old": source["sha"], "force": False,
               "commit": commit["sha"], "tree": tree_sha,
               "publication": STATE["publication_pin"], "files": len(entries),
               "native_branch_unchanged": manifest["original"]["source_commit"],
               "mathematical_acceptance": None}
    save_exact(WORK / "publication-outcome.json", json_bytes(outcome))
    return outcome


def safety_self_checks():
    """Local fixtures only: no network, original archive or subprocess."""
    passed = []
    for name in ("plain.json", "a/b-c_1.lean", "targets/01_Test/proof.log"):
        need(safe_name(name) == name, "positive safe-name fixture")
        passed.append("safe-name")
    for name in ("", "../escape", "/absolute", "a//b", "a/./b", "a/../b",
                 "a\\b", "a:b", "a/", "a\x00b"):
        rejected = False
        try:
            safe_name(name)
        except ValueError:
            rejected = True
        need(rejected, "negative safe-name fixture")
        passed.append("unsafe-name-rejected")
    rejected = False
    try:
        decode(b'{"same":1,"same":2}')
    except ValueError:
        rejected = True
    need(rejected, "duplicate-JSON fixture")
    passed.append("duplicate-json-rejected")
    for event in ("subprocess.Popen", "os.system", "os.fork", "os.exec"):
        rejected = False
        try:
            no_processes(event, ())
        except RuntimeError:
            rejected = True
        need(rejected, "process-audit fixture")
        passed.append("process-event-blocked")
    count = len(STATE["redirects"])
    redirect = SafeRedirect()
    req = urllib.request.Request(API + "/actions/artifacts/17888189171/zip",
                                 headers={"Authorization": "Bearer SYNTHETIC_TEST_ONLY"})
    forwarded = redirect.redirect_request(req, None, 302, "", {},
                                          "https://example.blob.core.windows.net/archive")
    need(forwarded.get_header("Authorization") is None, "cross-host auth fixture")
    same = redirect.redirect_request(req, None, 302, "", {},
                                    API + "/actions/artifacts/17888189171/zip")
    need(same.get_header("Authorization") == "Bearer SYNTHETIC_TEST_ONLY",
         "same-host auth fixture")
    for bad in ("http://example.blob.core.windows.net/archive", "https://unrelated.invalid/archive"):
        rejected = False
        try:
            redirect.redirect_request(req, None, 302, "", {}, bad)
        except ValueError:
            rejected = True
        need(rejected, "redirect safety fixture")
    del STATE["redirects"][count:]
    passed.extend(["cross-host-auth-stripped", "same-host-auth-kept",
                   "HTTP-rejected", "foreign-host-rejected"])
    STATE["synthetic_safety_checks"] = {"count": len(passed), "passed": passed,
                                       "network_requests": 0, "child_processes": 0}
    save_state()

def run_recovery(manifest, manifest_raw, root):
    source, before = bind_before_download(manifest, manifest_raw, root)
    original_zip = obtain_original_zip(manifest)
    files = extract_original(manifest, original_zip)
    failure = manifest["pinned_first_failure"]
    failure_raw = (WORK / "members" / safe_name(failure["member"])).read_bytes()
    need(len(failure_raw) == failure["bytes"] and sha(failure_raw) == failure["sha256"],
         "exact original first-failure diagnostic")
    save_exact(WORK / "outputs" / "first-failure-original.log", failure_raw)
    readable = preserve_readables(files)
    carrier = make_exact_member_tar(files)
    zip_parts = split_carrier(original_zip, "original-zip-parts", manifest, "zip")
    tar_parts = split_carrier(carrier, "original-carrier-parts", manifest, "tar.gz")
    need(protected_controls(manifest, root) == before, "protected controls after local transport")
    need(ref_sha(manifest["native_branch"]) == manifest["original"]["source_commit"],
         "native branch unchanged after byte recovery")
    recovery = {"zip": zip_parts, "exact_member_tar_gz": tar_parts,
                "readables": readable, "first_failure": failure,
                "file_count": len(files), "member_bytes_total": sum(x["bytes"] for x in files),
                "successful_original_downloads": STATE["successful_original_zip_downloads"],
                "cached_success_used": STATE["cache_reused"]}
    return publish_outputs(manifest, source, before, recovery)

def sanitized_error(error):
    text = str(error)
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        text = text.replace(token, "[TOKEN]")
    text = re.sub(r"https?://\S+", "[URL]", text)
    return type(error).__name__ + ": " + text[:1500]

def terminate(signum, frame):
    raise RuntimeError("Recovery terminated; preserve local authenticated bytes")

def main():
    global WORK, OPENER
    parser = argparse.ArgumentParser(description="Transport one completed original artifact only")
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--work", required=True)
    args = parser.parse_args()
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    temp_root = Path(os.environ["RUNNER_TEMP"]).resolve()
    work = Path(args.work).resolve()
    need(work.is_relative_to(temp_root) and work != temp_root and
         not work.is_relative_to(root), "private runner-temp recovery workspace")
    need(not work.is_symlink(), "no symlink recovery workspace")
    work.mkdir(mode=0o700, parents=True, exist_ok=True)
    WORK = work
    for directory in ("cache", "outputs"):
        path = WORK / directory
        need(not path.is_symlink(), "no symlink output directory")
        path.mkdir(mode=0o700, exist_ok=True)
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024 ** 3, 8 * 1024 ** 3))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * MIB, 64 * MIB))
    affinity = sorted(os.sched_getaffinity(0))
    need(bool(affinity), "available CPU affinity")
    os.sched_setaffinity(0, {affinity[0]})
    need(len(os.sched_getaffinity(0)) == 1, "one CPU")
    sys.addaudithook(no_processes)
    signal.signal(signal.SIGTERM, terminate)
    OPENER = urllib.request.build_opener(SafeRedirect())
    manifest_path = root / safe_name(args.manifest)
    need(manifest_path.is_file() and not manifest_path.is_symlink(), "manifest regular file")
    manifest_raw = manifest_path.read_bytes()
    need(len(manifest_raw) <= 4 * MIB, "bounded recovery manifest")
    manifest = decode(manifest_raw)
    need(manifest_path == root / safe_name(manifest["manifest_path"]), "exact manifest path")
    STATE["manifest_pin"] = pin(manifest_raw)
    STATE["started_utc"] = utc_now()
    STATE["limits_applied"] = {"address_space_bytes": 8 * 1024 ** 3,
                              "stack_bytes": 64 * MIB, "cpus": 1, "wall_seconds": 4500}
    save_state()
    try:
        safety_self_checks()
        result = run_recovery(manifest, manifest_raw, root)
        print(json.dumps({"status": result["status"], "commit": result["commit"],
                          "publication_blob": result["publication"]["blob"],
                          "mathematical_acceptance": None}, sort_keys=True))
        return 0
    except BaseException as error:
        STATE["failure"] = sanitized_error(error)
        STATE["failed_phase"] = STATE["phase"]
        STATE["phase"] = "TRANSPORT_ONLY_INCOMPLETE"
        STATE["mathematical_acceptance"] = None
        save_state()
        failure = {"schema": "R94_ORIGINAL_RECOVERY_FAILURE_V1",
                   "status": "TRANSPORT_ONLY_INCOMPLETE", "error": STATE["failure"],
                   "phase": STATE["failed_phase"], "source_sha": STATE.get("source_sha"),
                   "prepared_evidence_commit": STATE.get("prepared_evidence_commit"),
                   "successful_original_zip_downloads": STATE["successful_original_zip_downloads"],
                   "cached_original": STATE.get("original_zip"),
                   "published_content_addressed_blobs": STATE["published_blobs"],
                   "proof_processes": no_external_process_claim(),
                   "mathematical_acceptance": None, "native_acceptance": None}
        (WORK / "recovery-failure.json").write_bytes(json_bytes(failure))
        print(json.dumps({"status": failure["status"], "phase": failure["phase"],
                          "error": failure["error"], "mathematical_acceptance": None},
                         sort_keys=True), file=sys.stderr)
        return 1

if __name__ == "__main__":
    sys.exit(main())
