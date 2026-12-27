#!/usr/bin/env python3
"""Preserve verified recovery bytes as bounded immutable Git blobs only."""
from __future__ import annotations
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import signal
import time
import urllib.error
import urllib.request

from extract import CASE, REPO, ROOT, OUT, NoRedirect, matches, need, pins, release_guard

MAX_FILES = 160
MAX_BYTES = 2 * 1024 * 1024
JOURNAL = {"case_id": CASE, "status": "STARTING", "blob_posts": 0,
           "blob_readbacks": 0, "published": [], "operations": [],
           "ref_operations": 0, "artifact_requests": 0, "job_log_requests": 0,
           "compiler_invocations": 0, "solver_invocations": 0, "automatic_retries": 0}
START = time.monotonic()
PUB = OUT / "publication"

def jb(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()

def exclusive(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)

def checkpoint():
    JOURNAL["elapsed_seconds"] = time.monotonic() - START
    temp = PUB / "journal.next.json"
    temp.write_bytes(jb(JOURNAL))
    os.replace(temp, PUB / "journal.json")

def request(method, endpoint, payload, token, label):
    base = "https://api.github.com/repos/" + REPO + "/git/blobs"
    if method == "POST":
        need(endpoint == base and JOURNAL["blob_posts"] < MAX_FILES, "Blob POST budget or endpoint")
        JOURNAL["blob_posts"] += 1
    else:
        need(method == "GET" and endpoint.startswith(base + "/")
             and len(endpoint.rsplit("/", 1)[1]) == 40
             and all(c in "0123456789abcdef" for c in endpoint.rsplit("/", 1)[1])
             and JOURNAL["blob_readbacks"] < MAX_FILES, "Blob GET budget or endpoint")
        JOURNAL["blob_readbacks"] += 1
    serial = len(JOURNAL["operations"])
    JOURNAL["operations"].append({"serial": serial, "method": method,
                                  "endpoint": endpoint, "label": label,
                                  "state": "DISPATCH_INTENT_RECORDED"})
    checkpoint()
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": CASE}
    body = None
    if payload is not None:
        body = json.dumps(payload, separators=(",", ":")).encode()
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(endpoint, data=body, headers=headers, method=method)
    try:
        response = urllib.request.build_opener(NoRedirect).open(req, timeout=90)
    except urllib.error.HTTPError as exc:
        raw = exc.read(6 * 1024 * 1024 + 1)
        truncated = len(raw) > 6 * 1024 * 1024
        raw = raw[:6 * 1024 * 1024]
        exclusive(PUB / ("%03d_%s_http_error.bin" % (serial, method.lower())), raw)
        JOURNAL["operations"][serial].update({
            "state": "RAW_HTTP_ERROR_SAVED", "http_status": exc.code,
            "response": pins(raw), "truncated": truncated})
        exc.close()
        checkpoint()
        raise ValueError("Git blob request returned HTTP error; no retry") from None
    with response:
        need(response.status == (201 if method == "POST" else 200), "Unexpected Git blob status")
        raw = response.read(6 * 1024 * 1024 + 1)
        need(len(raw) <= 6 * 1024 * 1024, "Git response exceeds bound")
    exclusive(PUB / ("%03d_%s.json" % (serial, method.lower())), raw)
    # Raw response is preserved before JSON parsing or identity assertions.
    parsed = json.loads(raw)
    JOURNAL["operations"][serial]["state"] = "RAW_RESPONSE_SAVED"
    JOURNAL["operations"][serial]["response"] = pins(raw)
    checkpoint()
    return parsed

def publish(raw, relative, token):
    need(len(raw) <= MAX_BYTES, "Immutable blob exceeds 2 MiB")
    expected = pins(raw)
    base = "https://api.github.com/repos/" + REPO + "/git/blobs"
    response = request("POST", base,
                       {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")},
                       token, relative)
    need(response.get("sha") == expected["git_blob"], "Create-blob SHA differs")
    readback = request("GET", base + "/" + expected["git_blob"], None, token, relative)
    need(readback.get("encoding") == "base64" and readback.get("sha") == expected["git_blob"]
         and readback.get("size") == len(raw), "Blob readback header differs")
    decoded = base64.b64decode("".join(readback["content"].split()), validate=True)
    need(decoded == raw and pins(decoded) == expected, "Complete remote byte readback differs")
    row = {"path": relative, "pin": expected, "remote_created": True,
           "full_readback_exact": True}
    JOURNAL["published"].append(row)
    checkpoint()
    return row

def safe_file(relative):
    p = PurePosixPath(relative)
    need(relative and not relative.startswith("/") and p.parts and ".." not in p.parts
         and "\\" not in relative and ":" not in p.parts[0], "Unsafe publication path")
    path = OUT / relative
    need(path.is_file() and not path.is_symlink(), "Publication source missing or symlink")
    need(path.resolve().is_relative_to(OUT.resolve()), "Publication source escapes recovery root")
    need(path.stat().st_size <= MAX_BYTES, "Publication source too large")
    return path

def main():
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    data, input_raw, release_raw, peer_raw = release_guard()
    release = json.loads(release_raw)
    need(release["publish_verified_bytes"] is True
         and release["git_blob_posts_max"] == MAX_FILES
         and release["git_blob_readbacks_max"] == MAX_FILES, "Exact immutable-blob release required")
    need(not PUB.exists(), "Publication directory exists; no resume or retry")
    index_path = OUT / "publication_index.json"
    index_raw = index_path.read_bytes()
    need(len(index_raw) <= MAX_BYTES, "Publication index exceeds bound")
    index = json.loads(index_raw)
    need(index["schema"] == "d64b-checkpoint100-recovery-publication-index-v1"
         and index["case_id"] == CASE, "Wrong recovered-byte index")
    files = index["files"]
    need(len(files) + 2 <= MAX_FILES and len({r["path"] for r in files}) == len(files),
         "Publication file count or uniqueness differs")
    # Bind every full body before the first remote mutation.
    for row in files:
        raw = safe_file(row["path"]).read_bytes()
        need(matches(raw, row["pin"]), "Indexed recovered bytes changed")
    need(sum(r["path"] == "result.json" for r in files) == 1
         and sum(r["path"] == "intent.json" for r in files) == 1,
         "Result and unique extraction intent must be retained")
    result_raw = (OUT / "result.json").read_bytes()
    result = json.loads(result_raw)
    need(result["case_id"] == CASE and result["status"] == index["status"], "Recovery status mismatch")
    need(0 <= result["artifact_api_gets"] <= 4
         and 0 <= result["credential_free_storage_gets"] <= 4, "Observed request budget exceeded")
    need(all(result[k] == 0 for k in ("compiler_invocations", "solver_invocations",
             "job_log_requests", "ref_operations", "automatic_retries")), "Forbidden action recorded")
    allowed = {m["module"]: m for a in data["archives"] for m in a["modules"]}
    recovered = result["modules"]
    need(len({r["module"] for r in recovered}) == len(recovered) <= 25, "Recovered module count")
    for row in recovered:
        expected = allowed[row["module"]]
        need(row["source"] == expected["source"] and row["accepted_key"] == expected["accepted_key"],
             "Recovered source or original accepted key differs")
        need(row["mathematical_credit"] == 0 and row["kernel_replay"] is False,
             "Recovery must not claim new acceptance")
    if result["status"] == "SUCCESS_PARTIAL_DEPENDENCY_RECOVERY":
        need(len(recovered) == 25 and result["maximum_available_parent_count_after_durable_preservation"] == 26
             and result["required_parent_count"] == 51 and result["compile_authorized"] is False,
             "Partial coverage qualification changed")
    else:
        need(result["status"] == "FAILED_STOPPED_NO_RETRY", "Unsupported recovery status")
    PUB.mkdir()
    exclusive(PUB / "intent.json", jb({
        "schema": "d64b-checkpoint100-object-publication-intent-v1", "case_id": CASE,
        "input": pins(input_raw), "root_release": pins(release_raw), "runtime_peer": pins(peer_raw),
        "publication_index": pins(index_raw), "recovery_result": pins(result_raw),
        "planned_blob_posts": len(files) + 2, "planned_full_readbacks": len(files) + 2,
        "automatic_retries": 0, "ref_operations": 0}))
    checkpoint()
    def timeout(_signum, _frame):
        raise TimeoutError("Publication wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(900)
    try:
        token = os.environ["GH_TOKEN"]
        need(token, "Missing immutable-blob publication token")
        for row in files:
            raw = safe_file(row["path"]).read_bytes()
            need(matches(raw, row["pin"]), "Indexed file changed immediately before publication")
            publish(raw, row["path"], token)
        index_receipt = publish(index_raw, "publication_index.json", token)
        manifest = {
            "schema": "d64b-checkpoint100-object-recovery-durable-manifest-v1",
            "case_id": CASE, "recovery_status": result["status"],
            "input": pins(input_raw), "root_release": pins(release_raw),
            "runtime_peer": pins(peer_raw), "publication_index": index_receipt,
            "recovery_result": pins(result_raw), "published": list(JOURNAL["published"]),
            "counts_before_manifest_publication": {
                "blob_posts": JOURNAL["blob_posts"], "full_readbacks": JOURNAL["blob_readbacks"]},
            "expected_final_counts": {"blob_posts": len(files) + 2, "full_readbacks": len(files) + 2},
            "newly_recovered_modules": recovered,
            "maximum_available_parent_count_if_all25_recovered": 26,
            "required_parent_count": 51, "remaining_unlocated": data["remaining_unlocated"],
            "compile_authorized": False, "original_archive_gets": result["artifact_api_gets"],
            "credential_free_storage_gets": result["credential_free_storage_gets"],
            "compiler_invocations": 0, "solver_invocations": 0,
            "job_log_requests": 0, "ref_operations": 0, "automatic_retries": 0,
            "scope": "Full-byte preservation of original accepted objects only. No fresh proof replay."
        }
        manifest_raw = jb(manifest)
        exclusive(PUB / "manifest.json", manifest_raw)
        final = publish(manifest_raw, "publication/manifest.json", token)
        need(JOURNAL["blob_posts"] == len(files) + 2
             and JOURNAL["blob_readbacks"] == len(files) + 2, "Final publication counters differ")
        JOURNAL["status"] = "FULL_BYTE_PUBLICATION_COMPLETE"
        JOURNAL["manifest"] = final["pin"]
        checkpoint()
        completion = {"case_id": CASE, "status": JOURNAL["status"],
                      "recovery_status": result["status"], "manifest": final["pin"],
                      "blob_posts": JOURNAL["blob_posts"], "full_readbacks": JOURNAL["blob_readbacks"],
                      "recovered_modules": len(recovered), "compile_authorized": False}
        exclusive(PUB / "completion.json", jb(completion))
        print(json.dumps(completion, sort_keys=True), flush=True)
        return 0
    except Exception as exc:
        JOURNAL["status"] = "PUBLICATION_STOPPED_NO_RETRY"
        JOURNAL["failure"] = {"type": type(exc).__name__,
            "message": str(exc) if type(exc) in (ValueError, TimeoutError) else "See error type",
            "http_status": getattr(exc, "code", None)}
        checkpoint()
        print(json.dumps({"case_id": CASE, "status": JOURNAL["status"],
                          "blob_posts": JOURNAL["blob_posts"],
                          "full_readbacks": JOURNAL["blob_readbacks"]}, sort_keys=True), flush=True)
        return 1
    finally:
        signal.alarm(0)

if __name__ == "__main__":
    raise SystemExit(main())
