#!/usr/bin/env python3
"""Partition one accepted artifact as opaque bytes. Never open its ZIP."""
from pathlib import Path
import argparse, hashlib, json, os, resource, signal, sys, time
import urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-runtime-artifact-parts"
BASE = "64b33f91b1209f786f9252980b3fabf8b201c6f8"
ARTIFACT = 17787232837
RUN = 51633570641
SIZE = 964151560
SHA = "2f1439952fabfd420096a1392c1466d1e2dea76d3ee9e5858f9f94559d5041e0"
CHUNK = 67108864
COUNT = 15
READ = 1048576

class TransferFailure(RuntimeError):
    pass

def require(ok, code):
    if not ok:
        raise TransferFailure(code)

def digest(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(READ), b""):
            value.update(block)
    return value.hexdigest()

def atomic(path, value):
    path = Path(path)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

def alarm(signum, frame):
    raise TransferFailure("download_wall_limit")

def interrupted(signum, frame):
    raise TransferFailure("controller_interrupted")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def location(value):
    require(isinstance(value, str) and 0 < len(value) <= 16384, "redirect_length")
    p = urllib.parse.urlsplit(value)
    require(p.scheme == "https" and p.hostname and not p.username and not p.password
            and not p.fragment, "redirect_scheme")
    return value

def authenticated(opener, token, suffix):
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT) + suffix,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-opaque-runtime-parts"})
    return opener.open(request, timeout=30)

def metadata(opener, token):
    with authenticated(opener, token, "") as response:
        require(response.status == 200, "metadata_status")
        raw = response.read(1048577)
    require(len(raw) <= 1048576, "metadata_bound")
    item = json.loads(raw)
    require(item["id"] == ARTIFACT and item["size_in_bytes"] == SIZE, "metadata_identity")
    require(item["expired"] is False, "artifact_expired")
    require(item["digest"] == "sha256:" + SHA, "metadata_digest")
    require(item["workflow_run"]["id"] == RUN and item["workflow_run"]["head_sha"] == BASE, "metadata_run")
    return {key: item[key] for key in ("id", "name", "size_in_bytes", "digest", "expired")}

def download_response(opener, token):
    # One archive locator request; authorization is never forwarded to storage.
    try:
        response = authenticated(opener, token, "/zip")
        require(response.status == 200, "archive_api_status")
        return response
    except urllib.error.HTTPError as error:
        require(error.code in (302, 303, 307, 308), "archive_locator_status")
        url = location(error.headers.get("Location"))
        error.close()
    for _ in range(6):
        request = urllib.request.Request(url, headers={"User-Agent": "p196-opaque-runtime-parts"})
        try:
            response = opener.open(request, timeout=30)
            require(response.status == 200, "storage_status")
            return response
        except urllib.error.HTTPError as error:
            require(error.code in (302, 303, 307, 308), "storage_status")
            url = location(error.headers.get("Location"))
            error.close()
    raise TransferFailure("storage_redirect_limit")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--root", required=True)
    args = parser.parse_args()
    require(__debug__, "python_optimization_forbidden")
    root = Path(args.root).absolute()
    evidence = root / "evidence"
    require(root.is_dir() and not root.is_symlink(), "root_missing")
    require(evidence.is_dir() and not evidence.is_symlink(), "evidence_missing")
    receipt = evidence / "PARTITION_RECEIPT.json"
    started = time.monotonic()
    record = {
        "schema": "p196-opaque-runtime-parts-receipt-v1", "status": "starting", "stage": "preflight",
        "repository": REPO, "branch": BRANCH, "source_commit": os.environ.get("GITHUB_SHA"),
        "workflow_run": os.environ.get("GITHUB_RUN_ID"), "workflow_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "archive_interpretations": 0, "runtime_rebuilds": 0, "git_bundle_rebuilds": 0,
        "P196_proof_builds": 0, "P196_replays": 0, "data_queries": 0,
        "archive_download_requests": 0, "download_retries": 0,
    }
    atomic(receipt, record)
    code = 1
    try:
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGALRM, alarm)
        require(os.environ.get("GITHUB_REPOSITORY") == REPO, "repository")
        require(os.environ.get("GITHUB_REF_NAME") == BRANCH, "branch")
        require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "attempt")
        pins = Path(args.pins).resolve()
        require(digest(pins) == os.environ["PINS_SHA256"], "plan_sha")
        plan = json.loads(pins.read_text())
        require(plan["branch"] == BRANCH and plan["base_commit"] == BASE, "plan_context")
        require(plan["controller_sha256"] == digest(__file__), "controller_sha")
        require(plan["original"] == {"artifact_id": ARTIFACT, "run_id": RUN, "bytes": SIZE,
                "sha256": SHA, "source_commit": BASE}, "plan_original")
        require(plan["partition"] == {"chunk_bytes": CHUNK, "chunks": COUNT, "full_chunks": 14,
                "last_chunk_bytes": 24627464, "last_offset": 939524096,
                "interpretation": "OPAQUE_BYTES_ONLY", "identical_manifest_per_chunk": True}, "plan_partition")
        require(plan["limits"]["controller_cpu_seconds"] == 1200
                and plan["limits"]["address_space_bytes"] == 8589934592
                and plan["limits"]["download_wall_seconds"] == 600
                and plan["limits"]["cpu_affinity_count"] == 1, "plan_limits")
        require(not os.path.lexists(root / "work") and not os.path.lexists(root / "parts"), "existing_attempt")
        (root / "work").mkdir()
        (root / "parts").mkdir()
        cpus = os.sched_getaffinity(0)
        require(bool(cpus), "cpu_unavailable")
        os.sched_setaffinity(0, {min(cpus)})
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        record.update(plan_sha256=digest(pins), controller_sha256=digest(__file__),
                      cpu_affinity=sorted(os.sched_getaffinity(0)),
                      address_space_bytes=8589934592, controller_cpu_seconds=1200,
                      download_wall_seconds=600, stage="download")
        token = os.environ.pop("GH_TOKEN", None)
        require(isinstance(token, str) and bool(token), "download_token_missing")
        atomic(receipt, record)
        # The alarm bounds metadata, the one locator request and the entire transfer.
        signal.setitimer(signal.ITIMER_REAL, 600)
        opener = urllib.request.build_opener(NoRedirect())
        atomic(evidence / "ORIGINAL_ARTIFACT.json", metadata(opener, token))
        record["archive_download_requests"] = 1
        atomic(receipt, record)
        response = download_response(opener, token)
        del token
        partial = root / "work" / "original.zip.partial"
        whole, count = hashlib.sha256(), 0
        with response, partial.open("xb") as output:
            length = response.headers.get("Content-Length")
            if length is not None:
                require(length.isdecimal() and int(length) == SIZE, "response_length")
            while True:
                block = response.read(READ)
                if not block:
                    break
                count += len(block)
                require(count <= SIZE, "download_excess_bytes")
                output.write(block)
                whole.update(block)
                if count % CHUNK == 0:
                    record["downloaded_bytes"] = count
                    atomic(receipt, record)
            output.flush()
            os.fsync(output.fileno())
        signal.setitimer(signal.ITIMER_REAL, 0)
        require(count == SIZE and whole.hexdigest() == SHA, "download_identity")
        original = root / "work" / "original.zip"
        partial.replace(original)
        original.chmod(0o444)
        record.update(stage="partition", downloaded_bytes=count, original_sha256=whole.hexdigest())
        atomic(receipt, record)
        chunks, offset = [], 0
        whole2 = hashlib.sha256()
        with original.open("rb") as stream:
            for index in range(COUNT):
                length = min(CHUNK, SIZE-offset)
                require(0 < length <= CHUNK, "chunk_length")
                directory = root / "parts" / ("%02d" % index)
                directory.mkdir()
                filename = "part-%02d.bin" % index
                target = directory / filename
                part_hash, written = hashlib.sha256(), 0
                with target.open("xb") as output:
                    while written < length:
                        block = stream.read(min(READ, length-written))
                        require(bool(block), "partition_short_read")
                        output.write(block)
                        part_hash.update(block)
                        whole2.update(block)
                        written += len(block)
                    output.flush()
                    os.fsync(output.fileno())
                target.chmod(0o444)
                require(target.stat().st_size == length and digest(target) == part_hash.hexdigest(), "part_readback")
                chunks.append({"index": index, "offset": offset, "length": length,
                               "filename": filename, "sha256": part_hash.hexdigest()})
                offset += length
            require(stream.read(1) == b"", "partition_extra_bytes")
        require(offset == SIZE and whole2.hexdigest() == SHA, "partition_whole")
        require(chunks[-1]["offset"] == 939524096 and chunks[-1]["length"] == 24627464, "last_part")
        require(all(x["length"] == CHUNK for x in chunks[:-1]), "full_parts")
        manifest = {
            "schema": "p196-opaque-runtime-parts-v1", "status": "OPAQUE_BYTES_PARTITION_PASS",
            "original": plan["original"], "chunk_bytes": CHUNK, "chunk_count": COUNT, "chunks": chunks,
            "join_rule": "Concatenate filenames in increasing index, then require original bytes and SHA256.",
            "archive_interpreted": False, "runtime_or_bundle_rebuilt": False, "P196_proof_or_data_query": False,
        }
        raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
        require(len(raw) <= 65536, "manifest_bound")
        manifest_sha = hashlib.sha256(raw).hexdigest()
        (evidence / "PARTS.json").write_bytes(raw)
        for index in range(COUNT):
            directory = root / "parts" / ("%02d" % index)
            target = directory / "PARTS.json"
            target.write_bytes(raw)
            target.chmod(0o444)
            require(digest(target) == manifest_sha, "manifest_copy")
            require({p.name for p in directory.iterdir()} == {"PARTS.json", "part-%02d.bin" % index},
                    "part_directory_members")
        # Hash actual output concatenation without reconstructing a second ZIP.
        joined, total = hashlib.sha256(), 0
        for item in chunks:
            part = root / "parts" / ("%02d" % item["index"]) / item["filename"]
            with part.open("rb") as stream:
                for block in iter(lambda: stream.read(READ), b""):
                    joined.update(block)
                    total += len(block)
        require(total == SIZE and joined.hexdigest() == SHA, "joined_readback")
        require(digest(original) == SHA, "original_unchanged")
        require(digest(pins) == record["plan_sha256"] == os.environ["PINS_SHA256"], "plan_unchanged")
        require(digest(__file__) == record["controller_sha256"], "controller_unchanged")
        record.update(status="OPAQUE_BYTES_PARTITION_PASS", stage="complete", chunks=COUNT,
                      parts_manifest_sha256=manifest_sha, parts_manifest_bytes=len(raw),
                      total_chunk_payload_bytes=total, maximum_chunk_payload_bytes=CHUNK,
                      maximum_upload_input_bytes=CHUNK+len(raw), uploaded_wrapper_size_is_separate=True,
                      all_manifest_copies_identical=True, actual_joined_sha256=joined.hexdigest())
        code = 0
    except BaseException as error:
        # A network exception may contain a signed URL. Never export its text or traceback.
        record.update(status="failed", failure_type=type(error).__name__)
        if isinstance(error, TransferFailure):
            record["failure_code"] = str(error)
        if isinstance(error, urllib.error.HTTPError):
            record["http_status"] = error.code
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        record["elapsed_seconds"] = time.monotonic()-started
        atomic(receipt, record)
        print(json.dumps({"status": record["status"], "stage": record["stage"],
                          "receipt": str(receipt), "chunks": record.get("chunks"),
                          "failure_code": record.get("failure_code")}, sort_keys=True), flush=True)
    return code

if __name__ == "__main__":
    raise SystemExit(main())
