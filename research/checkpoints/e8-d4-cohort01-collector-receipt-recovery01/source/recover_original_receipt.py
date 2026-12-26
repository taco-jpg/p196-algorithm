#!/usr/bin/env python3
"""Recover a separately retained collector receipt after an exec reset.
No original native archive, job log, object body, proof or intake is acquired.
"""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-d4-cohort01-collector-receipt-recovery01"
WORKFLOW = ".github/workflows/research-e8-d4-cohort01-collector-receipt-recovery01.yml"
ORIGINAL_RUN = 51871979812
ORIGINAL_JOB = 160371106742
ORIGINAL_HEAD = "9c224e4dc24607c6dc2f8c42b46d75e5dd7dae18"
ORIGINAL_BRANCH = "research/e8-d4-remaining189-cohort01-result-artifact-publish"
ORIGINAL_WORKFLOW = ".github/workflows/research-e8-d4-remaining189-cohort01-result-artifact-publish.yml"
ARTIFACT_ID = 17882761460
EXPECTED = {17882761460: (627150, "3749408accd4a46d7de5aa463e6f4bd78c7ec0c8b208c039053a8fa29664a7e8", "original_collector_receipt")}
OUTPUT_SLUG = "e8-d4-cohort01-collector-receipt-recovery01"
PREFIX = "reports/research/EightD4CollectorReceiptRecovery01/51871979812"
NATIVE_PREFIX = "reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-d4remaining189split128_01-51869226367"
TOKEN = None
RECEIPT = None
STATE = {"schema": "e8-original-publication-receipt-recovery-v1", "status": "STARTED",
    "original_collector_run": ORIGINAL_RUN, "original_collector_job": ORIGINAL_JOB,
    "original_collector_head": ORIGINAL_HEAD, "original_attempt": 1,
    "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
    "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
    "artifacts": [], "metadata_only": True, "original_log_reacquired": False,
    "native_artifacts_reacquired": False}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, hdrs, newurl):
        return None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def save():
    if RECEIPT is not None:
        temp = RECEIPT.with_suffix(".tmp")
        temp.write_text(json.dumps(STATE, indent=2, sort_keys=True) + "\n")
        temp.replace(RECEIPT)

def stop(signum, frame):
    signal.setitimer(signal.ITIMER_REAL, 0)
    raise TimeoutError("bounded immutable artifact publication")

def request(path, method="GET", body=None, redirect=False):
    assert path.startswith("/") and not path.startswith("//")
    if method == "POST":
        assert path in ("/git/blobs", "/git/trees")
    else:
        assert method == "GET" and body is None
        assert path.startswith(("/actions/", "/git/commits/"))
    raw = None if body is None else json.dumps(body, separators=(",", ":")).encode()
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        data=raw, method=method, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "User-Agent": "e8-exact-foundation-artifact-publication",
        "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(req, timeout=45) as r:
            assert r.status in (200, 201)
            data = r.read(8 * 1024**2 + 1)
            assert len(data) <= 8 * 1024**2
            return json.loads(data)
    except urllib.error.HTTPError as err:
        if redirect and err.code == 302:
            url = err.headers["Location"]
            p = urllib.parse.urlsplit(url)
            assert p.scheme == "https" and p.hostname and not p.username and not p.password
            return url
        raise RuntimeError("GitHub API returned status " + str(err.code)) from None

def upload_blob(data, label):
    expected = git_blob(data)
    record = {"label": label, "bytes": len(data), "sha256": sha(data),
              "expected_git_blob": expected, "status": "STARTED"}
    STATE["uploads"].append(record); save()
    response = request("/git/blobs", "POST",
        {"encoding": "base64", "content": base64.b64encode(data).decode("ascii")})
    assert response["sha"] == expected
    record.update(status="UPLOADED_EXACT", git_blob_sha=response["sha"]); save()
    return expected

def download(aid):
    size, digest, label = EXPECTED[aid]
    a = request("/actions/artifacts/" + str(aid))
    assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]
    assert a["digest"] == "sha256:" + digest
    assert a["workflow_run"]["id"] == ORIGINAL_RUN
    assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD
    record = {"artifact_id": aid, "bytes": size, "sha256": digest,
              "label": label, "status": "DOWNLOAD_STARTED"}
    STATE["artifacts"].append(record); save()
    url = request("/actions/artifacts/" + str(aid) + "/zip", redirect=True)
    data = bytearray()
    with urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(url, headers={"User-Agent": "e8-exact-artifact-reader"}), timeout=45) as r:
        assert r.status == 200
        while True:
            b = r.read(1024**2)
            if not b: break
            data.extend(b)
            assert len(data) <= size
    assert len(data) == size and sha(data) == digest
    record["status"] = "DOWNLOADED_ORIGINAL_BYTES"; save()
    return bytes(data)

def main():
    global TOKEN, RECEIPT
    started = time.monotonic()
    assert __debug__
    assert os.environ.get("GITHUB_REPOSITORY") == REPO
    assert os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
    TOKEN = os.environ["GH_TOKEN"]
    assert TOKEN
    cpus = sorted(os.sched_getaffinity(0))
    assert cpus
    os.sched_setaffinity(0, {cpus[0]})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, 1200)
    out = Path(os.environ["RUNNER_TEMP"]) / OUTPUT_SLUG
    assert not out.exists()
    out.mkdir(mode=0o700)
    RECEIPT = out / "RECOVERY_RECEIPT.json"
    STATE.update(publisher_run=int(os.environ["GITHUB_RUN_ID"]),
        publisher_commit=os.environ["GITHUB_SHA"],
        publisher_source_sha256=sha(Path(__file__).read_bytes()))
    save()
    try:
        STATE["stage"] = "verify_original_collector_metadata"; save()
        run = request("/actions/runs/" + str(ORIGINAL_RUN))
        assert run["id"] == ORIGINAL_RUN and run["head_sha"] == ORIGINAL_HEAD
        assert run["run_attempt"] == 1 and run["status"] == "completed"
        assert run["conclusion"] == "success" and run["head_branch"] == ORIGINAL_BRANCH
        assert run["path"] == ORIGINAL_WORKFLOW
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        assert len(jobs["jobs"]) == 1
        assert jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["status"] == "completed"
        assert jobs["jobs"][0]["conclusion"] == "success"
        STATE["stage"] = "download_retained_receipt_archive_once"; save()
        data = download(ARTIFACT_ID)
        oid = upload_blob(data, "original_publication_receipt.zip")
        STATE["files"].append({"path": PREFIX + "/original_publication_receipt.zip",
            "bytes": len(data), "sha256": sha(data), "git_blob_sha": oid})
        save()
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            infos = z.infolist()
            assert len(infos) == 1
            info = infos[0]
            assert info.filename == "PUBLICATION_RECEIPT.json"
            assert not info.is_dir() and not info.flag_bits & 1
            assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
            assert 0 < info.file_size <= 16 * 1024**2
            raw = z.read(info)
            assert len(raw) == info.file_size
            decoded = raw.decode("utf-8")
        original = json.loads(decoded)
        STATE["stage"] = "validate_original_publication_identity"; save()
        assert original["status"] == "IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"
        assert original["publisher_run"] == ORIGINAL_RUN
        assert original["publisher_commit"] == ORIGINAL_HEAD
        assert original["original_run"] == 51869226367
        assert original["original_job"] == 160362119458
        assert original["original_head"] == "77f799de75f9a3f128d98baf11a5fd66b4c8af94"
        assert original["original_attempt"] == 1 and original["metadata_only"] is True
        assert all(original[k] == 0 for k in (
            "proof_calls", "intake_calls", "source_helper_calls", "commit_writes", "ref_writes"))
        assert original["output_tree"] == original["current_tree"]
        assert original["base_tree"] == "d2b5351f6bbf4f1d93e0e3de3a1b5fafb36e8491"
        tree = original["output_tree"]
        assert len(tree) == 40 and all(c in "0123456789abcdef" for c in tree)
        files = original["files"]
        assert len(files) == original["complete_member_count"] and 1900 < len(files) < 10000
        assert len({f["path"] for f in files}) == len(files)
        assert all(f["path"].startswith(NATIVE_PREFIX + "/") for f in files)
        STATE["original_publication"] = {
            "original_member_bytes": len(raw), "original_member_sha256": sha(raw),
            "original_member_git_blob_sha": git_blob(raw), "original_zip_crc32": info.CRC,
            "original_zip_mode": oct(info.external_attr >> 16),
            "original_output_tree": tree, "original_file_count": len(files),
            "original_large_member_count": len(original.get("large_original_members", [])),
            "parsed_only_for_identity": True, "no_native_member_body_acquisition": True}
        STATE["stage"] = "preserve_exact_original_utf8_segments"; save()
        segments, offset, chars = [], 0, 0
        for index in range(0, len(decoded), 524288):
            chunk = decoded[index:index + 524288]
            piece = chunk.encode("utf-8")
            path = PREFIX + "/original_receipt_text/part-" + str(len(segments)).zfill(3) + ".txt"
            oid = upload_blob(piece, path)
            row = {"path": path, "bytes": len(piece), "sha256": sha(piece),
                "git_blob_sha": oid, "byte_offset": offset, "char_offset": chars,
                "chars": len(chunk)}
            segments.append(row); STATE["files"].append(dict(row))
            offset += len(piece); chars += len(chunk); save()
        assert offset == len(raw) and chars == len(decoded)
        STATE["original_receipt_segments"] = segments
        STATE["stage"] = "retain_original_output_tree"; save()
        elements = [{"path": f["path"], "mode": "100644", "type": "blob",
            "sha": f["git_blob_sha"]} for f in STATE["files"]]
        result = request("/git/trees", "POST", {"base_tree": tree, "tree": elements})
        assert len(result["sha"]) == 40
        STATE["trees"].append({"base_tree": tree, "tree": result["sha"],
            "entries": len(elements), "status": "CREATED"})
        STATE.update(status="RECOVERED_EXACT_ORIGINAL_PUBLICATION_RECEIPT_NO_PROOF",
            output_tree=result["sha"], current_tree=result["sha"],
            seconds=time.monotonic() - started, stage="complete")
        signal.setitimer(signal.ITIMER_REAL, 0); save()
        print("BEGIN_E8_PUBLICATION_RECEIPT_RECOVERY")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_PUBLICATION_RECEIPT_RECOVERY")
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        STATE.update(status="FAILED_RECOVERY_ORIGINAL_RECEIPT_PRESERVED_NO_RETRY",
            error_type=type(error).__name__, seconds=time.monotonic() - started)
        save()
        print("BEGIN_E8_PUBLICATION_RECEIPT_RECOVERY")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_PUBLICATION_RECEIPT_RECOVERY")
        raise RuntimeError("Bounded receipt recovery failed; saved state is authoritative") from None
    finally:
        TOKEN = None

if __name__ == "__main__":
    main()
