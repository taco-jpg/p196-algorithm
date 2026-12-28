#!/usr/bin/env python3
"""Preserve exact failed q14 SOURCE04 preparation03 diagnostic artifacts as immutable Git objects only."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-fourteen-seventh-boundary-carry625-source-prepare03-diagnostic-collector01"
WORKFLOW = ".github/workflows/research-e8-fourteen-seventh-boundary-carry625-source-prepare03-diagnostic-collector01.yml"
ORIGINAL_RUN = 52405145438
ORIGINAL_JOB = 162103123099
ORIGINAL_HEAD = "ba4f17cf07f6f2717aa1f19dd8debc975c2dd401"
EXPECTED = {
    18096541800: (489, "16f1aeb939d3696759a024c363856567555ecbef656423881104a601e7e6b4d2", "original_upload_receipt"),
    18096711588: (667004, "e1e7cd4f209425af963ad89145c5fa1c9f94c9c856adc371aaa3a1fd32e42ff7", "original_output"),
}
PREFIX = "reports/research/EightFourteenSeventhBoundaryCarry625Prepare03Diagnostic/52405145438"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
TOKEN = None
RECEIPT = None
STATE = {"status": "STARTED", "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
         "original_head": ORIGINAL_HEAD, "original_attempt": 1,
         "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
         "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
         "artifacts": [], "metadata_only": True}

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
        STATE["failed_api_request"] = {"method": method, "path": path, "status": int(err.code)}
        save()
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
    if not __debug__: raise RuntimeError("Python optimization is forbidden")
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-fourteen-seventh-boundary-carry625-source-prepare03-diagnostic-collector01"
    assert not out.exists()
    out.mkdir(mode=0o700)
    RECEIPT = out / "PUBLICATION_RECEIPT.json"
    STATE["publisher_source_sha256"] = sha(Path(__file__).read_bytes())
    STATE["publisher_commit"] = os.environ["GITHUB_SHA"]
    STATE["publisher_run"] = int(os.environ["GITHUB_RUN_ID"])
    save()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(s, stop)
    signal.setitimer(signal.ITIMER_REAL, 1200)
    started = time.monotonic()
    try:
        STATE["preflight"] = {"stage": "current_run_metadata"}; save()
        current = request("/actions/runs/" + str(STATE["publisher_run"]))
        STATE["preflight"]["current"] = {k: current.get(k) for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "workflow_id")}
        save()
        assert current["head_sha"] == STATE["publisher_commit"]
        assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW
        assert current["run_attempt"] == 1
        STATE["preflight"]["stage"] = "workflow_run_uniqueness"; save()
        prior = request("/actions/workflows/" + str(current["workflow_id"]) +
            "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
        STATE["preflight"]["prior"] = {"total_count": prior.get("total_count"),
            "runs": [{k: row.get(k) for k in ("id", "head_sha", "head_branch", "path", "run_attempt")}
                     for row in prior.get("workflow_runs", [])]}
        save()
        assert prior["total_count"] == len(prior["workflow_runs"]) == 1
        assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]
        STATE["preflight"]["stage"] = "original_run_metadata"; save()
        original = request("/actions/runs/" + str(ORIGINAL_RUN))
        STATE["preflight"]["original"] = {k: original.get(k) for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "status", "conclusion")}
        save()
        assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1
        assert original["status"] == "completed" and original["conclusion"] == "failure"
        assert original["head_branch"] == "research/e8-fourteen-seventh-boundary-carry625-source-prepare03"
        assert original["path"] == ".github/workflows/research-e8-fourteen-seventh-boundary-carry625-source-prepare03.yml"
        STATE["preflight"]["stage"] = "original_job_metadata"; save()
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        STATE["preflight"]["jobs"] = [{k: row.get(k) for k in
            ("id", "run_id", "run_attempt", "status", "conclusion")} for row in jobs.get("jobs", [])]
        save()
        assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["conclusion"] == "failure"
        STATE["preflight"]["stage"] = "publisher_commit_metadata"; save()
        source = request("/git/commits/" + STATE["publisher_commit"])
        STATE["preflight"]["publisher_commit"] = {"sha": source.get("sha"), "tree": source.get("tree")}
        save()
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["original_run_metadata"] = {k: original[k] for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "status", "conclusion")}
        STATE["preflight"]["stage"] = "complete_before_original_artifact_request"; save()
        pending = []
        pending_bytes = 0
        blob_cache = {}
        seen_paths = set()
        def flush():
            nonlocal tree, pending, pending_bytes
            if not pending: return
            record = {"status": "STARTED", "base_tree": tree, "entries": len(pending)}
            STATE["trees"].append(record); save()
            result = request("/git/trees", "POST", {"base_tree": tree, "tree": pending})
            assert isinstance(result["sha"], str) and len(result["sha"]) == 40
            tree = result["sha"]; record.update(status="CREATED", tree=tree)
            pending = []; pending_bytes = 0; STATE["current_tree"] = tree; save()
        def add(path, data, origin):
            nonlocal pending_bytes
            assert path.startswith(PREFIX + "/") and path not in seen_paths
            seen_paths.add(path)
            h = sha(data); oid = git_blob(data)
            row = {"path": path, "bytes": len(data), "sha256": h, "git_blob_sha": oid, "origin": origin}
            entry = {"path": path, "mode": "100644", "type": "blob"}
            try: text = data.decode("utf-8")
            except UnicodeDecodeError: text = None
            if origin.get("opaque_original_zip"): text = None
            if text is not None and len(data) <= 800000:
                entry["content"] = text; pending_bytes += len(data)
            else:
                if oid not in blob_cache:
                    blob_cache[oid] = upload_blob(data, path)
                entry["sha"] = blob_cache[oid]
            pending.append(entry); STATE["files"].append(row)
            if pending_bytes >= 1000000 or len(pending) >= 150: flush()
        for aid in sorted(EXPECTED):
            data = download(aid)
            archive_parts = []
            for i, offset in enumerate(range(0, len(data), PART)):
                piece = data[offset:offset + PART]
                path = PREFIX + "/original_archives/" + str(aid) + "/part-" + str(i).zfill(3) + ".bin"
                add(path, piece, {"artifact_id": aid, "offset": offset, "opaque_original_zip": True})
                archive_parts.append({"path": path, "offset": offset, "bytes": len(piece),
                    "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
            parts_manifest = {"artifact_id": aid, "archive_bytes": len(data), "archive_sha256": sha(data),
                              "parts": archive_parts, "recompression": False}
            add(PREFIX + "/original_archives/" + str(aid) + "/PARTS.json",
                (json.dumps(parts_manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_byte_slice_manifest": True})
            flush()
            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"
            save()
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                infos = z.infolist()
                # Preserve original directory observations before applying the unchanged size guards.
                directory = {"artifact_id": aid, "archive_bytes": len(data),
                    "archive_sha256": sha(data), "member_count": len(infos),
                    "expanded_bytes": sum(i.file_size for i in infos),
                    "maximum_member_bytes": max((i.file_size for i in infos), default=0),
                    "maximum_regular_member_bytes": max(
                        (i.file_size for i in infos if not i.is_dir()), default=0),
                    "unchanged_member_count_cap": 10000,
                    "unchanged_total_expanded_cap": MAX_EXPANDED,
                    "unchanged_regular_member_cap": MAX_MEMBER,
                    "member_count_guard_passes": 0 < len(infos) <= 10000,
                    "expanded_size_guard_passes": sum(i.file_size for i in infos) <= MAX_EXPANDED,
                    "regular_member_size_guard_passes": all(
                        i.is_dir() or 0 <= i.file_size <= MAX_MEMBER for i in infos),
                    "members": [{"name": i.filename, "bytes": i.file_size,
                        "compressed_bytes": i.compress_size, "crc32": i.CRC,
                        "original_zip_mode": oct(i.external_attr >> 16),
                        "directory": i.is_dir()} for i in infos],
                    "member_payloads_not_read_yet": True,
                    "path_mode_guards_not_evaluated_yet": True}
                directory["size_guard_verdict"] = ("PASS" if
                    directory["member_count_guard_passes"] and
                    directory["expanded_size_guard_passes"] and
                    directory["regular_member_size_guard_passes"] else "FAIL")
                add(PREFIX + "/archive_directories/" + str(aid) + ".json",
                    (json.dumps(directory, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_original_archive_directory_observation": True})
                flush()
                STATE.setdefault("archive_directories", []).append(directory); save()
                assert 0 < len(infos) <= 10000
                assert sum(i.file_size for i in infos) <= MAX_EXPANDED
                names = set()
                for info in infos:
                    name = info.filename; rel = PurePosixPath(name)
                    assert name not in names and "\\" not in name and "\0" not in name
                    assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts
                    assert rel.parts and rel.as_posix() == name.rstrip("/")
                    names.add(name)
                    kind = stat.S_IFMT(info.external_attr >> 16)
                    assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1
                    if info.is_dir(): continue
                    assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        flush()
        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF", output_tree=tree,
                     seconds=time.monotonic() - started, complete_member_count=len(STATE["files"]))
        signal.setitimer(signal.ITIMER_REAL, 0); save()
        print("BEGIN_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        trace = []
        frame = error.__traceback__
        while frame is not None:
            trace.append({"function": frame.tb_frame.f_code.co_name, "line": frame.tb_lineno})
            frame = frame.tb_next
        STATE["exception_locations"] = trace
        STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY",
                     error_type=type(error).__name__, seconds=time.monotonic() - started)
        save()
        print("BEGIN_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        raise RuntimeError("Immutable metadata publication failed; original receipt is authoritative") from None
    finally:
        TOKEN = None

if __name__ == "__main__":
    main()
