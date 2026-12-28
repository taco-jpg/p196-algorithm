#!/usr/bin/env python3
"""Complete publication from already-preserved Seam/Heads original archive parts; no original download or proof execution."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-seam-heads-left624-native01-saved-archive-completion01"
WORKFLOW = ".github/workflows/research-e8-seam-heads-left624-native01-saved-archive-completion01.yml"
ORIGINAL_RUN = 52231191277
ORIGINAL_JOB = 161519185786
ORIGINAL_HEAD = "158193ee57fee4472df947fefac906bbdc97c206"
EXPECTED = {
    18025166445: (379, "1e57ac3505401fb5057d58634437b4a6dd180524a71d984354e3f0a86b98dbde", "original_upload_receipt"),
    18024723114: (111004757, "77bd79fa61d204263c9679c0fdccaf52cd4429a52d3da820c5d1be66738554e9", "original_output"),
}
PREFIX = "reports/research/EightSeamHeadsLEFT624Native01/52231191277"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
SAVED_MANIFESTS = {18025166445:{"path":"reports/research/EightSeamHeadsLEFT624Native01/52231191277/original_archives/18025166445/PARTS.json","bytes":508,"sha256":"a1edb200988dd20a652e2a58327fc9ec808011c583bc69408ff0974b6f10ae46"},18024723114:{"path":"reports/research/EightSeamHeadsLEFT624Native01/52231191277/original_archives/18024723114/PARTS.json","bytes":9125,"sha256":"c9e1a2d5bc31b16091ebcce34e10a4b4657a4bbaefbe21795a45b22b785b3acd"}}
CONTROL_REL = "research/ci/e8_seam_heads_left624_native01_saved_archive_completion01_v1"
REUSE_PIN = {"git_blob":"9b50b7b1e5da1109fee2d93df5716bbb0e250b56","sha256":"df5568c8c6eb6f10e4c59e9d030157b8b8a57d7c1ad35890b83c91ee2dc0c2b8","bytes":1020925}
EXISTING_PIN = {"git_blob":"15ec0cb4ca51381ee9429ec4591d5977f10c5f29","sha256":"7c2e8c0ea200be4261dc381b5a85a2656b2a97b825f8218258e00b5964b4eb0e","bytes":496346}
REUSE_DB = {}
EXISTING_DB = {}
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
        assert not path.startswith("/actions/artifacts/") and not redirect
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

def pinned_json(relative, binding):
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    rel = PurePosixPath(relative)
    assert not rel.is_absolute() and rel.parts and ".." not in rel.parts and "." not in rel.parts
    assert rel.as_posix() == relative
    p = root / relative
    assert p.is_file() and not p.is_symlink() and stat.S_ISREG(p.stat().st_mode)
    assert p.resolve().is_relative_to(root)
    raw = p.read_bytes()
    assert len(raw) == binding["bytes"] and sha(raw) == binding["sha256"]
    return json.loads(raw)

def download(aid):
    # The historical function name is retained; this function performs only local reconstruction.
    assert aid in EXPECTED and aid in SAVED_MANIFESTS
    size, digest, label = EXPECTED[aid]
    binding = SAVED_MANIFESTS[aid]
    manifest = pinned_json(binding["path"], binding)
    assert manifest["artifact_id"] == aid and manifest["archive_bytes"] == size
    assert manifest["archive_sha256"] == digest and manifest["recompression"] is False
    assert set(manifest) == {"artifact_id", "archive_bytes", "archive_sha256", "parts", "recompression"}
    assert len(manifest["parts"]) == (size + PART - 1) // PART
    record = {"artifact_id": aid, "bytes": size, "sha256": digest, "label": label,
              "status": "SAVED_ARCHIVE_RECONSTRUCTION_STARTED", "original_downloads": 0}
    STATE["artifacts"].append(record); save()
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    data = bytearray()
    for i, part in enumerate(manifest["parts"]):
        expected_path = PREFIX + "/original_archives/" + str(aid) + "/part-" + str(i).zfill(3) + ".bin"
        assert part["path"] == expected_path and part["offset"] == len(data)
        assert 0 < part["bytes"] <= PART and len(data) + part["bytes"] <= size
        p = root / expected_path
        assert p.is_file() and not p.is_symlink() and stat.S_ISREG(p.stat().st_mode)
        assert p.resolve().is_relative_to(root)
        raw = p.read_bytes()
        assert len(raw) == part["bytes"] and sha(raw) == part["sha256"]
        assert git_blob(raw) == part["git_blob_sha"]
        data.extend(raw)
    assert len(data) == size and sha(data) == digest
    record.update(status="EXACT_SAVED_ORIGINAL_BYTES_RECONSTRUCTED", parts=len(manifest["parts"])); save()
    return bytes(data)

def main():
    global TOKEN, RECEIPT, REUSE_DB, EXISTING_DB
    if not __debug__: raise RuntimeError("Python optimization is forbidden")
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-seam-heads-left624-native01-saved-archive-completion01"
    assert not out.exists()
    out.mkdir(mode=0o700)
    RECEIPT = out / "PUBLICATION_RECEIPT.json"
    STATE["publisher_source_sha256"] = sha(Path(__file__).read_bytes())
    STATE["publisher_commit"] = os.environ["GITHUB_SHA"]
    STATE["publisher_run"] = int(os.environ["GITHUB_RUN_ID"])
    STATE.update(original_downloads=0, saved_archive_parts=28, skipped_existing_paths=0,
                 reused_immutable_blobs=0, input_graft="143518af01f02b09907c18045db0be0fa98a6d53")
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
        reuse = pinned_json(CONTROL_REL + "/BLOB_REUSE.json", REUSE_PIN)
        existing = pinned_json(CONTROL_REL + "/EXISTING_PATHS.json", EXISTING_PIN)
        assert reuse["status"] == "EXACT_PREVIOUSLY_PUBLISHED_BYTE_IDENTITIES_NOT_A_MODULE_MAP_UNION"
        assert existing["graft"] == "143518af01f02b09907c18045db0be0fa98a6d53" and existing["count"] == 1242
        REUSE_DB = reuse["records"]
        EXISTING_DB = existing["files"]
        assert len(REUSE_DB) == reuse["count"] == 1942 and len(EXISTING_DB) == existing["count"]
        current = request("/actions/runs/" + str(STATE["publisher_run"]))
        assert current["head_sha"] == STATE["publisher_commit"]
        assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW
        assert current["run_attempt"] == 1
        prior = request("/actions/workflows/" + str(current["workflow_id"]) +
            "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
        assert prior["total_count"] == len(prior["workflow_runs"]) == 1
        assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]
        original = request("/actions/runs/" + str(ORIGINAL_RUN))
        assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1
        assert original["status"] == "completed" and original["conclusion"] == "failure"
        assert original["head_branch"] == "research/e8-hosted-seam-heads-left624-01"
        assert original["path"] == ".github/workflows/research-e8-hosted-seam-heads-left624-01.yml"
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["conclusion"] == "failure"
        source = request("/git/commits/" + STATE["publisher_commit"])
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["original_run_metadata"] = {k: original[k] for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "status", "conclusion")}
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
            if path in EXISTING_DB:
                expected = EXISTING_DB[path]
                assert expected == {"git_blob": oid, "sha256": h, "bytes": len(data)}
                row["publication"] = "EXACT_EXISTING_PATH_REUSED"
                STATE["skipped_existing_paths"] += 1
                STATE["files"].append(row)
                return
            entry = {"path": path, "mode": "100644", "type": "blob"}
            if oid in REUSE_DB:
                expected = REUSE_DB[oid]
                assert expected["git_blob"] == oid and expected["sha256"] == h and expected["bytes"] == len(data)
                entry["sha"] = oid
                row["publication"] = "EXACT_ALREADY_PUBLISHED_BLOB_REUSED"
                STATE["reused_immutable_blobs"] += 1
            else:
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
        for aid in (18025166445, 18024723114):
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
        assert STATE["skipped_existing_paths"] == len(EXISTING_DB) and STATE["original_downloads"] == 0
        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF", output_tree=tree,
                     seconds=time.monotonic() - started, complete_member_count=len(STATE["files"]))
        signal.setitimer(signal.ITIMER_REAL, 0); save()
        print("BEGIN_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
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
