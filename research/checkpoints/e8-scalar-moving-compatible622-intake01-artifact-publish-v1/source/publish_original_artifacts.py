#!/usr/bin/env python3
"""Preserve the exact successful Scalar and Moving compatible622 intake artifacts as immutable Git objects only."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile, zlib

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-scalar-moving-compatible622-intake01-artifact-publish"
WORKFLOW = ".github/workflows/research-e8-scalar-moving-compatible622-intake01-artifact-publish.yml"
ORIGINAL_RUN = 51896049670
ORIGINAL_JOB = 160448348160
ORIGINAL_HEAD = "68bd68fc4a85f7a2f8f61367f3d2205489a545cb"
EXPECTED = {
    17892508186: (222572490, "46dc822dfe1d3d64b2f91c55d749cadde6a7896b1427fda001a14c6af587d718", "original_output"),
    17892319001: (436, "ffb8d263a46278874b3838c47ae670d47243bd1c715e4a9ac9ffb07a04dbc3fb", "original_upload_receipt"),
}
PREFIX = "reports/research/EightScalarMovingCompatible622Intake/51896049670"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17892508186
PACKED_MEMBER = "packed/intake_delta_content.zip"
PACK_RECEIPT_MEMBER = "packed/PACK_RECEIPT.json"
JOURNAL_MEMBER = "prefix_intake/storage_journal.jsonl"
PACKER_SHA = "7a003c49c0daed107d2afb5fa0973151b6dd6ba0faf03bd66feac02a38e65409"
INTAKE_PLAN_SHA = "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"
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

def inspect_packed_member(z, aid, infos):
    if aid != PACKED_ARTIFACT:
        return None
    by_name = {info.filename: info for info in infos}
    assert len(by_name) == len(infos)
    receipt_info = by_name[PACK_RECEIPT_MEMBER]
    member = by_name[PACKED_MEMBER]
    for info in (receipt_info, member):
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
    assert 0 < receipt_info.file_size <= 64 * 1024
    raw = z.read(receipt_info)
    assert len(raw) == receipt_info.file_size
    receipt = json.loads(raw)
    assert receipt["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS"
    assert receipt["producer_sha256"] == PACKER_SHA
    assert receipt["delta_archive"] == "intake_delta_content.zip"
    assert receipt["original_source_unchanged"] is True
    assert receipt["original_receipts_rewritten"] is False
    assert receipt["base_archive_modified"] is False
    assert receipt["proof_or_intake_invocations"] == 0
    accepted = receipt["accepted_input"]
    assert type(accepted["pairs"]) is int and accepted["pairs"] == 622
    assert accepted["source_plan_sha256"] == INTAKE_PLAN_SHA
    for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256"):
        digest = accepted[key]
        assert isinstance(digest, str) and len(digest) == 64
        assert all(char in "0123456789abcdef" for char in digest)
    size = receipt["delta_archive_bytes"]
    digest = receipt["delta_archive_sha256"]
    assert type(size) is int and 0 < size == member.file_size <= MAX_EXPANDED
    assert isinstance(digest, str) and len(digest) == 64
    assert all(char in "0123456789abcdef" for char in digest)
    return {"artifact_id": aid, "member": PACKED_MEMBER, "bytes": size,
        "sha256": digest, "compressed_bytes": member.compress_size,
        "original_zip_mode": oct(member.external_attr >> 16),
        "original_crc32": member.CRC,
        "pack_receipt": {"member": PACK_RECEIPT_MEMBER, "bytes": len(raw), "sha256": sha(raw)},
        "original_accepted_input_observed": accepted,
        "representation": "opaque_member_parts" if size > MAX_MEMBER else "original_member_file",
        "ordinary_member_cap": MAX_MEMBER, "unchanged_total_expanded_cap": MAX_EXPANDED,
        "inner_archive_expanded": False, "recompression": False,
        "acceptance_revalidation_performed": False}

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
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-scalar-moving-compatible622-intake01-artifact-publication"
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
        assert original["status"] == "completed" and original["conclusion"] == "success"
        assert original["head_branch"] == "research/e8-scalar-moving-compatible622-intake01"
        assert original["path"] == ".github/workflows/research-e8-scalar-moving-compatible622-intake01.yml"
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["conclusion"] == "success"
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
            entry = {"path": path, "mode": "100644", "type": "blob"}
            if origin.get("opaque_original_journal"):
                text = None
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
        def add_large_packed_member(z, info, aid, binding):
            assert aid == PACKED_ARTIFACT and info.filename == PACKED_MEMBER
            assert binding["member"] == info.filename and binding["bytes"] == info.file_size
            assert MAX_MEMBER < info.file_size <= MAX_EXPANDED
            digest = hashlib.sha256()
            object_digest = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            offset = 0
            pieces = []
            prefix = PREFIX + "/original_member_parts/" + str(aid) + "/" + PACKED_MEMBER
            with z.open(info) as stream:
                while True:
                    piece = stream.read(PART)
                    if not piece:
                        break
                    assert 0 < len(piece) <= PART and offset + len(piece) <= info.file_size
                    digest.update(piece); object_digest.update(piece)
                    path = prefix + "/part-" + str(len(pieces)).zfill(3) + ".bin"
                    add(path, piece, {"artifact_id": aid, "zip_member": info.filename,
                        "offset": offset, "opaque_original_zip": True, "original_member_part": True})
                    pieces.append({"path": path, "offset": offset, "bytes": len(piece),
                        "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
                    offset += len(piece)
                assert stream.read(1) == b""
            assert offset == info.file_size and digest.hexdigest() == binding["sha256"]
            manifest = {"schema": "e8-exact-original-large-zip-member-parts-v1",
                "artifact_id": aid, "original_member": info.filename,
                "original_member_path": PREFIX + "/" + EXPECTED[aid][2] + "/" + info.filename,
                "original_member_bytes": offset, "original_member_sha256": digest.hexdigest(),
                "original_member_git_blob_sha": object_digest.hexdigest(),
                "original_member_git_blob_created": False,
                "original_zip_mode": oct(info.external_attr >> 16), "original_crc32": info.CRC,
                "parts": pieces, "pack_receipt_binding": binding,
                "all_original_member_bytes_preserved": True,
                "inner_archive_expanded": False, "recompression": False}
            add(prefix + "/PARTS.json",
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_original_member_slice_manifest": True})
            STATE.setdefault("large_original_members", []).append(manifest)
            save()
        def add_large_fixed_journal_member(z, info, aid):
            assert aid == 17892508186 and aid == PACKED_ARTIFACT
            assert info.filename == JOURNAL_MEMBER
            assert not info.is_dir() and not info.flag_bits & 1
            assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
            assert MAX_MEMBER < info.file_size <= MAX_EXPANDED
            digest = hashlib.sha256()
            object_digest = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            crc32 = 0
            offset = 0
            pieces = []
            prefix = PREFIX + "/original_member_parts/" + str(aid) + "/" + JOURNAL_MEMBER
            with z.open(info) as stream:
                while True:
                    piece = stream.read(PART)
                    if not piece:
                        break
                    assert 0 < len(piece) <= PART and offset + len(piece) <= info.file_size
                    digest.update(piece); object_digest.update(piece)
                    crc32 = zlib.crc32(piece, crc32)
                    path = prefix + "/part-" + str(len(pieces)).zfill(3) + ".bin"
                    add(path, piece, {"artifact_id": aid, "zip_member": JOURNAL_MEMBER,
                        "offset": offset, "opaque_original_journal": True, "original_member_part": True})
                    pieces.append({"path": path, "offset": offset, "bytes": len(piece),
                        "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
                    offset += len(piece)
                assert stream.read(1) == b""
            assert offset == info.file_size and (crc32 & 0xffffffff) == info.CRC
            binding = {"artifact_id": aid, "member": JOURNAL_MEMBER,
                "original_archive_bytes": EXPECTED[aid][0],
                "original_archive_sha256": EXPECTED[aid][1],
                "bytes": offset, "sha256": digest.hexdigest(),
                "compressed_bytes": info.compress_size,
                "original_zip_mode": oct(info.external_attr >> 16),
                "original_crc32": info.CRC, "streamed_crc32": crc32 & 0xffffffff,
                "digest_observed_from_verified_original_archive": True,
                "ordinary_member_cap": MAX_MEMBER,
                "unchanged_total_expanded_cap": MAX_EXPANDED,
                "representation": "opaque_member_parts",
                "journal_parsed": False, "recompression": False}
            manifest = {"schema": "e8-exact-original-fixed-journal-member-parts-v1",
                "artifact_id": aid, "original_member": JOURNAL_MEMBER,
                "original_member_path": PREFIX + "/" + EXPECTED[aid][2] + "/" + JOURNAL_MEMBER,
                "original_member_bytes": offset, "original_member_sha256": digest.hexdigest(),
                "original_member_git_blob_sha": object_digest.hexdigest(),
                "original_member_git_blob_created": False,
                "original_zip_mode": oct(info.external_attr >> 16), "original_crc32": info.CRC,
                "parts": pieces, "original_archive_binding": binding,
                "all_original_member_bytes_preserved": True,
                "journal_parsed": False, "inner_archive_expanded": False, "recompression": False}
            add(prefix + "/PARTS.json",
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_original_member_slice_manifest": True,
                 "fixed_original_journal": True})
            STATE.setdefault("large_original_members", []).append(manifest)
            save()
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
                assert 0 < len(infos) <= 10000
                assert sum(i.file_size for i in infos) <= MAX_EXPANDED
                packed = inspect_packed_member(z, aid, infos)
                inspection = {"artifact_id": aid, "archive_bytes": len(data),
                    "archive_sha256": sha(data), "member_count": len(infos),
                    "expanded_bytes": sum(i.file_size for i in infos),
                    "packed_member": packed,
                    "members": [{"name": i.filename, "bytes": i.file_size,
                        "compressed_bytes": i.compress_size, "crc32": i.CRC,
                        "original_zip_mode": oct(i.external_attr >> 16),
                        "directory": i.is_dir()} for i in infos],
                    "no_inner_archive_expansion": True, "no_recompression": True}
                STATE.setdefault("archive_inspections", []).append(inspection); save()
                add(PREFIX + "/archive_inspections/" + str(aid) + ".json",
                    (json.dumps(inspection, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_original_archive_directory_observation": True})
                flush()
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
                    assert kind != stat.S_IFDIR and 0 <= info.file_size
                    if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:
                        assert packed is not None and info.file_size == packed["bytes"]
                        if info.file_size > MAX_MEMBER:
                            add_large_packed_member(z, info, aid, packed)
                            continue
                    if aid == 17892508186 and name == JOURNAL_MEMBER and info.file_size > MAX_MEMBER:
                        add_large_fixed_journal_member(z, info, aid)
                        continue
                    assert info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:
                        assert sha(raw) == packed["sha256"]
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
