#!/usr/bin/env python3
"""Preserve complete original PostSeven-on-Foundation624 intake02 archives and selected authoritative transport metadata."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile, zlib

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-postseven-after-foundation624-intake02-first-result-collector01"
WORKFLOW = ".github/workflows/research-e8-postseven-after-foundation624-intake02-first-result-collector01.yml"
ORIGINAL_RUN = 52274157222
ORIGINAL_JOB = 161658155022
ORIGINAL_HEAD = "702d5969ec30bbe3ac7d826b2ce97a31ac653c70"
EXPECTED = {
    18044021631: (447, "3cba29c3477dbd63dcc26c8c18b33af2d3180a76c307913798fcc61c1f26b837", "original_upload_receipt"),
    18041759861: (329077982, "ef407f2a03b1f02245bb2b6d6fcc280ed523b37c089e6dd503944fdf25541ed5", "original_output"),
}
PREFIX = "reports/research/EightPostSevenAfterFoundation624Intake02/52274157222"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 18041759861
PACKED_MEMBER = "packed/intake_delta_content.zip"
PACK_RECEIPT_MEMBER = "packed/PACK_RECEIPT.json"
JOURNAL_MEMBER = "prefix_intake/storage_journal.jsonl"
PACKER_SHA = "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93"
INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INTAKE_SHA = "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
INTAKE_PLAN_SHA = "4e3018cd695722a52398f1c482660fd28be242ba5f30528ca21950151781ffb2"
BASE_ARCHIVE = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
BASE_MANIFEST_SHA = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
SELECTED_PRIMARY_MEMBERS = frozenset((
    PACKED_MEMBER, PACK_RECEIPT_MEMBER,
    "prefix_intake/source_pins.json", "prefix_intake/intake_receipt.json",
    "prefix_intake/modules.json", "evidence/ACTUAL_INTAKE_BINDINGS.json",
    "evidence/SUCCESSOR_TRANSPORT_BINDINGS.json",
))
TOKEN = None
RECEIPT = None
STATE = {"status": "STARTED", "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
         "original_head": ORIGINAL_HEAD, "original_attempt": 1,
         "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
         "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
         "artifacts": [], "metadata_only": True,
         "selected_primary_members": sorted(SELECTED_PRIMARY_MEMBERS),
         "all_original_members_individually_published": False,
         "distinct_PostSeven_on_Foundation624_successor625_semantic_admission_performed": False}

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
    assert type(accepted["pairs"]) is int and accepted["pairs"] == 625
    assert accepted["source_plan_sha256"] == INTAKE_PLAN_SHA
    for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256"):
        digest = accepted[key]
        assert isinstance(digest, str) and len(digest) == 64
        assert all(char in "0123456789abcdef" for char in digest)
    # Bind the observed pack contract to the exact original metadata members.
    # This preserves original transport custody only; the full admitted Foundation624
    # and distinct PostSeven-on-Foundation624 successor admission still require independent semantic review.
    documents = {}
    metadata = []
    for name, key, cap in (
        ("source_pins.json", "source_plan_sha256", 1024**2),
        ("intake_receipt.json", "intake_receipt_sha256", 1024**2),
        ("modules.json", "modules_sha256", 8 * 1024**2),
    ):
        info = by_name["prefix_intake/" + name]
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
        assert 0 < info.file_size <= cap <= MAX_MEMBER
        content = z.read(info)
        assert len(content) == info.file_size and sha(content) == accepted[key]
        document = json.loads(content)
        assert isinstance(document, dict)
        documents[name] = document
        metadata.append({"member": info.filename, "bytes": len(content),
            "sha256": sha(content), "git_blob_sha": git_blob(content)})
    source_plan = documents["source_pins.json"]
    intake = documents["intake_receipt.json"]
    modules = documents["modules.json"]
    assert source_plan["intake_path"] == INTAKE_PATH
    assert source_plan["intake_sha256"] == INTAKE_SHA
    assert type(intake["pairs"]) is int and intake["pairs"] == len(modules) == 625
    assert intake["status"] == INTAKE_STATUS
    assert intake["source_plan_sha256"] == accepted["source_plan_sha256"]
    assert intake["modules_sha256"] == accepted["modules_sha256"]
    assert intake["compilers_invoked"] == intake["checkers_invoked"] == intake["graph_queries_invoked"] == 0
    # These small exact producer records bind the selected transport to the same intake.
    producer_documents = {}
    for member_name in ("evidence/ACTUAL_INTAKE_BINDINGS.json",
                        "evidence/SUCCESSOR_TRANSPORT_BINDINGS.json"):
        info = by_name[member_name]
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
        assert 0 < info.file_size <= 64 * 1024
        content = z.read(info)
        assert len(content) == info.file_size
        document = json.loads(content)
        assert isinstance(document, dict)
        producer_documents[member_name] = document
        metadata.append({"member": info.filename, "bytes": len(content),
            "sha256": sha(content), "git_blob_sha": git_blob(content)})
    assert producer_documents["evidence/ACTUAL_INTAKE_BINDINGS.json"] == accepted
    successor = producer_documents["evidence/SUCCESSOR_TRANSPORT_BINDINGS.json"]
    assert successor["status"] == "EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS"
    assert successor["actual_intake"] == accepted
    assert successor["base_archive"] == BASE_ARCHIVE
    assert successor["base_manifest_sha256"] == BASE_MANIFEST_SHA
    assert receipt["base_archive"] == dict(BASE_ARCHIVE, manifest_sha256=BASE_MANIFEST_SHA)
    assert successor["original_master_status"] == "failed"
    assert successor["compiler_invocations"] == successor["checker_invocations"] == successor["query_invocations"] == 0
    files = successor["files"]
    assert set(files) == {"PACK_STARTED.json", "INVENTORY.json", "MANIFEST.json",
                          "intake_delta_content.zip", "PACK_RECEIPT.json"}
    for filename, binding in files.items():
        assert set(binding) == {"bytes", "sha256"}
        assert type(binding["bytes"]) is int and binding["bytes"] > 0
        assert binding["bytes"] == by_name["packed/" + filename].file_size
        assert isinstance(binding["sha256"], str) and len(binding["sha256"]) == 64
        assert all(char in "0123456789abcdef" for char in binding["sha256"])
    assert files["PACK_RECEIPT.json"] == {"bytes": len(raw), "sha256": sha(raw)}
    assert files["intake_delta_content.zip"] == {
        "bytes": receipt["delta_archive_bytes"], "sha256": receipt["delta_archive_sha256"]}
    assert files["MANIFEST.json"] == {
        "bytes": receipt["delta_manifest_bytes"], "sha256": receipt["delta_manifest_sha256"]}
    assert files["INVENTORY.json"]["sha256"] == receipt["inventory_sha256"]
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
        "original_metadata_bindings": metadata,
        "producer_file_bindings": files,
        "standalone_manifest_and_inventory": "complete raw outer archive only; no individual content hash verification here",
        "restoration_authority": "packed ZIP internal MANIFEST.json and PACK_RECEIPT.json",
        "selected_primary_members": sorted(SELECTED_PRIMARY_MEMBERS),
        "original625_semantic_acceptance_claimed": False,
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
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-postseven-after-foundation624-intake02-first-result-collector01"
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
        assert original["head_branch"] == "research/e8-postseven-after-foundation624-intake02"
        assert original["path"] == ".github/workflows/research-e8-postseven-after-foundation624-intake02.yml"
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
        for aid in (18044021631, 18041759861):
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
                # The generic all-regular verdict remains literal evidence. Only the
                # exact packed member may later use the independently bound streaming exception.
                directory["packed_exception_contract_pending"] = aid == PACKED_ARTIFACT
                directory["packed_exception_member"] = PACKED_MEMBER if aid == PACKED_ARTIFACT else None
                add(PREFIX + "/archive_directories/" + str(aid) + ".json",
                    (json.dumps(directory, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_original_archive_directory_observation": True})
                flush()
                STATE.setdefault("archive_directories", []).append(directory); save()
                assert 0 < len(infos) <= 10000
                assert sum(i.file_size for i in infos) <= MAX_EXPANDED
                by_name = {info.filename: info for info in infos}
                assert len(by_name) == len(infos)
                if aid == PACKED_ARTIFACT:
                    assert SELECTED_PRIMARY_MEMBERS <= set(by_name)
                else:
                    assert aid == 18044021631 and set(by_name) == {"ACTUAL_UPLOAD.json"}
                    receipt_info = by_name["ACTUAL_UPLOAD.json"]
                    assert not receipt_info.is_dir() and not receipt_info.flag_bits & 1
                    assert stat.S_IFMT(receipt_info.external_attr >> 16) in (0, stat.S_IFREG)
                    assert 0 < receipt_info.file_size <= 64 * 1024
                    upload_raw = z.read(receipt_info)
                    assert len(upload_raw) == receipt_info.file_size
                    upload = json.loads(upload_raw)
                    assert upload["status"] == "ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS"
                    assert all(upload[key] == "success" for key in
                               ("RECONSTRUCT_OUTCOME", "RESTORE_OUTCOME", "INTAKE_OUTCOME", "PACK_OUTCOME", "ARCHIVE_OUTCOME"))
                    assert upload["ACTUAL_ARTIFACT_ID"] == str(PACKED_ARTIFACT)
                    assert upload["ACTUAL_ARTIFACT_DIGEST"] in (
                        EXPECTED[PACKED_ARTIFACT][1], "sha256:" + EXPECTED[PACKED_ARTIFACT][1])
                    assert upload["proof_actions"] == upload["runtime_downloads"] == 0
                    assert upload["original_postseven_native_retried"] is False
                    STATE["original_upload_receipt_binding"] = {
                        "member": "ACTUAL_UPLOAD.json", "bytes": len(upload_raw),
                        "sha256": sha(upload_raw), "original_document": upload}
                    save()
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
                    if aid == PACKED_ARTIFACT and name not in SELECTED_PRIMARY_MEMBERS:
                        STATE.setdefault("archive_only_members", []).append({
                            "artifact_id": aid, "zip_member": name, "bytes": info.file_size,
                            "compressed_bytes": info.compress_size, "crc32": info.CRC,
                            "custody": "complete verified original outer ZIP parts",
                            "individual_member_sha256_verified": False})
                        continue
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:
                        assert sha(raw) == packed["sha256"]
                    add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_SELECTED_MEMBERS_PREPARED"; save()
        flush()
        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF", output_tree=tree,
                     seconds=time.monotonic() - started, published_file_count=len(STATE["files"]),
                      all_original_archive_bytes_preserved=True, selected_member_publication_complete=True)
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
