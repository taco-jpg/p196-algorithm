#!/usr/bin/env python3
"""Recover exact Compatible620 original custody from retained Git ZIP parts; never reacquire original artifacts."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time, zlib
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-physical-width-compatible620-retained-zip-recovery01"
WORKFLOW = ".github/workflows/research-e8-physical-width-compatible620-retained-zip-recovery01.yml"
ORIGINAL_RUN = 51868643198
ORIGINAL_JOB = 160360199656
ORIGINAL_HEAD = "936de69286530bc81de2d0cfa05f076aff46f09c"
EXPECTED = {
    17881289916: (185458164, "cadfb63b7932a76877af907ae7abcf152030fce70e36115a74729d6c12c0090a", "original_output"),
    17881133786: (439, "7abafb3c9b7b3c138fd82025530deb05e48c5c9038b4bb06f3b2660455a1ec0d", "original_upload_receipt"),
}
PREFIX = "reports/research/EightPhysicalWidthCompatible620Intake/51868643198"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17881289916
PACKED_MEMBER = "packed/intake_delta_content.zip"
PACK_RECEIPT_MEMBER = "packed/PACK_RECEIPT.json"
PACKER_SHA = "ef4ed18b1d5d318ad8f62229c3439ac1a8401e5502aa5709968ae9bc7084e2aa"
INTAKE_PLAN_SHA = "1f8b84dfa06a34d6d7a5a9fd2dff1f6e5a61f45d08d6ac1f1f013fb139f663df"
INPUT_PINS = {
    "RECOVERY_INPUTS.json": {
        "git_blob": "4305483fab6338ed7602eaea183f8ca7520c6c31",
        "sha256": "20c31febfa92a8e038b7e20450932aa1467982c0979fd6b0b6d4bc67f30227b3",
        "bytes": 74297
    },
    "FAILURE_RECEIPT.json": {
        "git_blob": "7f2621d54b5a5e8215d273b3a16a76e2f6c0c1c0",
        "sha256": "afbc8823123540314e805ccf5fe55dde92370039d479f97a3291f7ede600b83e",
        "bytes": 175439
    },
    "ARCHIVE_17881133786_PARTS.json": {
        "git_blob": "5c2f62eb284b970fc5883b5e05ffde33ee73ec02",
        "sha256": "8bb3e6546c419c47b8bfc5f5a00d4b3e9446d263f6ee81a9c2e6c545dbd9e582",
        "bytes": 516
    },
    "ARCHIVE_17881289916_PARTS.json": {
        "git_blob": "d8d830bdde2f5ed28e8d4051388a904b6f38daf1",
        "sha256": "b93f5902e61c8bedd04f6142fa0b77701d029d2e7fa05a046fbd4b2e6639f0c5",
        "bytes": 15460
    }
}
PARTIAL_TREE = "6cc143943fd9a94513a0b4b061ae12f95317506b"
FAILED_COLLECTOR_HEAD = "774696a556d46aec4948bdfa8a44671e9b33e60c"
FAILED_COLLECTOR_RUN = 51872898392
JOURNAL_MEMBER = "prefix_intake/storage_journal.jsonl"
JOURNAL_BYTES = 67775007
JOURNAL_COMPRESSED_BYTES = 6000347
JOURNAL_CRC32 = 1956032806
JOURNAL_MODE = "0o100644"
RECOVERY = None
FAILURE = None
MANIFESTS = {}
RETAINED_BLOB_IDS = set()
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
        assert path in STATE.get("allowed_metadata_gets", []) or (
            path.startswith("/git/blobs/") and path[len("/git/blobs/"):] in RETAINED_BLOB_IDS)
    assert redirect is False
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

def load_recovery_inputs():
    global RECOVERY, FAILURE, MANIFESTS, RETAINED_BLOB_IDS
    root = Path(__file__).resolve().parent
    loaded = {}
    for name, expected in INPUT_PINS.items():
        p = root / name
        assert p.parent == root and p.is_file() and not p.is_symlink()
        assert p.stat().st_size == expected["bytes"]
        raw = p.read_bytes()
        assert len(raw) == expected["bytes"] and sha(raw) == expected["sha256"]
        assert git_blob(raw) == expected["git_blob"]
        loaded[name] = json.loads(raw)
    RECOVERY = loaded["RECOVERY_INPUTS.json"]
    FAILURE = loaded["FAILURE_RECEIPT.json"]
    assert RECOVERY["schema"] == "e8-compatible620-retained-zip-recovery-inputs-v1"
    assert RECOVERY["partial_tree"] == PARTIAL_TREE and RECOVERY["prefix"] == PREFIX
    assert FAILURE["status"] == "FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"
    assert FAILURE["error_type"] == "AssertionError"
    assert FAILURE["publisher_commit"] == FAILED_COLLECTOR_HEAD
    assert FAILURE["publisher_run"] == FAILED_COLLECTOR_RUN
    assert FAILURE["publisher_source_sha256"] == RECOVERY["failed_collector"]["source_sha256"]
    assert FAILURE["base_tree"] == RECOVERY["failed_collector"]["tree"]
    assert FAILURE["current_tree"] == PARTIAL_TREE
    assert FAILURE["original_run"] == ORIGINAL_RUN and FAILURE["original_job"] == ORIGINAL_JOB
    assert FAILURE["original_head"] == ORIGINAL_HEAD and FAILURE["original_attempt"] == 1
    assert FAILURE["proof_calls"] == FAILURE["intake_calls"] == FAILURE["source_helper_calls"] == 0
    assert FAILURE["commit_writes"] == FAILURE["ref_writes"] == 0
    original = FAILURE["original_run_metadata"]
    assert original["id"] == ORIGINAL_RUN and original["head_sha"] == ORIGINAL_HEAD
    assert original["run_attempt"] == 1 and original["status"] == "completed"
    assert original["conclusion"] == "success"
    assert original["head_branch"] == "research/e8-physical-width-compatible620-intake01"
    assert original["path"] == ".github/workflows/research-e8-physical-width-compatible620-intake01.yml"
    records = {row["path"]: row for row in FAILURE["files"]}
    retained = {row["path"]: row for row in RECOVERY["retained_prefix_entries"]}
    assert len(records) == len(FAILURE["files"]) == 279
    assert len(retained) == len(RECOVERY["retained_prefix_entries"]) == 201
    for path, row in retained.items():
        assert path.startswith(PREFIX + "/") and row["mode"] == "100644"
        prior = records[path]
        assert all(row[key] == prior[key] for key in ("bytes", "sha256", "git_blob_sha"))
    assert {item["artifact_id"] for item in RECOVERY["archives"]} == set(EXPECTED)
    for item in RECOVERY["archives"]:
        aid = item["artifact_id"]
        manifest = loaded[item["manifest_filename"]]
        expected = EXPECTED[aid]
        assert manifest["artifact_id"] == aid and manifest["recompression"] is False
        assert manifest["archive_bytes"] == expected[0] and manifest["archive_sha256"] == expected[1]
        assert len(manifest["parts"]) == item["part_count"] == (expected[0] + PART - 1) // PART
        offset = 0
        for index, row in enumerate(manifest["parts"]):
            path = PREFIX + "/original_archives/" + str(aid) + "/part-" + str(index).zfill(3) + ".bin"
            assert row["path"] == path and row["offset"] == offset
            assert row["bytes"] == min(PART, expected[0] - offset) and row["bytes"] > 0
            assert all(row[key] == retained[path][key] for key in ("bytes", "sha256", "git_blob_sha"))
            assert all(row[key] == records[path][key] for key in ("bytes", "sha256", "git_blob_sha"))
            offset += row["bytes"]
            RETAINED_BLOB_IDS.add(row["git_blob_sha"])
        assert offset == expected[0]
        MANIFESTS[aid] = manifest
    assert len(RETAINED_BLOB_IDS) == 46
    inspections = {item["artifact_id"]: item for item in FAILURE["archive_inspections"]}
    assert len(inspections) == len(FAILURE["archive_inspections"]) == 2
    assert inspections[PACKED_ARTIFACT]["member_count"] == 235
    assert inspections[PACKED_ARTIFACT]["expanded_bytes"] == 329843296 <= MAX_EXPANDED
    journal = [x for x in inspections[PACKED_ARTIFACT]["members"] if x["name"] == JOURNAL_MEMBER]
    assert journal == [{"bytes": JOURNAL_BYTES, "compressed_bytes": JOURNAL_COMPRESSED_BYTES,
        "crc32": JOURNAL_CRC32, "directory": False, "name": JOURNAL_MEMBER,
        "original_zip_mode": JOURNAL_MODE}]
    assert MAX_MEMBER < JOURNAL_BYTES <= MAX_EXPANDED
    STATE.update(original_archive_downloads=0, original_producer_api_calls=0,
        retained_git_blob_reads=[], reused_retained_file_count=0,
        recovery={"failed_collector": RECOVERY["failed_collector"],
            "failure_receipt": INPUT_PINS["FAILURE_RECEIPT.json"],
            "partial_tree": PARTIAL_TREE, "retained_zip_only": True,
            "ordinary_member_cap": MAX_MEMBER, "total_expanded_cap": MAX_EXPANDED,
            "journal_exception": RECOVERY["journal_exception"],
            "new_proof_or_intake_credit": False})

def read_retained_archive(aid):
    size, digest, label = EXPECTED[aid]
    manifest = MANIFESTS[aid]
    record = {"artifact_id": aid, "bytes": size, "sha256": digest,
              "label": label, "status": "RETAINED_GIT_RECONSTRUCTION_STARTED"}
    STATE["artifacts"].append(record); save()
    data = bytearray()
    for part in manifest["parts"]:
        row = {"git_blob_sha": part["git_blob_sha"], "bytes": part["bytes"],
               "sha256": part["sha256"], "status": "STARTED"}
        STATE["retained_git_blob_reads"].append(row); save()
        blob = request("/git/blobs/" + part["git_blob_sha"])
        assert blob["sha"] == part["git_blob_sha"] and blob["size"] == part["bytes"]
        assert blob["encoding"] == "base64" and isinstance(blob["content"], str)
        raw = base64.b64decode("".join(blob["content"].split()), validate=True)
        assert len(raw) == part["bytes"] and sha(raw) == part["sha256"]
        assert git_blob(raw) == part["git_blob_sha"]
        assert len(data) == part["offset"] and len(data) + len(raw) <= size
        data.extend(raw)
        row["status"] = "EXACT_RETAINED_GIT_BYTES"; save()
    assert len(data) == size and sha(data) == digest
    record["status"] = "EXACT_ORIGINAL_BYTES_RECONSTRUCTED_FROM_RETAINED_GIT"; save()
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
    assert type(accepted["pairs"]) is int and accepted["pairs"] == 620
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
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-physical-width-compatible620-retained-zip-recovery01"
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
        load_recovery_inputs()
        STATE["allowed_metadata_gets"] = ["/actions/runs/" + str(STATE["publisher_run"]),
            "/git/commits/" + STATE["publisher_commit"]]
        current = request("/actions/runs/" + str(STATE["publisher_run"]))
        assert current["head_sha"] == STATE["publisher_commit"]
        assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW
        assert current["run_attempt"] == 1
        inventory_path = "/actions/workflows/" + str(current["workflow_id"]) + \
            "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100"
        STATE["allowed_metadata_gets"].append(inventory_path)
        prior = request(inventory_path)
        assert prior["total_count"] == len(prior["workflow_runs"]) == 1
        assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]
        original = FAILURE["original_run_metadata"]
        source = request("/git/commits/" + STATE["publisher_commit"])
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["allowed_metadata_gets"].append("/git/trees/" + tree)
        current_tree = request("/git/trees/" + tree)
        assert current_tree["sha"] == tree and current_tree["truncated"] is False
        reports = [x for x in current_tree["tree"] if x["path"] == "reports"]
        assert len(reports) == 1 and reports[0]["type"] == "tree" and reports[0]["mode"] == "040000"
        assert reports[0]["sha"] == RECOVERY["preserved_reports_tree"]
        STATE["recovery"]["retained_reports_subtree_verified"] = reports[0]["sha"]
        STATE["original_run_metadata"] = {k: original[k] for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "status", "conclusion")}
        pending = []
        pending_bytes = 0
        blob_cache = {x["expected_git_blob"]: x["git_blob_sha"] for x in FAILURE["uploads"]
                      if x["status"] == "UPLOADED_EXACT"}
        assert all(key == value for key, value in blob_cache.items())
        original_files = {x["path"]: x for x in FAILURE["files"]}
        retained_files = {x["path"]: x for x in RECOVERY["retained_prefix_entries"]}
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
            if path in original_files:
                assert all(row[key] == original_files[path][key] for key in ("bytes", "sha256", "git_blob_sha"))
            if path in retained_files:
                assert all(row[key] == retained_files[path][key] for key in ("bytes", "sha256", "git_blob_sha"))
                assert retained_files[path]["mode"] == "100644"
                STATE["files"].append(row)
                STATE["reused_retained_file_count"] += 1
                return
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
        def add_exact_large_journal(z, info, aid):
            assert aid == PACKED_ARTIFACT and info.filename == JOURNAL_MEMBER
            assert info.file_size == JOURNAL_BYTES and info.compress_size == JOURNAL_COMPRESSED_BYTES
            assert info.CRC == JOURNAL_CRC32 and oct(info.external_attr >> 16) == JOURNAL_MODE
            assert MAX_MEMBER < info.file_size <= MAX_EXPANDED
            digest = hashlib.sha256()
            object_digest = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            offset = 0
            crc = 0
            pieces = []
            prefix = PREFIX + "/original_member_parts/" + str(aid) + "/" + JOURNAL_MEMBER
            with z.open(info) as stream:
                while True:
                    piece = stream.read(PART)
                    if not piece:
                        break
                    assert 0 < len(piece) <= PART and offset + len(piece) <= info.file_size
                    digest.update(piece); object_digest.update(piece)
                    crc = zlib.crc32(piece, crc) & 0xffffffff
                    path = prefix + "/part-" + str(len(pieces)).zfill(3) + ".bin"
                    add(path, piece, {"artifact_id": aid, "zip_member": info.filename,
                        "offset": offset, "opaque_original_zip": True, "original_member_part": True})
                    pieces.append({"path": path, "offset": offset, "bytes": len(piece),
                        "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
                    offset += len(piece)
                assert stream.read(1) == b""
            assert offset == JOURNAL_BYTES and crc == JOURNAL_CRC32 and len(pieces) == 17
            manifest = {"schema": "e8-exact-original-large-zip-member-parts-v1",
                "artifact_id": aid, "original_member": info.filename,
                "original_member_path": PREFIX + "/" + EXPECTED[aid][2] + "/" + info.filename,
                "original_member_bytes": offset, "original_member_sha256": digest.hexdigest(),
                "original_member_git_blob_sha": object_digest.hexdigest(),
                "original_member_git_blob_created": False,
                "original_zip_mode": JOURNAL_MODE, "original_crc32": crc,
                "original_compressed_bytes": JOURNAL_COMPRESSED_BYTES,
                "parts": pieces, "exact_journal_exception": True,
                "ordinary_member_cap": MAX_MEMBER, "unchanged_total_expanded_cap": MAX_EXPANDED,
                "all_original_member_bytes_preserved": True,
                "inner_archive_expanded": False, "recompression": False}
            add(prefix + "/PARTS.json",
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_original_member_slice_manifest": True})
            STATE.setdefault("large_original_members", []).append(manifest)
            STATE["recovery"]["journal_preserved_exactly"] = True
            save()
        for aid in sorted(EXPECTED):
            data = read_retained_archive(aid)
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
                prior_inspection = [x for x in FAILURE["archive_inspections"] if x["artifact_id"] == aid]
                assert prior_inspection == [inspection]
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
                    if aid == PACKED_ARTIFACT and name == JOURNAL_MEMBER:
                        add_exact_large_journal(z, info, aid)
                        continue
                    if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:
                        assert packed is not None and info.file_size == packed["bytes"]
                        if info.file_size > MAX_MEMBER:
                            add_large_packed_member(z, info, aid, packed)
                            continue
                    assert info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:
                        assert sha(raw) == packed["sha256"]
                    add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        assert set(original_files).issubset(seen_paths)
        assert STATE["reused_retained_file_count"] == len(retained_files) == 201
        assert len(STATE["retained_git_blob_reads"]) == 46
        assert all(x["status"] == "EXACT_RETAINED_GIT_BYTES" for x in STATE["retained_git_blob_reads"])
        assert STATE["recovery"]["journal_preserved_exactly"] is True
        assert len(STATE["large_original_members"]) == 2
        assert {x["original_member"] for x in STATE["large_original_members"]} == {JOURNAL_MEMBER, PACKED_MEMBER}
        assert len(STATE["files"]) == len(seen_paths) == 343
        STATE["recovery"]["all_original_file_records_verified"] = len(original_files)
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
