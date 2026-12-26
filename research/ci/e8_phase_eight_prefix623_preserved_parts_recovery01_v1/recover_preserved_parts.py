#!/usr/bin/env python3
"""Recover fixed Phase8 prefix623 original artifacts from preserved Git parts only."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile, zlib

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-phase-eight-prefix623-preserved-parts-recovery01"
WORKFLOW = ".github/workflows/research-e8-phase-eight-prefix623-preserved-parts-recovery01.yml"
ORIGINAL_RUN = 51991319046
ORIGINAL_JOB = 160749999451
ORIGINAL_HEAD = "1b46d16381f68377693ac3edfb35e0e018c70c38"
EXPECTED = {
    17930112464: (251943216, "38822aa5dff5657cb60ec2fb9b9b263d0f5384f7363591c8b89cfe5ee80569c9", "original_output"),
    17929284833: (436, "444d8e2cbe13cd01195179ff0b75bdce31d2459badaa901682b94051e0269aaa", "original_upload_receipt"),
}
PREFIX = "reports/research/EightPhaseEightPrefix623Intake02/51991319046"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17930112464
PACKED_MEMBER = "packed/intake_delta_content.zip"
PACK_RECEIPT_MEMBER = "packed/PACK_RECEIPT.json"
FAILED_COLLECTOR_HEAD = "99fbdaa246c31a6697daddbe75737a735ffc809d"
FAILED_COLLECTOR_RUN = 51999926605
FAILED_COLLECTOR_TREE = "67c35a8a17fc75682df2cd3e8b165640c4110162"
FAILED_COLLECTOR_SOURCE_SHA = "913999b3958fdbd7db5477b3dccf73cd5cf3846a969a8bf8df52c9904f9effad"
PRESERVED_CURRENT_TREE = "6e27b85b202cf55ca4e5ddcdf3829da1bd7045d9"
PRESERVED_PREFIX_TREE = "ba60103e578a014a1a813d0bf5b3670638fcdd44"
PRIOR_RECEIPT_INPUT = ("ORIGINAL_PUBLICATION_RECEIPT.json", 141257, "896c5a2d28ed0952a4a3fd8904f021fd65896b4735d1a4b3cd49d24088acdc6d")
PARTS_INPUT = ("ORIGINAL_PARTS.json", 23417, "20a519d0671e3eda1d75d135784fd6272ff99249f3edda4c554ba160c4a5fb0c")
PRIOR_RECEIPT_PIN = {
    "git_blob": "76a34f76b63c7f565ce83c285fb8ac04dd9e9dd9",
    "sha256": "896c5a2d28ed0952a4a3fd8904f021fd65896b4735d1a4b3cd49d24088acdc6d",
    "bytes": 141257
}
ORIGINAL_METADATA = {
    "conclusion": "success",
    "head_branch": "research/e8-phase-eight-prefix623-intake02",
    "head_sha": "1b46d16381f68377693ac3edfb35e0e018c70c38",
    "id": 51991319046,
    "path": ".github/workflows/research-e8-phase-eight-prefix623-intake02.yml",
    "run_attempt": 1,
    "status": "completed"
}
FIXED_LARGE_METADATA = {
    "packed/INVENTORY.json": {
        "bytes": 41999213,
        "compressed_bytes": 6247407,
        "crc32": 2093405515,
        "sha256": "e659361ac2919ba606b94af068cf08b560c7afe86ea73c475f7b7ca6dc6e39c8"
    },
    "packed/MANIFEST.json": {
        "bytes": 42633125,
        "compressed_bytes": 6588090,
        "crc32": 1227697397,
        "sha256": None
    }
}
PRESERVED_PARTS = {}
ROOTED_FILES = {}
PRIOR_STATE = None
ALLOWED_PART_BLOBS = set()
PACKER_SHA = "3079023f6bcc93b49dab83477d1e39ad0f3c7675d427db71e58653a9494f12b8"
INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INTAKE_SHA = "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
TOKEN = None
RECEIPT = None
STATE = {"status": "STARTED", "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
         "original_head": ORIGINAL_HEAD, "original_attempt": 1,
         "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
         "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
         "artifacts": [], "metadata_only": True,
         "original_api_calls": 0, "original_log_reads": 0,
         "original623_semantic_acceptance_claimed": False,
         "recovery_source": "ROOTED_ORIGINAL_GIT_PARTS_ONLY"}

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
    assert path.startswith("/") and not path.startswith("//") and not redirect
    if method == "POST":
        assert path in ("/git/blobs", "/git/trees")
    else:
        assert method == "GET" and body is None
        own_run = "/actions/runs/" + str(STATE["publisher_run"])
        own_list = None
        if "publisher_workflow_id" in STATE:
            own_list = "/actions/workflows/" + str(STATE["publisher_workflow_id"]) + (
                "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
        if path in (own_run, own_list):
            pass
        elif path == "/git/commits/" + STATE["publisher_commit"]:
            pass
        elif path.startswith("/git/blobs/"):
            assert path[len("/git/blobs/"):] in ALLOWED_PART_BLOBS
        else:
            assert path.startswith("/git/trees/")
            oid = path[len("/git/trees/"):]
            assert len(oid) == 40 and all(char in "0123456789abcdef" for char in oid)
            STATE["git_tree_reads"] = STATE.get("git_tree_reads", 0) + 1
            assert STATE["git_tree_reads"] <= 16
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

def read_fixed_document(name, expected_bytes, expected_sha256):
    path = Path(__file__).parent / name
    assert path.is_file() and not path.is_symlink()
    data = path.read_bytes()
    assert len(data) == expected_bytes and sha(data) == expected_sha256
    document = json.loads(data)
    assert isinstance(document, dict)
    return document

def load_preserved_inputs():
    global PRESERVED_PARTS, ROOTED_FILES, PRIOR_STATE, ALLOWED_PART_BLOBS
    prior = read_fixed_document(*PRIOR_RECEIPT_INPUT)
    bundle = read_fixed_document(*PARTS_INPUT)
    assert prior["status"] == "FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"
    assert prior["publisher_commit"] == FAILED_COLLECTOR_HEAD
    assert prior["publisher_run"] == FAILED_COLLECTOR_RUN
    assert prior["publisher_source_sha256"] == FAILED_COLLECTOR_SOURCE_SHA
    assert prior["base_tree"] == FAILED_COLLECTOR_TREE
    assert prior["current_tree"] == PRESERVED_CURRENT_TREE
    assert prior["original_run"] == ORIGINAL_RUN and prior["original_job"] == ORIGINAL_JOB
    assert prior["original_head"] == ORIGINAL_HEAD and prior["original_attempt"] == 1
    for key in ("proof_calls", "intake_calls", "source_helper_calls", "commit_writes", "ref_writes"):
        assert type(prior[key]) is int and prior[key] == 0
    original = prior["original_run_metadata"]
    assert original == ORIGINAL_METADATA
    assert len(prior["trees"]) == 5
    chain = FAILED_COLLECTOR_TREE
    rooted_count = 0
    for item in prior["trees"]:
        assert item["status"] == "CREATED" and item["base_tree"] == chain
        assert type(item["entries"]) is int and item["entries"] > 0
        rooted_count += item["entries"]
        chain = item["tree"]
    assert chain == PRESERVED_CURRENT_TREE and rooted_count == 217
    assert len(prior["files"]) == 220
    assert len({row["path"] for row in prior["files"]}) == 220
    assert {row["path"] for row in prior["files"][217:]} == {
        PREFIX + "/original_output/prefix_intake/" + name
        for name in ("modules.json", "source_pins.json", "outer_files.json")}
    ROOTED_FILES = {row["path"]: row for row in prior["files"][:217]}
    assert all(path.startswith(PREFIX + "/") for path in ROOTED_FILES)
    assert bundle["schema"] == "e8-prefix623-exact-preserved-archive-parts-v1"
    assert bundle["original_publication_receipt"] == PRIOR_RECEIPT_PIN
    assert bundle["preserved_current_tree"] == PRESERVED_CURRENT_TREE
    assert bundle["preserved_prefix_tree"] == PRESERVED_PREFIX_TREE
    assert bundle["original_api_reacquisition"] is False
    assert len(bundle["archives"]) == 2
    PRESERVED_PARTS = {item["artifact_id"]: item for item in bundle["archives"]}
    assert set(PRESERVED_PARTS) == set(EXPECTED)
    part_count = 0
    for aid, manifest in PRESERVED_PARTS.items():
        size, digest, _ = EXPECTED[aid]
        assert manifest["archive_bytes"] == size and manifest["archive_sha256"] == digest
        assert manifest["recompression"] is False
        expected_parts = (size + PART - 1) // PART
        assert len(manifest["parts"]) == expected_parts
        offset = 0
        for index, piece in enumerate(manifest["parts"]):
            path = PREFIX + "/original_archives/" + str(aid) + "/part-" + str(index).zfill(3) + ".bin"
            assert piece["path"] == path and piece["offset"] == offset
            assert type(piece["bytes"]) is int and piece["bytes"] == min(PART, size - offset)
            row = ROOTED_FILES[path]
            assert row["bytes"] == piece["bytes"] and row["sha256"] == piece["sha256"]
            assert row["git_blob_sha"] == piece["git_blob_sha"]
            assert row["origin"] == {"artifact_id": aid, "offset": offset, "opaque_original_zip": True}
            ALLOWED_PART_BLOBS.add(piece["git_blob_sha"])
            offset += piece["bytes"]
            part_count += 1
        assert offset == size
        manifest_path = PREFIX + "/original_archives/" + str(aid) + "/PARTS.json"
        raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
        assert ROOTED_FILES[manifest_path]["sha256"] == sha(raw)
        assert ROOTED_FILES[manifest_path]["git_blob_sha"] == git_blob(raw)
    assert part_count == len(ALLOWED_PART_BLOBS) == 62
    completed = [row for row in prior["uploads"] if row["status"] == "UPLOADED_EXACT"]
    assert len(completed) == 63 and len(prior["uploads"]) == 64
    for row in completed:
        assert row["expected_git_blob"] == row["git_blob_sha"]
        file_row = next(item for item in prior["files"] if item["path"] == row["label"])
        assert (file_row["bytes"], file_row["sha256"], file_row["git_blob_sha"]) == (
            row["bytes"], row["sha256"], row["git_blob_sha"])
    pending_upload = prior["uploads"][-1]
    assert pending_upload["status"] == "STARTED"
    assert pending_upload["label"] == PREFIX + "/original_output/packed/INVENTORY.json"
    assert pending_upload["bytes"] == 41999213
    assert pending_upload["sha256"] == FIXED_LARGE_METADATA["packed/INVENTORY.json"]["sha256"]
    PRIOR_STATE = prior
    STATE["prior_preservation"] = {"receipt": PRIOR_RECEIPT_PIN,
        "collector_head": FAILED_COLLECTOR_HEAD, "collector_run": FAILED_COLLECTOR_RUN,
        "current_tree": PRESERVED_CURRENT_TREE, "prefix_tree": PRESERVED_PREFIX_TREE,
        "rooted_files": 217, "unrooted_recorded_files": 3, "preserved_archive_parts": 62,
        "failed_inventory_blob_creation_confirmed": False}
    save()

def verify_preserved_prefix(tree):
    current = tree
    evidence = []
    for component in PREFIX.split("/"):
        document = request("/git/trees/" + current)
        assert document["sha"] == current and document.get("truncated") is False
        entries = document["tree"]
        assert isinstance(entries, list) and 0 < len(entries) <= 10000
        assert len({entry["path"] for entry in entries}) == len(entries)
        raw = bytearray()
        for entry in sorted(entries, key=lambda value:
                (value["path"] + ("/" if value["type"] == "tree" else "")).encode()):
            assert "/" not in entry["path"] and "\0" not in entry["path"]
            raw.extend(entry["mode"].lstrip("0").encode() + b" " + entry["path"].encode() + b"\0")
            raw.extend(bytes.fromhex(entry["sha"]))
        assert hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == current
        matches = [entry for entry in entries if entry["path"] == component]
        assert len(matches) == 1 and matches[0]["type"] == "tree" and matches[0]["mode"] == "040000"
        evidence.append({"parent_tree": current, "component": component, "tree": matches[0]["sha"]})
        current = matches[0]["sha"]
    assert current == PRESERVED_PREFIX_TREE
    STATE["preserved_prefix_identity_checked"] = evidence
    STATE["rooted_files_reused"] = []
    save()

def from_preserved_parts(aid):
    size, digest, label = EXPECTED[aid]
    manifest = PRESERVED_PARTS[aid]
    record = {"artifact_id": aid, "bytes": size, "sha256": digest,
              "label": label, "status": "PRESERVED_GIT_ARCHIVE_READ_STARTED",
              "source": "EXACT_ROOTED_ORIGINAL_GIT_PARTS", "original_api_calls": 0}
    STATE["artifacts"].append(record); save()
    data = bytearray()
    for part in manifest["parts"]:
        assert len(data) == part["offset"]
        document = request("/git/blobs/" + part["git_blob_sha"])
        assert document["sha"] == part["git_blob_sha"]
        assert document["encoding"] == "base64" and document["size"] == part["bytes"]
        piece = base64.b64decode("".join(document["content"].split()), validate=True)
        assert len(piece) == part["bytes"] and sha(piece) == part["sha256"]
        assert git_blob(piece) == part["git_blob_sha"]
        data.extend(piece)
        assert len(data) <= size
        STATE.setdefault("retained_part_reads", []).append({
            "artifact_id": aid, "path": part["path"], "bytes": len(piece),
            "sha256": part["sha256"], "git_blob_sha": part["git_blob_sha"]})
        save()
    assert len(data) == size and sha(data) == digest
    record["status"] = "PRESERVED_ORIGINAL_ARCHIVE_RECONSTRUCTED_EXACT"; save()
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
    assert type(accepted["pairs"]) is int and accepted["pairs"] == 623
    for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256"):
        digest = accepted[key]
        assert isinstance(digest, str) and len(digest) == 64
        assert all(char in "0123456789abcdef" for char in digest)
    # Bind the observed pack contract to the exact original metadata members.
    # This preserves source custody only; original622 and Phase8 acceptance
    # still require independent semantic comparison after preservation.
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
    assert type(intake["pairs"]) is int and intake["pairs"] == len(modules) == 623
    assert intake["status"] == INTAKE_STATUS
    assert intake["source_plan_sha256"] == accepted["source_plan_sha256"]
    assert intake["modules_sha256"] == accepted["modules_sha256"]
    assert intake["compilers_invoked"] == intake["checkers_invoked"] == intake["graph_queries_invoked"] == 0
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
        "original623_semantic_acceptance_claimed": False,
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
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-phase-eight-prefix623-preserved-parts-recovery01"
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
        load_preserved_inputs()
        current = request("/actions/runs/" + str(STATE["publisher_run"]))
        assert current["head_sha"] == STATE["publisher_commit"]
        assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW
        assert current["run_attempt"] == 1
        STATE["publisher_workflow_id"] = current["workflow_id"]
        prior = request("/actions/workflows/" + str(current["workflow_id"]) +
            "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
        assert prior["total_count"] == len(prior["workflow_runs"]) == 1
        assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]
        source = request("/git/commits/" + STATE["publisher_commit"])
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["original_run_metadata"] = PRIOR_STATE["original_run_metadata"]
        verify_preserved_prefix(tree)
        pending = []
        pending_bytes = 0
        blob_cache = {row["git_blob_sha"]: row["git_blob_sha"]
            for row in PRIOR_STATE["uploads"] if row["status"] == "UPLOADED_EXACT"}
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
            if path in ROOTED_FILES:
                assert row == ROOTED_FILES[path]
                STATE["files"].append(row)
                STATE["rooted_files_reused"].append(path)
                return
            entry = {"path": path, "mode": "100644", "type": "blob"}
            if origin.get("opaque_original_journal") or origin.get("opaque_original_metadata"):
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
        def add_large_fixed_metadata_member(z, info, aid):
            assert aid == PACKED_ARTIFACT and info.filename in FIXED_LARGE_METADATA
            expected = FIXED_LARGE_METADATA[info.filename]
            assert not info.is_dir() and not info.flag_bits & 1
            assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
            assert PART < info.file_size == expected["bytes"] <= MAX_MEMBER
            assert info.compress_size == expected["compressed_bytes"] and info.CRC == expected["crc32"]
            digest = hashlib.sha256()
            object_digest = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            crc32 = 0
            offset = 0
            pieces = []
            prefix = PREFIX + "/original_member_parts/" + str(aid) + "/" + info.filename
            with z.open(info) as stream:
                while True:
                    piece = stream.read(PART)
                    if not piece:
                        break
                    assert 0 < len(piece) <= PART and offset + len(piece) <= info.file_size
                    digest.update(piece); object_digest.update(piece)
                    crc32 = zlib.crc32(piece, crc32)
                    path = prefix + "/part-" + str(len(pieces)).zfill(3) + ".bin"
                    add(path, piece, {"artifact_id": aid, "zip_member": info.filename,
                        "offset": offset, "opaque_original_metadata": True, "original_member_part": True})
                    pieces.append({"path": path, "offset": offset, "bytes": len(piece),
                        "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
                    offset += len(piece)
                assert stream.read(1) == b""
            assert offset == info.file_size and (crc32 & 0xffffffff) == info.CRC
            if expected["sha256"] is not None:
                assert digest.hexdigest() == expected["sha256"]
            binding = {"artifact_id": aid, "member": info.filename,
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
                "metadata_json_parsed": False, "recompression": False}
            manifest = {"schema": "e8-exact-original-fixed-metadata-member-parts-v1",
                "artifact_id": aid, "original_member": info.filename,
                "original_member_path": PREFIX + "/" + EXPECTED[aid][2] + "/" + info.filename,
                "original_member_bytes": offset, "original_member_sha256": digest.hexdigest(),
                "original_member_git_blob_sha": object_digest.hexdigest(),
                "original_member_git_blob_created_by_recovery": False,
                "original_zip_mode": oct(info.external_attr >> 16), "original_crc32": info.CRC,
                "parts": pieces, "original_archive_binding": binding,
                "all_original_member_bytes_preserved": True,
                "metadata_json_parsed": False, "inner_archive_expanded": False, "recompression": False}
            add(prefix + "/PARTS.json",
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_original_member_slice_manifest": True,
                 "fixed_original_metadata": True})
            STATE.setdefault("large_original_members", []).append(manifest)
            save()
        for aid in sorted(EXPECTED):
            data = from_preserved_parts(aid)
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
                            flush()
                            continue
                    if aid == PACKED_ARTIFACT and name in FIXED_LARGE_METADATA:
                        add_large_fixed_metadata_member(z, info, aid)
                        flush()
                        continue
                    assert info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:
                        assert sha(raw) == packed["sha256"]
                    add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        assert set(STATE["rooted_files_reused"]) == set(ROOTED_FILES)
        assert len(STATE["rooted_files_reused"]) == 217
        assert len(STATE["retained_part_reads"]) == 62
        assert len(STATE["files"]) == 305
        assert len(STATE["large_original_members"]) == 3
        STATE["original_zip_member_count"] = sum(item["member_count"] for item in STATE["archive_inspections"])
        assert STATE["original_zip_member_count"] == 159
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
