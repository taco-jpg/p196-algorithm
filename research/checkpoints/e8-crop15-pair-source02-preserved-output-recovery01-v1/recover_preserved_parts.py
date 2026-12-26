#!/usr/bin/env python3
"""Recover only the fixed Crop SOURCE output from preserved Git parts; leave its receipt untouched."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-crop15-pair-source02-preserved-output-recovery01"
WORKFLOW = ".github/workflows/research-e8-crop15-pair-source02-preserved-output-recovery01.yml"
ORIGINAL_RUN = 52012094090
ORIGINAL_JOB = 160816605569
ORIGINAL_HEAD = "60bd26d2d373390c1e436266aa763b58de692d38"
EXPECTED = {
    17936623077: (7827015, "658999e060778c380c4e44dd354aca320d3c6b0ef32b7ab54fcae01cef70db5b", "original_output"),
}
UNTOUCHED_ORIGINAL_RECEIPT = {
    "id": 17937151865,
    "name": "e8-crop15-pair-source-prepare02-receipt-52012094090-1",
    "bytes": 483,
    "sha256": "db2312e24c69f969b99dc46080275fa1fada85cde94660491fd7c0c554413c34",
    "label": "original_upload_receipt",
    "state": "UNTOUCHED_EXCLUDED_FROM_RECOVERY"
}
PREFIX = "reports/research/EightCrop15PairSource02/52012094090"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
FAILED_COLLECTOR_HEAD = "43d4b41ea10f683ba00f33e95f715b605b562329"
FAILED_COLLECTOR_RUN = 52015176934
FAILED_COLLECTOR_TREE = "ea73d110d416c6191faf76abce5541ca99d89c4d"
FAILED_COLLECTOR_SOURCE_SHA = "637661852d2b2be0525fd8eafa4f426b6c40265e309cc4674316de02941f74d0"
PRESERVED_CURRENT_TREE = "148fbad507663bfdf387b88c29dfa4da8f56fe4f"
PRESERVED_PREFIX_TREE = "0cd8c44ee8feef66e0f3ecbf773f4cc6806ddb1e"
PRIOR_RECEIPT_INPUT = ("ORIGINAL_PUBLICATION_RECEIPT.json", 159896, "570c2b5b9022483ba357fd0b9cf36315401ac17db8472eee3c8c5e65fd079fe2")
PARTS_INPUT = ("ORIGINAL_PARTS.json", 1761, "bf81c09052854b23f4f6773c866a7ef276ce9f5c7314f0b4a93e6ff84e389f31")
PRIOR_RECEIPT_PIN = {
    "git_blob": "9202133df4df9a13339d8a545d94931f497ed5cf",
    "sha256": "570c2b5b9022483ba357fd0b9cf36315401ac17db8472eee3c8c5e65fd079fe2",
    "bytes": 159896
}
ORIGINAL_METADATA = {
    "conclusion": "success",
    "head_branch": "research/e8-crop15-pair-source-prepare02",
    "head_sha": "60bd26d2d373390c1e436266aa763b58de692d38",
    "id": 52012094090,
    "path": ".github/workflows/research-e8-crop15-pair-source-prepare02.yml",
    "run_attempt": 1,
    "status": "completed"
}
PRESERVED_PARTS = {}
ROOTED_FILES = {}
RECORDED_FILES = {}
PRIOR_STATE = None
ALLOWED_PART_BLOBS = set()
TOKEN = None
RECEIPT = None
STATE = {"status": "STARTED", "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
         "original_head": ORIGINAL_HEAD, "original_attempt": 1,
         "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
         "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
         "artifacts": [], "metadata_only": True,
         "original_api_calls": 0, "original_log_reads": 0,
         "collection_scope": "ORIGINAL_OUTPUT_ONLY",
         "untouched_original_receipt": UNTOUCHED_ORIGINAL_RECEIPT,
         "original_upload_receipt_collected": False,
         "complete_original_pair_claimed": False,
         "actual_source_custody_approval_claimed": False,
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
    global PRESERVED_PARTS, ROOTED_FILES, RECORDED_FILES, PRIOR_STATE, ALLOWED_PART_BLOBS
    prior = read_fixed_document(*PRIOR_RECEIPT_INPUT)
    bundle = read_fixed_document(*PARTS_INPUT)
    assert prior["status"] == "FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"
    assert prior["publisher_commit"] == FAILED_COLLECTOR_HEAD
    assert prior["publisher_run"] == FAILED_COLLECTOR_RUN
    assert prior["publisher_source_sha256"] == FAILED_COLLECTOR_SOURCE_SHA
    assert prior["base_tree"] == FAILED_COLLECTOR_TREE
    assert prior["current_tree"] == PRESERVED_CURRENT_TREE
    assert prior["failed_api_request"] == {"method": "POST", "path": "/git/trees", "status": 422}
    assert prior["original_run"] == ORIGINAL_RUN and prior["original_job"] == ORIGINAL_JOB
    assert prior["original_head"] == ORIGINAL_HEAD and prior["original_attempt"] == 1
    for key in ("proof_calls", "intake_calls", "source_helper_calls", "commit_writes", "ref_writes"):
        assert type(prior[key]) is int and prior[key] == 0
    assert prior["original_run_metadata"] == ORIGINAL_METADATA
    assert len(prior["artifacts"]) == 1
    original = prior["artifacts"][0]
    assert original == {"artifact_id": 17936623077, "bytes": 7827015,
        "sha256": "658999e060778c380c4e44dd354aca320d3c6b0ef32b7ab54fcae01cef70db5b",
        "label": "original_output", "status": "DOWNLOADED_ORIGINAL_BYTES"}
    assert UNTOUCHED_ORIGINAL_RECEIPT["id"] not in EXPECTED
    assert len(prior["trees"]) == 3
    chain = FAILED_COLLECTOR_TREE
    rooted_count = 0
    for item in prior["trees"][:2]:
        assert item["status"] == "CREATED" and item["base_tree"] == chain
        assert type(item["entries"]) is int and item["entries"] == 150
        rooted_count += item["entries"]
        chain = item["tree"]
    assert chain == PRESERVED_CURRENT_TREE and rooted_count == 300
    assert prior["trees"][2] == {"base_tree": PRESERVED_CURRENT_TREE,
        "entries": 26, "status": "STARTED"}
    assert len(prior["files"]) == 326
    assert len({row["path"] for row in prior["files"]}) == 326
    RECORDED_FILES = {row["path"]: row for row in prior["files"]}
    ROOTED_FILES = {row["path"]: row for row in prior["files"][:300]}
    assert all(path.startswith(PREFIX + "/") for path in RECORDED_FILES)
    assert all(row["origin"].get("artifact_id", 17936623077) == 17936623077
        for row in RECORDED_FILES.values())
    assert bundle["schema"] == "e8-crop15-source02-output-only-preserved-parts-v1"
    assert bundle["original_publication_receipt"] == PRIOR_RECEIPT_PIN
    assert bundle["preserved_current_tree"] == PRESERVED_CURRENT_TREE
    assert bundle["preserved_prefix_tree"] == PRESERVED_PREFIX_TREE
    assert bundle["original_api_reacquisition"] is False
    assert bundle["collection_scope"] == "ORIGINAL_OUTPUT_ONLY"
    assert bundle["untouched_original_receipt"] == UNTOUCHED_ORIGINAL_RECEIPT
    assert len(bundle["archives"]) == 1
    PRESERVED_PARTS = {item["artifact_id"]: item for item in bundle["archives"]}
    assert set(PRESERVED_PARTS) == set(EXPECTED) == {17936623077}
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
        assert ROOTED_FILES[manifest_path]["bytes"] == len(raw)
        assert ROOTED_FILES[manifest_path]["sha256"] == sha(raw)
        assert ROOTED_FILES[manifest_path]["git_blob_sha"] == git_blob(raw)
    assert part_count == len(ALLOWED_PART_BLOBS) == 2
    completed = [row for row in prior["uploads"] if row["status"] == "UPLOADED_EXACT"]
    assert len(completed) == len(prior["uploads"]) == 3
    for row in completed:
        assert row["expected_git_blob"] == row["git_blob_sha"]
        file_row = RECORDED_FILES[row["label"]]
        assert (file_row["bytes"], file_row["sha256"], file_row["git_blob_sha"]) == (
            row["bytes"], row["sha256"], row["git_blob_sha"])
    unrooted_completed = [row for row in completed if row["label"] not in ROOTED_FILES]
    assert len(unrooted_completed) == 1
    assert unrooted_completed[0]["label"] == PREFIX + "/original_output/accepted622/intake/modules.json"
    assert unrooted_completed[0]["git_blob_sha"] == "15acb7d1388025ec7c8ab92f17d066e2d38bf37c"
    assert unrooted_completed[0]["bytes"] == 1811540
    PRIOR_STATE = prior
    STATE["prior_preservation"] = {"receipt": PRIOR_RECEIPT_PIN,
        "collector_head": FAILED_COLLECTOR_HEAD, "collector_run": FAILED_COLLECTOR_RUN,
        "current_tree": PRESERVED_CURRENT_TREE, "prefix_tree": PRESERVED_PREFIX_TREE,
        "rooted_files": 300, "unrooted_recorded_files": 26, "preserved_archive_parts": 2,
        "completed_blob_uploads": 3, "completed_unrooted_blob_uploads": 1,
        "pending_tree_creation_confirmed": False, "original_receipt_acquired": False}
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

def from_preserved_parts(aid, add):
    size, digest, label = EXPECTED[aid]
    manifest = PRESERVED_PARTS[aid]
    record = {"artifact_id": aid, "bytes": size, "sha256": digest,
              "label": label, "status": "PRESERVED_GIT_ARCHIVE_READ_STARTED",
              "source": "EXACT_ROOTED_ORIGINAL_GIT_PARTS", "original_api_calls": 0}
    STATE["artifacts"].append(record); save()
    target = RECEIPT.parent / ("retained-original-" + str(aid) + ".zip")
    assert not target.exists()
    running_sha = hashlib.sha256()
    offset = 0
    with target.open("xb") as output:
        for part in manifest["parts"]:
            assert offset == part["offset"]
            document = request("/git/blobs/" + part["git_blob_sha"])
            assert document["sha"] == part["git_blob_sha"]
            assert document["encoding"] == "base64" and document["size"] == part["bytes"]
            piece = base64.b64decode("".join(document["content"].split()), validate=True)
            assert len(piece) == part["bytes"] and sha(piece) == part["sha256"]
            assert git_blob(piece) == part["git_blob_sha"]
            assert output.write(piece) == len(piece)
            running_sha.update(piece)
            add(part["path"], piece, {"artifact_id": aid, "offset": offset, "opaque_original_zip": True})
            offset += len(piece)
            assert offset <= size
            STATE.setdefault("retained_part_reads", []).append({
                "artifact_id": aid, "path": part["path"], "bytes": len(piece),
                "sha256": part["sha256"], "git_blob_sha": part["git_blob_sha"]})
            save()
    assert offset == target.stat().st_size == size and running_sha.hexdigest() == digest
    record["status"] = "PRESERVED_ORIGINAL_ARCHIVE_RECONSTRUCTED_EXACT"
    record["reconstruction_storage"] = "STREAMED_TEMPORARY_FILE"
    save()
    return target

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
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-crop15-pair-source02-preserved-output-recovery01"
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
            if path in RECORDED_FILES:
                assert row == RECORDED_FILES[path]
            if path in ROOTED_FILES:
                STATE["files"].append(row)
                STATE["rooted_files_reused"].append(path)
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
        for aid in sorted(EXPECTED):
            archive_path = from_preserved_parts(aid, add)
            parts_manifest = PRESERVED_PARTS[aid]
            add(PREFIX + "/original_archives/" + str(aid) + "/PARTS.json",
                (json.dumps(parts_manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_byte_slice_manifest": True})
            flush()
            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"
            save()
            with zipfile.ZipFile(archive_path) as z:
                infos = z.infolist()
                assert 0 < len(infos) <= 10000
                assert sum(i.file_size for i in infos) <= MAX_EXPANDED
                inspection = {"artifact_id": aid, "archive_bytes": EXPECTED[aid][0],
                    "archive_sha256": EXPECTED[aid][1], "member_count": len(infos),
                    "expanded_bytes": sum(i.file_size for i in infos),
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
                    assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        assert set(STATE["rooted_files_reused"]) == set(ROOTED_FILES)
        assert len(STATE["rooted_files_reused"]) == 300
        assert set(RECORDED_FILES).issubset(seen_paths)
        assert len(STATE["retained_part_reads"]) == 2
        assert {item["artifact_id"] for item in STATE["retained_part_reads"]} == {17936623077}
        assert len(STATE["artifacts"]) == len(STATE["archive_inspections"]) == 1
        STATE["original_zip_member_count"] = STATE["archive_inspections"][0]["member_count"]
        STATE["original_non_directory_member_count"] = sum(
            not item["directory"] for item in STATE["archive_inspections"][0]["members"])
        assert len(STATE["files"]) == STATE["original_non_directory_member_count"] + 4
        assert len(STATE["files"]) >= len(RECORDED_FILES)
        assert UNTOUCHED_ORIGINAL_RECEIPT["id"] not in EXPECTED
        assert STATE["original_upload_receipt_collected"] is False
        assert STATE["complete_original_pair_claimed"] is False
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
