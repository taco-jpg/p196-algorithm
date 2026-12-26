#!/usr/bin/env python3
"""Recover the fixed LeftBoundary Native01 pair from exact preserved Git parts only."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-left-boundary-native01-preserved-parts-recovery01"
WORKFLOW = ".github/workflows/research-e8-left-boundary-native01-preserved-parts-recovery01.yml"
# Actual terminal observations are required before deployment. None is intentional.
ORIGINAL_RUN = 52008433118
ORIGINAL_JOB = 160804860319
ORIGINAL_HEAD = "cd6a1ce5cbb57bd4d3397cceb80ffc5902fa1f20"
ORIGINAL_CONCLUSION = "success"
ORIGINAL_BRANCH = "research/e8-hosted-left-boundary01"
ORIGINAL_WORKFLOW = ".github/workflows/research-e8-hosted-left-boundary01.yml"
EXPECTED = {
    17935823875: (108307650, "1e306e31f44f59c300f10df2dd163aa86807745da31d6e85f0d61e6e2e828826", "original_output"),
    17935538912: (359, "fbe97be1e6c2b270dbda2e3b49d0d3965bef56bccb576b50b06cb3aaffa09925", "original_upload_receipt"),
}
EXPECTED_NAMES = {
    17935823875: "e8-hosted-left-boundary01-52008433118-1",
    17935538912: "e8-hosted-left-boundary01-receipt-52008433118-1",
}
PREFIX = "reports/research/EightPrefixCertificateNative/e8-native-scalar-moving622-leftboundary01-52008433118"
PART = 4 * 1024**2
DIRECT_MEMBER_MAX = PART
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17935823875
PACKED_MEMBER = "result_packet/native_result.zip"
PACK_RECEIPT_MEMBER = "result_packet/PACKER_RECEIPT.json"
TRANSPORT_MEMBER = "result_packet/transport_artifact.json"
PACKER_SHA = "778bf67fe564d41a429ccee4cf74b4094f70cae48f3a7b240d7eb57636f333e9"
RESULT_INTAKE_SHA = "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2"
SOURCE_PLAN_SHA = "a15cc16623d9bc42c4ef1e35b2ec5d0a5fee5112e02d3cf6288688f960a9367c"
SOURCE_COMMIT = "7b2510496bc5d989fc9720e6ba1ae1a4e373f216"
SOURCE_TREE = "fb4786f08d78ff3e61e61f4afc4e0e8e479ff5a5"
ACCEPTED_PARENT = {
    "pairs": 622,
    "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
    "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
    "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
}
FAILED_COLLECTOR_HEAD = "47d6d490f51abfc3a8e1186b9e2844eca3333e7a"
FAILED_COLLECTOR_RUN = 52013108883
FAILED_COLLECTOR_TREE = "ce73db3362c643f89489d93f9b68ddb255574763"
FAILED_COLLECTOR_SOURCE_SHA = "5c5d52f252092a31c6e44222760277b1e35a64fbd5f3204e023d1a8faceadeda"
PRESERVED_CURRENT_TREE = "fdfe6ebe870ae78a4de4088d1c52d2f96170d253"
PRESERVED_PREFIX_TREE = "2205a20349d6c4d098b6281f38a60641dbe58fed"
PRIOR_RECEIPT_INPUT = ("ORIGINAL_PUBLICATION_RECEIPT.json", 822296, "2568a9bee272541746049a85dab6dea1e70a72372c8dc54d33cee6d3f91ca454")
PARTS_INPUT = ("ORIGINAL_PARTS.json", 11712, "20166d6c7738186fcc37d902cde70954696dce821c105a5a54b2dc2473e0c07a")
PRIOR_RECEIPT_PIN = {
  "bytes": 822296,
  "git_blob": "5277b485a6ff01d685cac14f520dd9b4b6ef3921",
  "sha256": "2568a9bee272541746049a85dab6dea1e70a72372c8dc54d33cee6d3f91ca454"
}
ORIGINAL_METADATA = {
  "conclusion": "success",
  "head_branch": "research/e8-hosted-left-boundary01",
  "head_sha": "cd6a1ce5cbb57bd4d3397cceb80ffc5902fa1f20",
  "id": 52008433118,
  "path": ".github/workflows/research-e8-hosted-left-boundary01.yml",
  "run_attempt": 1,
  "status": "completed"
}
PRESERVED_PARTS = {}
ROOTED_FILES = {}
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
         "semantic_acceptance_claimed": False,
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
    assert prior["error_type"] == "RuntimeError"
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
    assert len(prior["trees"]) == 4
    chain = FAILED_COLLECTOR_TREE
    rooted_count = 0
    for item in prior["trees"][:3]:
        assert item["status"] == "CREATED" and item["base_tree"] == chain
        assert type(item["entries"]) is int and item["entries"] > 0
        rooted_count += item["entries"]
        chain = item["tree"]
    assert chain == PRESERVED_CURRENT_TREE and rooted_count == 32
    assert prior["trees"][3] == {"base_tree": PRESERVED_CURRENT_TREE, "entries": 1, "status": "STARTED"}
    assert len(prior["files"]) == 33
    assert len({row["path"] for row in prior["files"]}) == 33
    pending_file = prior["files"][32]
    assert pending_file["path"] == PREFIX + "/archive_inspections/" + str(PACKED_ARTIFACT) + ".json"
    assert pending_file["bytes"] == 721419
    assert pending_file["git_blob_sha"] == "daf5855541a94946ea8dac490e76cc1b9f5108d6"
    assert pending_file["sha256"] == "5d35d91226b3968764e59fd726f776d2fc0494e21952b38a02003b0dfbeb3835"
    ROOTED_FILES = {row["path"]: row for row in prior["files"][:32]}
    assert all(path.startswith(PREFIX + "/") for path in ROOTED_FILES)
    assert pending_file["path"] not in ROOTED_FILES
    assert bundle["schema"] == "e8-left-boundary-native01-exact-preserved-archive-parts-v1"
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
    assert part_count == len(ALLOWED_PART_BLOBS) == 27
    completed = [row for row in prior["uploads"] if row["status"] == "UPLOADED_EXACT"]
    assert len(completed) == len(prior["uploads"]) == 27
    assert {row["label"] for row in completed} == {
        piece["path"] for manifest in PRESERVED_PARTS.values() for piece in manifest["parts"]}
    for row in completed:
        assert row["expected_git_blob"] == row["git_blob_sha"]
        file_row = ROOTED_FILES[row["label"]]
        assert (file_row["bytes"], file_row["sha256"], file_row["git_blob_sha"]) == (
            row["bytes"], row["sha256"], row["git_blob_sha"])
    assert len(prior["archive_inspections"]) == 2
    assert {item["artifact_id"] for item in prior["archive_inspections"]} == set(EXPECTED)
    for inspection in prior["archive_inspections"]:
        aid = inspection["artifact_id"]
        assert inspection["archive_bytes"] == EXPECTED[aid][0]
        assert inspection["archive_sha256"] == EXPECTED[aid][1]
        assert inspection["member_count"] == len(inspection["members"]) == (1919 if aid == PACKED_ARTIFACT else 1)
        assert inspection["expanded_bytes"] == sum(item["bytes"] for item in inspection["members"])
        assert inspection["expanded_bytes"] <= MAX_EXPANDED
        raw = (json.dumps(inspection, indent=2, sort_keys=True) + "\n").encode()
        path = PREFIX + "/archive_inspections/" + str(aid) + ".json"
        row = pending_file if aid == PACKED_ARTIFACT else ROOTED_FILES[path]
        assert (len(raw), sha(raw), git_blob(raw)) == (row["bytes"], row["sha256"], row["git_blob_sha"])
    assert len(prior["original_member_inventories"]) == 1
    inventory = prior["original_member_inventories"][0]
    assert inventory["artifact_id"] == 17935538912 and inventory["member_count"] == 1
    raw = (json.dumps(inventory, indent=2, sort_keys=True) + "\n").encode()
    row = ROOTED_FILES[PREFIX + "/original_member_inventories/17935538912.json"]
    assert (len(raw), sha(raw), git_blob(raw)) == (row["bytes"], row["sha256"], row["git_blob_sha"])
    PRIOR_STATE = prior
    STATE["prior_preservation"] = {"receipt": PRIOR_RECEIPT_PIN,
        "collector_head": FAILED_COLLECTOR_HEAD, "collector_run": FAILED_COLLECTOR_RUN,
        "current_tree": PRESERVED_CURRENT_TREE, "prefix_tree": PRESERVED_PREFIX_TREE,
        "rooted_files": 32, "unrooted_recorded_files": 1, "preserved_archive_parts": 27,
        "pending_inspection_tree_creation_confirmed": False}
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

def inspect_packed_member(z, aid, infos):
    if aid != PACKED_ARTIFACT:
        return None
    by_name = {info.filename: info for info in infos}
    assert len(by_name) == len(infos)
    if PACKED_MEMBER not in by_name:
        return None  # Raw archive and available original failure members remain preservable.
    receipt_info = by_name[PACK_RECEIPT_MEMBER]
    transport_info = by_name[TRANSPORT_MEMBER]
    member = by_name[PACKED_MEMBER]
    for info in (receipt_info, transport_info, member):
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
    assert 0 < receipt_info.file_size <= MAX_MEMBER
    assert 0 < transport_info.file_size <= MAX_MEMBER
    raw = z.read(receipt_info)
    transport_raw = z.read(transport_info)
    assert len(raw) == receipt_info.file_size and len(transport_raw) == transport_info.file_size
    receipt, transport = json.loads(raw), json.loads(transport_raw)
    assert receipt["schema"] == "e8-native-result-packer-v1"
    assert receipt["status"] == "TRANSPORT_PREPARED_PENDING_INTAKE"
    assert receipt["packer_sha256"] == PACKER_SHA
    assert receipt["required_result_intake_sha256"] == RESULT_INTAKE_SHA
    for key in ("proofs_executed", "compilers_executed", "checkers_executed",
                "queries_executed", "intakes_executed", "new_mathematical_credit"):
        assert receipt[key] == 0
    assert receipt["original_gate_manifest_unchanged"] is True
    assert receipt["source_checkout_written"] is False
    assert receipt["source_checkout_refs_written"] is False
    assert receipt["all_current_target_and_failure_evidence_retained"] is True
    assert receipt["transport_artifact"] == {"bytes": len(transport_raw), "sha256": sha(transport_raw)}
    run = "e8-native-scalar-moving622-leftboundary01-" + str(ORIGINAL_RUN)
    assert receipt["native_run_id"] == transport["native_run_id"] == run
    assert receipt["source_commit"] == transport["source_commit"] == SOURCE_COMMIT
    assert receipt["source_tree"] == transport["source_tree"] == SOURCE_TREE
    assert transport["source_plan_sha256"] == SOURCE_PLAN_SHA
    assert receipt["original_master_status"] == transport["master_status"]
    assert receipt["reported_passed_target_order"] == transport["accepted_target_order"]
    assert transport["baseline_pair_count"] == ACCEPTED_PARENT["pairs"]
    assert transport["baseline_source_plan_sha256"] == ACCEPTED_PARENT["source_plan_sha256"]
    assert transport["baseline_intake_receipt_sha256"] == ACCEPTED_PARENT["intake_receipt_sha256"]
    assert transport["baseline_modules_sha256"] == ACCEPTED_PARENT["modules_sha256"]
    size, digest = transport["bytes"], transport["sha256"]
    assert receipt["outer_zip"] == {"bytes": size, "sha256": digest}
    assert type(size) is int and 0 < size == member.file_size <= MAX_EXPANDED
    assert isinstance(digest, str) and len(digest) == 64
    assert all(char in "0123456789abcdef" for char in digest)
    return {"artifact_id": aid, "member": PACKED_MEMBER, "bytes": size,
        "sha256": digest, "compressed_bytes": member.compress_size,
        "original_zip_mode": oct(member.external_attr >> 16),
        "original_crc32": member.CRC,
        "pack_receipt": {"member": PACK_RECEIPT_MEMBER, "bytes": len(raw), "sha256": sha(raw)},
        "original_transport": {"member": TRANSPORT_MEMBER, "bytes": len(transport_raw), "sha256": sha(transport_raw)},
        "original_accepted_input_observed": ACCEPTED_PARENT,
        "original_reported_passed_order": transport["accepted_target_order"],
        "original_master_status": transport["master_status"],
        "representation": "opaque_member_parts" if size > DIRECT_MEMBER_MAX else "original_member_file",
        "direct_publication_threshold": DIRECT_MEMBER_MAX,
        "ordinary_member_cap": MAX_MEMBER, "unchanged_total_expanded_cap": MAX_EXPANDED,
        "inner_archive_expanded": False, "recompression": False,
        "acceptance_revalidation_performed": False}

def main():
    global TOKEN, RECEIPT
    if not __debug__: raise RuntimeError("Python optimization is forbidden")
    assert type(ORIGINAL_RUN) is int and ORIGINAL_RUN > 0
    assert type(ORIGINAL_JOB) is int and ORIGINAL_JOB > 0
    assert isinstance(ORIGINAL_HEAD, str) and len(ORIGINAL_HEAD) == 40
    assert all(c in "0123456789abcdef" for c in ORIGINAL_HEAD)
    assert ORIGINAL_CONCLUSION in ("success", "failure")
    assert PREFIX == "reports/research/EightPrefixCertificateNative/e8-native-scalar-moving622-leftboundary01-" + str(ORIGINAL_RUN)
    assert len(EXPECTED) == 2 and set(EXPECTED_NAMES) == set(EXPECTED)
    assert PACKED_ARTIFACT in EXPECTED and EXPECTED[PACKED_ARTIFACT][2] == "original_output"
    assert sorted(value[2] for value in EXPECTED.values()) == ["original_output", "original_upload_receipt"]
    for aid, value in EXPECTED.items():
        assert type(aid) is int and aid > 0 and len(value) == 3
        size, digest, label = value
        assert type(size) is int and 0 < size <= MAX_EXPANDED
        assert isinstance(digest, str) and len(digest) == 64
        assert all(c in "0123456789abcdef" for c in digest)
        stem = "e8-hosted-left-boundary01" + ("-receipt" if label == "original_upload_receipt" else "")
        assert EXPECTED_NAMES[aid] == stem + "-" + str(ORIGINAL_RUN) + "-1"
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-left-boundary-native01-preserved-parts-recovery01"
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
            try: text = data.decode("utf-8")
            except UnicodeDecodeError: text = None
            if origin.get("opaque_original_zip") or origin.get("original_member_part"): text = None
            if text is not None and len(data) <= 800000:
                entry["content"] = text; pending_bytes += len(data)
            else:
                if oid not in blob_cache:
                    blob_cache[oid] = upload_blob(data, path)
                entry["sha"] = blob_cache[oid]
            pending.append(entry); STATE["files"].append(row)
            if pending_bytes >= 1000000 or len(pending) >= 150: flush()
        def add_large_original_member(z, info, aid, binding):
            assert aid in EXPECTED and DIRECT_MEMBER_MAX < info.file_size
            if binding is None:
                assert info.file_size <= MAX_MEMBER
            else:
                assert aid == PACKED_ARTIFACT and info.filename == PACKED_MEMBER
                assert binding["member"] == info.filename and binding["bytes"] == info.file_size
                assert info.file_size <= MAX_EXPANDED
            digest = hashlib.sha256()
            object_digest = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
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
                    path = prefix + "/part-" + str(len(pieces)).zfill(3) + ".bin"
                    add(path, piece, {"artifact_id": aid, "zip_member": info.filename,
                        "offset": offset, "opaque_original_member": True, "original_member_part": True})
                    pieces.append({"path": path, "offset": offset, "bytes": len(piece),
                        "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
                    offset += len(piece)
                assert stream.read(1) == b""
            assert offset == info.file_size
            if binding is not None:
                assert digest.hexdigest() == binding["sha256"]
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
            return manifest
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
                packed = inspect_packed_member(z, aid, infos)
                inspection = {"artifact_id": aid, "archive_bytes": EXPECTED[aid][0],
                    "archive_sha256": EXPECTED[aid][1], "member_count": len(infos),
                    "expanded_bytes": sum(i.file_size for i in infos),
                    "packed_member": packed,
                    "members": [{"name": i.filename, "bytes": i.file_size,
                        "compressed_bytes": i.compress_size, "crc32": i.CRC,
                        "original_zip_mode": oct(i.external_attr >> 16),
                        "directory": i.is_dir(),
                        "planned_representation": "directory_metadata" if i.is_dir() else
                            ("opaque_member_parts" if i.file_size > DIRECT_MEMBER_MAX else "original_member_file")} for i in infos],
                    "no_inner_archive_expansion": True, "no_recompression": True}
                assert inspection == next(item for item in PRIOR_STATE["archive_inspections"] if item["artifact_id"] == aid)
                STATE.setdefault("archive_inspections", []).append(inspection); save()
                add(PREFIX + "/archive_inspections/" + str(aid) + ".json",
                    (json.dumps(inspection, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_original_archive_directory_observation": True})
                flush()
                names = set()
                original_members = []
                for info in infos:
                    name = info.filename; rel = PurePosixPath(name)
                    assert name not in names and "\\" not in name and "\0" not in name
                    assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts
                    assert rel.parts and rel.as_posix() == name.rstrip("/")
                    names.add(name)
                    kind = stat.S_IFMT(info.external_attr >> 16)
                    assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1
                    if info.is_dir():
                        original_members.append({"original_member": name, "original_zip_mode": oct(info.external_attr >> 16),
                            "bytes": info.file_size, "compressed_bytes": info.compress_size, "crc32": info.CRC,
                            "representation": "directory_metadata", "logical_whole_member_published": False})
                        continue
                    assert kind != stat.S_IFDIR and 0 <= info.file_size
                    binding = packed if aid == PACKED_ARTIFACT and name == PACKED_MEMBER else None
                    if info.file_size > DIRECT_MEMBER_MAX:
                        member_manifest = add_large_original_member(z, info, aid, binding)
                        original_members.append({"original_member": name,
                            "original_member_path": member_manifest["original_member_path"],
                            "bytes": info.file_size, "compressed_bytes": info.compress_size, "crc32": info.CRC,
                            "original_zip_mode": oct(info.external_attr >> 16),
                            "sha256": member_manifest["original_member_sha256"],
                            "git_blob_sha": member_manifest["original_member_git_blob_sha"],
                            "representation": "opaque_member_parts", "logical_whole_member_published": False,
                            "parts_manifest_path": PREFIX + "/original_member_parts/" + str(aid) + "/" + name + "/PARTS.json"})
                        continue
                    assert info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    if binding is not None:
                        assert sha(raw) == binding["sha256"]
                    logical_path = PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix()
                    add(logical_path, raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
                    original_members.append({"original_member": name, "original_member_path": logical_path,
                        "bytes": len(raw), "compressed_bytes": info.compress_size, "crc32": info.CRC,
                        "original_zip_mode": oct(info.external_attr >> 16),
                        "sha256": sha(raw), "git_blob_sha": git_blob(raw),
                        "representation": "original_member_file", "logical_whole_member_published": True})
                assert len(original_members) == len(infos)
                member_inventory = {"schema": "e8-complete-original-artifact-member-inventory-v1",
                    "artifact_id": aid, "archive_bytes": EXPECTED[aid][0], "archive_sha256": EXPECTED[aid][1],
                    "member_count": len(infos), "members": original_members,
                    "all_original_bytes_preserved": True, "no_recompression": True,
                    "no_acceptance_or_intake_revalidation": True}
                add(PREFIX + "/original_member_inventories/" + str(aid) + ".json",
                    (json.dumps(member_inventory, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_complete_original_member_inventory": True})
                STATE.setdefault("original_member_inventories", []).append(member_inventory)
                save()
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        assert set(STATE["rooted_files_reused"]) == set(ROOTED_FILES)
        assert len(STATE["rooted_files_reused"]) == 32
        assert len(STATE["retained_part_reads"]) == 27
        assert len(STATE["files"]) == 1985
        assert len(STATE["large_original_members"]) == 7
        assert sum(len(item["parts"]) for item in STATE["large_original_members"]) == 32
        assert len(STATE["original_member_inventories"]) == 2
        STATE["original_zip_member_count"] = sum(item["member_count"] for item in STATE["archive_inspections"])
        assert STATE["original_zip_member_count"] == 1920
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
