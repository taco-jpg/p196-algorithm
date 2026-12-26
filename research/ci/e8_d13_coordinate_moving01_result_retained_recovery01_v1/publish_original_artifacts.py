#!/usr/bin/env python3
"""Recover exact original D13 joint native-result custody from retained Git ZIP parts only."""
from pathlib import PurePosixPath, Path
import base64, hashlib, http.client, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-d13-coordinate-moving01-result-retained-recovery01"
WORKFLOW = ".github/workflows/research-e8-d13-coordinate-moving01-result-retained-recovery01.yml"
# Actual terminal observations are required before deployment. None is intentional.
ORIGINAL_RUN = 51878233668
ORIGINAL_JOB = 160391199848
ORIGINAL_HEAD = "00c3d18b6249e5d5156f219171017cdac3f29ac5"
ORIGINAL_CONCLUSION = "success"
ORIGINAL_BRANCH = "research/e8-hosted-d13-coordinate-moving01"
ORIGINAL_WORKFLOW = ".github/workflows/research-e8-hosted-d13-coordinate-moving01.yml"
EXPECTED = {
    17884157663: (106317695, "19256aebb8d1eaf58da562b8357fad1d71e49515fcf84e7d0b7c03f6183f9dfa", "original_output"),
    17883988059: (359, "e1706df6451765274bd88f2e68b675aab081c9cbdd5522e7922b3374413c853c", "original_upload_receipt"),
}
EXPECTED_NAMES = {
    17884157663: "e8-hosted-d13-coordinate-moving01-51878233668-1",
    17883988059: "e8-hosted-d13-coordinate-moving01-receipt-51878233668-1",
}
PREFIX = "reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-d13coordinatemoving01-51878233668"
PART = 4 * 1024**2
DIRECT_MEMBER_MAX = PART
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17884157663
PACKED_MEMBER = "result_packet/native_result.zip"
PACK_RECEIPT_MEMBER = "result_packet/PACKER_RECEIPT.json"
TRANSPORT_MEMBER = "result_packet/transport_artifact.json"
PACKER_SHA = "1692b8829c2d97613dd166ed6b2535b60b2e14eff68863d93b6cd6939813f7ca"
RESULT_INTAKE_SHA = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
SOURCE_PLAN_SHA = "4bb09421b6da038e47ef9a34cca33a571568b4590ca05b740a8cb4b6e862c485"
SOURCE_COMMIT = "6b5ab08c040daeacce96b157ce2552490eb336e9"
SOURCE_TREE = "8657d617a8cf59d1c467017deef24addfa8a64e5"
ACCEPTED_PARENT = {
    "pairs": 616,
    "source_plan_sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
    "intake_receipt_sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
    "modules_sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a",
}
INPUT_PINS = {
    "RECOVERY_INPUTS.json": {
        "git_blob": "77c142e86256d70e8ea61785227d1781db6bfd0d",
        "sha256": "6b3c48d3c7121a28ea6ffe28d3339aa599fb16256e402e39601df5e7f5253212",
        "bytes": 635761
    },
    "FAILURE_RECEIPT.json": {
        "git_blob": "8f7b1984c6977c822b3ec2b734fe61582ad04696",
        "sha256": "e7a8ccb7b8eef4e25a112f1c32cd463cb2d55d4e7d3dcdf97d88c7fd6aeb6497",
        "bytes": 1331686
    },
    "ARCHIVE_17883988059_PARTS.json": {
        "git_blob": "4aedede265d77622081fb8ec924b1bb6a52b8e9f",
        "sha256": "b6e265492dee983609e1c41e6317de7cec7e1ed1d105e6007c6cf5b32d835cc7",
        "bytes": 556
    },
    "ARCHIVE_17884157663_PARTS.json": {
        "git_blob": "c1b334b34f5f191e04747b7121aa32754d773e5b",
        "sha256": "6d3fe30d8169b7f9db7e96dd44c86b0e469ea1dda6f1f94a65d00e4b4182d420",
        "bytes": 10041
    }
}
PARTIAL_TREE = "4f7facb1d026fb551d3dd804cd2f3038691fbca2"
PRESERVED_REPORTS_TREE = "247d74f0036c75df1c8e6fa31ad7979dfc903fbc"
FAILED_COLLECTOR_HEAD = "8931ff4a0a7d714ced0b85860d4d3c60615be6cf"
FAILED_COLLECTOR_RUN = 51879810573
FAILED_COLLECTOR_JOB = 160396289191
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
    idempotent_git = (method == "POST" and path in ("/git/blobs", "/git/trees")) or (
        method == "GET" and path.startswith(("/git/blobs/", "/git/trees/")))
    attempts = 3 if idempotent_git else 1
    for attempt in range(1, attempts + 1):
        try:
            with opener.open(req, timeout=45) as r:
                assert r.status in (200, 201)
                data = r.read(8 * 1024**2 + 1)
                assert len(data) <= 8 * 1024**2
                return json.loads(data)
        except http.client.RemoteDisconnected:
            STATE.setdefault("git_remote_disconnects", []).append({
                "method": method, "path": path, "attempt": attempt,
                "maximum_attempts": attempts,
                "body_sha256": None if raw is None else sha(raw),
                "retry": idempotent_git and attempt < attempts})
            save()
            if not idempotent_git or attempt == attempts:
                raise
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
    assert RECOVERY["schema"] == "e8-d13-joint-failed-collector-retained-metadata-v1"
    assert RECOVERY["partial_tree"] == PARTIAL_TREE and RECOVERY["prefix"] == PREFIX
    assert RECOVERY["prefix_subtree"] == "7ca473679e7579c2d2e5bd59fe3c2e28581f56ab"
    assert RECOVERY["failure"] == INPUT_PINS["FAILURE_RECEIPT.json"]
    failed = RECOVERY["failed_collector"]
    assert failed["head"] == FAILED_COLLECTOR_HEAD and failed["run"] == FAILED_COLLECTOR_RUN
    assert failed["job"] == FAILED_COLLECTOR_JOB
    assert failed["tree"] == "a1ead12515bb4a113226c1e5948ad52b231c4968"
    assert failed["source"] == {
        "git_blob": "85675318358c4c142d593487b8304de2afce3fba",
        "sha256": "5b27f26ec243143672722518097f32d6353d54470a80cbb85cd47283da175906",
        "bytes": 26768}
    assert FAILURE["status"] == "FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"
    assert FAILURE["error_type"] == "RemoteDisconnected"
    assert FAILURE["publisher_commit"] == FAILED_COLLECTOR_HEAD
    assert FAILURE["publisher_run"] == FAILED_COLLECTOR_RUN
    assert FAILURE["publisher_source_sha256"] == failed["source"]["sha256"]
    assert FAILURE["base_tree"] == failed["tree"] and FAILURE["current_tree"] == PARTIAL_TREE
    assert FAILURE["original_run"] == ORIGINAL_RUN and FAILURE["original_job"] == ORIGINAL_JOB
    assert FAILURE["original_head"] == ORIGINAL_HEAD and FAILURE["original_attempt"] == 1
    assert FAILURE["proof_calls"] == FAILURE["intake_calls"] == FAILURE["source_helper_calls"] == 0
    assert FAILURE["commit_writes"] == FAILURE["ref_writes"] == 0
    original = FAILURE["original_run_metadata"]
    assert original == RECOVERY["original_run_metadata"]
    assert original["id"] == ORIGINAL_RUN and original["head_sha"] == ORIGINAL_HEAD
    assert original["run_attempt"] == 1 and original["status"] == "completed"
    assert original["conclusion"] == ORIGINAL_CONCLUSION
    assert original["head_branch"] == ORIGINAL_BRANCH and original["path"] == ORIGINAL_WORKFLOW
    jobs = RECOVERY["original_jobs_metadata"]["jobs"]
    assert len(jobs) == 1 and jobs[0]["id"] == ORIGINAL_JOB
    assert jobs[0]["run_id"] == ORIGINAL_RUN and jobs[0]["status"] == "completed"
    assert jobs[0]["conclusion"] == ORIGINAL_CONCLUSION
    records = {row["path"]: row for row in FAILURE["files"]}
    retained = {row["path"]: row for row in RECOVERY["retained_prefix_entries"]}
    assert len(records) == len(FAILURE["files"]) == RECOVERY["receipt_prepared_count"] == 848
    assert len(retained) == len(RECOVERY["retained_prefix_entries"]) == RECOVERY["retained_file_count"] == 786
    assert len(set(records) - set(retained)) == RECOVERY["unflushed_prepared_count"] == 62
    for path, row in retained.items():
        assert path.startswith(PREFIX + "/") and row["mode"] == "100644"
        prior = records[path]
        assert all(row[key] == prior[key] for key in ("path", "bytes", "sha256", "git_blob_sha", "origin"))
    completed = [row for row in FAILURE["uploads"] if row["status"] == "UPLOADED_EXACT"]
    started = [row for row in FAILURE["uploads"] if row["status"] == "STARTED"]
    assert len(completed) == 212 and len(started) == 1 and len(FAILURE["uploads"]) == 213
    assert FAILURE["uploads"][-1] == started[0]
    assert started[0]["expected_git_blob"] == "b8239197ecb4b92bd6208c638294496cffb00fea"
    assert "git_blob_sha" not in started[0] and started[0]["label"] not in records
    for row in completed:
        assert row["expected_git_blob"] == row["git_blob_sha"]
        assert all(row[key] == records[row["label"]][key] for key in ("bytes", "sha256", "git_blob_sha"))
    assert len({row["git_blob_sha"] for row in completed}) == 212
    assert started[0]["expected_git_blob"] not in {row["git_blob_sha"] for row in completed}
    assert {item["artifact_id"] for item in RECOVERY["archives"]} == set(EXPECTED)
    assert len(RECOVERY["archives"]) == 2 and RECOVERY["all27_parts_in_partial_tree"] is True
    assert RECOVERY["opaque_bodies_reacquired"] == RECOVERY["original_API_reacquired"] == 0
    for item in RECOVERY["archives"]:
        aid = item["artifact_id"]
        filename = "ARCHIVE_" + str(aid) + "_PARTS.json"
        manifest = loaded[filename]
        assert item["pin"] == INPUT_PINS[filename] and item["manifest"] == manifest
        expected = EXPECTED[aid]
        assert manifest["artifact_id"] == aid and manifest["recompression"] is False
        assert manifest["archive_bytes"] == expected[0] and manifest["archive_sha256"] == expected[1]
        assert len(manifest["parts"]) == (expected[0] + PART - 1) // PART
        manifest_path = PREFIX + "/original_archives/" + str(aid) + "/PARTS.json"
        assert retained[manifest_path]["git_blob_sha"] == item["pin"]["git_blob"]
        assert retained[manifest_path]["sha256"] == item["pin"]["sha256"]
        assert retained[manifest_path]["bytes"] == item["pin"]["bytes"]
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
    assert len(RETAINED_BLOB_IDS) == 27
    inspections = {item["artifact_id"]: item for item in FAILURE["archive_inspections"]}
    assert len(inspections) == len(FAILURE["archive_inspections"]) == 2
    assert inspections[PACKED_ARTIFACT]["member_count"] == 1907
    assert inspections[PACKED_ARTIFACT]["expanded_bytes"] == 272128587 <= MAX_EXPANDED
    assert inspections[17883988059]["member_count"] == 1
    assert inspections[17883988059]["expanded_bytes"] == 341 <= MAX_EXPANDED
    assert all(member["bytes"] <= MAX_MEMBER or member["name"] == PACKED_MEMBER
        for inspection in inspections.values() for member in inspection["members"])
    STATE.update(original_archive_downloads=0, original_producer_api_calls=0,
        retained_git_blob_reads=[], reused_retained_file_count=0,
        recovery={"failed_collector": failed,
            "failure_receipt": INPUT_PINS["FAILURE_RECEIPT.json"],
            "retained_metadata": INPUT_PINS["RECOVERY_INPUTS.json"],
            "partial_tree": PARTIAL_TREE, "retained_zip_only": True,
            "ordinary_member_cap": MAX_MEMBER, "total_expanded_cap": MAX_EXPANDED,
            "direct_publication_threshold": DIRECT_MEMBER_MAX,
            "prepared_rows": 848, "retained_rows": 786, "unflushed_prepared_rows": 62,
            "completed_upload_cache_entries": 212, "excluded_started_uploads": started,
            "git_remote_disconnected_maximum_attempts": 3,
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
    run = "e8-native-depth4-partition-d13coordinatemoving01-" + str(ORIGINAL_RUN)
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
    assert PREFIX == "reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-d13coordinatemoving01-" + str(ORIGINAL_RUN)
    assert len(EXPECTED) == 2 and set(EXPECTED_NAMES) == set(EXPECTED)
    assert PACKED_ARTIFACT in EXPECTED and EXPECTED[PACKED_ARTIFACT][2] == "original_output"
    assert sorted(value[2] for value in EXPECTED.values()) == ["original_output", "original_upload_receipt"]
    for aid, value in EXPECTED.items():
        assert type(aid) is int and aid > 0 and len(value) == 3
        size, digest, label = value
        assert type(size) is int and 0 < size <= MAX_EXPANDED
        assert isinstance(digest, str) and len(digest) == 64
        assert all(c in "0123456789abcdef" for c in digest)
        stem = "e8-hosted-d13-coordinate-moving01" + ("-receipt" if label == "original_upload_receipt" else "")
        assert EXPECTED_NAMES[aid] == stem + "-" + str(ORIGINAL_RUN) + "-1"
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-d13-coordinate-moving01-result-retained-recovery01"
    assert not out.exists()
    out.mkdir(mode=0o700)
    RECEIPT = out / "PUBLICATION_RECEIPT.json"
    STATE["publisher_source_sha256"] = sha(Path(__file__).read_bytes())
    STATE["publisher_commit"] = os.environ["GITHUB_SHA"]
    STATE["publisher_run"] = int(os.environ["GITHUB_RUN_ID"])
    assert STATE["publisher_run"] not in (ORIGINAL_RUN, FAILED_COLLECTOR_RUN)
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
        STATE["allowed_metadata_gets"] = [
            "/actions/runs/" + str(STATE["publisher_run"]),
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
        original = RECOVERY["original_run_metadata"]
        jobs = RECOVERY["original_jobs_metadata"]
        assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1
        assert original["status"] == "completed" and original["conclusion"] == ORIGINAL_CONCLUSION
        assert original["head_branch"] == ORIGINAL_BRANCH and original["path"] == ORIGINAL_WORKFLOW
        assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["conclusion"] == ORIGINAL_CONCLUSION
        source = request("/git/commits/" + STATE["publisher_commit"])
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["current_tree"] = tree
        STATE["allowed_metadata_gets"].append("/git/trees/" + tree)
        root_tree = request("/git/trees/" + tree)
        assert root_tree["sha"] == tree and not root_tree.get("truncated")
        reports = [entry for entry in root_tree["tree"] if entry["path"] == "reports"]
        assert len(reports) == 1 and reports[0]["type"] == "tree"
        assert reports[0]["sha"] == PRESERVED_REPORTS_TREE
        STATE["recovery"]["preserved_reports_subtree_verified"] = reports[0]["sha"]
        STATE["original_run_metadata"] = {k: original[k] for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "status", "conclusion")}
        STATE["original_jobs_metadata"] = jobs
        pending = []
        pending_bytes = 0
        blob_cache = {x["expected_git_blob"]: x["git_blob_sha"] for x in FAILURE["uploads"]
                      if x["status"] == "UPLOADED_EXACT"}
        assert len(blob_cache) == 212 and all(key == value for key, value in blob_cache.items())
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
                assert row == original_files[path]
            if path in retained_files:
                assert all(row[key] == retained_files[path][key]
                    for key in ("path", "bytes", "sha256", "git_blob_sha", "origin"))
                assert retained_files[path]["mode"] == "100644"
                STATE["files"].append(row)
                STATE["reused_retained_file_count"] += 1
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
                        "directory": i.is_dir(),
                        "planned_representation": "directory_metadata" if i.is_dir() else
                            ("opaque_member_parts" if i.file_size > DIRECT_MEMBER_MAX else "original_member_file")} for i in infos],
                    "no_inner_archive_expansion": True, "no_recompression": True}
                assert [x for x in FAILURE["archive_inspections"] if x["artifact_id"] == aid] == [inspection]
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
                    "artifact_id": aid, "archive_bytes": len(data), "archive_sha256": sha(data),
                    "member_count": len(infos), "members": original_members,
                    "all_original_bytes_preserved": True, "no_recompression": True,
                    "no_acceptance_or_intake_revalidation": True}
                add(PREFIX + "/original_member_inventories/" + str(aid) + ".json",
                    (json.dumps(member_inventory, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_complete_original_member_inventory": True})
                prior_inventory = [x for x in FAILURE["original_member_inventories"] if x["artifact_id"] == aid]
                assert not prior_inventory or prior_inventory == [member_inventory]
                STATE.setdefault("original_member_inventories", []).append(member_inventory)
                save()
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        assert set(original_files).issubset(seen_paths)
        assert STATE["reused_retained_file_count"] == len(retained_files) == 786
        assert len(STATE["retained_git_blob_reads"]) == 27
        assert all(row["status"] == "EXACT_RETAINED_GIT_BYTES" for row in STATE["retained_git_blob_reads"])
        assert len(STATE["large_original_members"]) == 7
        expected_large = {(inspection["artifact_id"], member["name"])
            for inspection in FAILURE["archive_inspections"] for member in inspection["members"]
            if not member["directory"] and member["bytes"] > DIRECT_MEMBER_MAX}
        assert {(member["artifact_id"], member["original_member"])
            for member in STATE["large_original_members"]} == expected_large
        assert sum(len(member["parts"]) for member in STATE["large_original_members"]) == 32
        assert len(STATE["files"]) == len(seen_paths) == 1973
        assert len(STATE["original_member_inventories"]) == 2
        assert FAILURE["uploads"][-1]["label"] in seen_paths
        STATE["recovery"]["all_original_file_records_verified"] = len(original_files)
        STATE["recovery"]["all_unflushed_prepared_rows_verified"] = 62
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
