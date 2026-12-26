#!/usr/bin/env python3
"""Preserve the first D4 Source028096 split32 original artifact pair after the pinned metadata-only failure and successful diagnostic."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-d4-source028096-split32-result-original-collector02"
WORKFLOW = ".github/workflows/research-e8-d4-source028096-split32-result-original-collector02.yml"
# Actual terminal observations are required before deployment. None is intentional.
ORIGINAL_RUN = 51885075162
ORIGINAL_JOB = 160413237634
ORIGINAL_HEAD = "0a7beebd15b874555d4cc0f6954bad4c1d635c97"
ORIGINAL_CONCLUSION = "success"
ORIGINAL_BRANCH = "research/e8-hosted-d4-source028096-split32-01"
ORIGINAL_WORKFLOW = ".github/workflows/research-e8-hosted-d4-source028096-split32-01.yml"
EXPECTED = {
    17886753461: (123992871, "97918a5db5d835d2fd0e1fa26b0769e7e46e21f3c1a02e514bacca4f0b3aeca9", "original_output"),
    17887825469: (361, "621fb97222b387238edfbfd4883d5ec5da1f11e6ccef736d84297faf1ae984a4", "original_upload_receipt"),
}
EXPECTED_NAMES = {
    17886753461: "e8-hosted-d4-source028096-split32-01-51885075162-1",
    17887825469: "e8-hosted-d4-source028096-split32-01-receipt-51885075162-1",
}
PREFIX = "reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-d4source028096split32_01-51885075162"
PART = 4 * 1024**2
DIRECT_MEMBER_MAX = PART
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17886753461
PACKED_MEMBER = "result_packet/native_result.zip"
PACK_RECEIPT_MEMBER = "result_packet/PACKER_RECEIPT.json"
TRANSPORT_MEMBER = "result_packet/transport_artifact.json"
PACKER_SHA = "1692b8829c2d97613dd166ed6b2535b60b2e14eff68863d93b6cd6939813f7ca"
RESULT_INTAKE_SHA = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
SOURCE_PLAN_SHA = "420939b30ec226a87d4536c6580a30df87911235cda1ddd1b7f11275e014c139"
SOURCE_COMMIT = "bbb6379fbc8c3aa47f7e98890736d0814fc0acba"
SOURCE_TREE = "1c642445f18e4a59bbef006eb2a316c84e8f02f9"
ACCEPTED_PARENT = {
    "pairs": 646,
    "source_plan_sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad",
    "intake_receipt_sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
    "modules_sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
}
METADATA_REQUEST_LIMIT = 5
HISTORY_BINDINGS = {
    "ROOT_COLLECTOR01_FAILURE.json": (4301, "fbce91f413547d60afc9a10708ae17b66d5acd0c91085e8da419da954cf67cf7", "b390c34ad80ca18692ef2ec165dc543debad09dc"),
    "COLLECTOR01_FAILURE_RECEIPT.json": (631, "9c482768419f377d46f0af8132475d29f481c3ed2c0b0c140a9a37c9f934d37a", "be9692f399481caa818cc83956996e547a344fcf"),
    "ROOT_METADATA_DIAGNOSTIC.json": (6551, "a5e7ae6920ddbf9e98e71f51c0cf237371583ea949f76503802a00756b8c5b6e", "89ffd0488f3572e97fa92d6c97ed0f2bb7232978"),
}
TOKEN = None
RECEIPT = None
STATE = {"status": "STARTED", "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
         "original_head": ORIGINAL_HEAD, "original_attempt": 1,
         "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
         "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
         "artifacts": [], "metadata_only": True, "metadata_requests": []}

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
    observation = None
    if method == "GET":
        fixed_metadata = (
            "/actions/runs/" + str(STATE["publisher_run"]),
            "/actions/runs/" + str(ORIGINAL_RUN),
            "/actions/runs/" + str(ORIGINAL_RUN) + "/jobs",
            "/git/commits/" + STATE["publisher_commit"],
        )
        workflow_prefix = "/actions/workflows/"
        workflow_suffix = "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100"
        workflow_id = (path[len(workflow_prefix):-len(workflow_suffix)]
            if path.startswith(workflow_prefix) and path.endswith(workflow_suffix) else "")
        if path in fixed_metadata or (workflow_id.isdecimal() and len(workflow_id) <= 20):
            assert len(path) <= 512 and len(STATE["metadata_requests"]) < METADATA_REQUEST_LIMIT
            observation = {"method": method, "path": path, "status": "REQUEST_STARTED"}
            STATE["metadata_requests"].append(observation)
            save()
    raw = None if body is None else json.dumps(body, separators=(",", ":")).encode()
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        data=raw, method=method, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "User-Agent": "e8-exact-foundation-artifact-publication",
        "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(req, timeout=45) as r:
            if observation is not None:
                observation["status"] = int(r.status)
                save()
            assert r.status in (200, 201)
            data = r.read(8 * 1024**2 + 1)
            assert len(data) <= 8 * 1024**2
            return json.loads(data)
    except urllib.error.HTTPError as err:
        if observation is not None:
            observation["status"] = int(err.code)
            save()
        if redirect and err.code == 302:
            url = err.headers["Location"]
            p = urllib.parse.urlsplit(url)
            assert p.scheme == "https" and p.hostname and not p.username and not p.password
            return url
        STATE["failed_api_request"] = {"method": method, "path": path, "status": int(err.code)}
        save()
        raise RuntimeError("GitHub API returned status " + str(err.code)) from None
    except BaseException as err:
        if observation is not None:
            if observation["status"] == "REQUEST_STARTED":
                observation["status"] = "NO_HTTP_STATUS"
            observation["error_type"] = type(err).__name__
            save()
        raise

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
    assert a["name"] == EXPECTED_NAMES[aid]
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
    run = "e8-native-depth4-partition-d4source028096split32_01-" + str(ORIGINAL_RUN)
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
    assert PREFIX == "reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-d4source028096split32_01-" + str(ORIGINAL_RUN)
    assert len(EXPECTED) == 2 and set(EXPECTED_NAMES) == set(EXPECTED)
    assert PACKED_ARTIFACT in EXPECTED and EXPECTED[PACKED_ARTIFACT][2] == "original_output"
    assert sorted(value[2] for value in EXPECTED.values()) == ["original_output", "original_upload_receipt"]
    for aid, value in EXPECTED.items():
        assert type(aid) is int and aid > 0 and len(value) == 3
        size, digest, label = value
        assert type(size) is int and 0 < size <= MAX_EXPANDED
        assert isinstance(digest, str) and len(digest) == 64
        assert all(c in "0123456789abcdef" for c in digest)
        stem = "e8-hosted-d4-source028096-split32-01" + ("-receipt" if label == "original_upload_receipt" else "")
        assert EXPECTED_NAMES[aid] == stem + "-" + str(ORIGINAL_RUN) + "-1"
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-d4-source028096-split32-result-original-publication02"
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
        history = {}
        for filename, (expected_bytes, expected_sha, expected_blob) in HISTORY_BINDINGS.items():
            history_path = Path(__file__).with_name(filename)
            assert history_path.is_file() and not history_path.is_symlink()
            assert history_path.stat().st_size == expected_bytes
            history_raw = history_path.read_bytes()
            assert len(history_raw) == expected_bytes
            assert sha(history_raw) == expected_sha and git_blob(history_raw) == expected_blob
            history[filename] = json.loads(history_raw)
        failed_root = history["ROOT_COLLECTOR01_FAILURE.json"]
        failed = history["COLLECTOR01_FAILURE_RECEIPT.json"]
        diagnostic = history["ROOT_METADATA_DIAGNOSTIC.json"]
        assert failed_root["failure"] == failed
        assert failed_root["status"] == "FAILED_DURING_METADATA_BEFORE_ARCHIVE_ACQUISITION"
        assert failed_root["collector"]["head"] == failed["publisher_commit"] == "0f2eb0dc882208f7ed7e0a2153ac9201b8d8142e"
        assert failed_root["collector"]["run"] == failed["publisher_run"] == 51887169257
        assert failed_root["collector"]["job"] == 160419930507
        assert failed["status"] == "FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"
        assert failed["original_head"] == ORIGINAL_HEAD
        assert failed["original_run"] == ORIGINAL_RUN and failed["original_job"] == ORIGINAL_JOB
        for key in ("artifacts", "files", "trees", "uploads"):
            assert failed[key] == []
        assert not any(key in failed for key in ("base_tree", "current_tree", "output_tree"))
        for key in ("proof_calls", "intake_calls", "source_helper_calls", "commit_writes", "ref_writes"):
            assert failed[key] == 0
        flow = failed_root["source_control_flow_review"]
        assert flow["original_archive_download_reached"] is False
        assert flow["original_archive_zip_requests"] == flow["original_archive_body_reads"] == 0
        assert diagnostic["status"] == "PASS_EIGHT_FIXED_METADATA_ROUTES_NO_ORIGINAL_ARTIFACT_ACQUISITION"
        assert diagnostic["execution"]["head"] == "5c23603f86d29690efa90c876f13f93765a3cc53"
        assert diagnostic["execution"]["run"] == 51890387397 and diagnostic["execution"]["job"] == 160430200779
        assert diagnostic["execution"]["conclusion"] == "success"
        assert diagnostic["scope"]["requests"] == diagnostic["scope"]["HTTP_200"] == 8
        assert diagnostic["scope"]["method"] == "GET"
        for key in ("request_retries", "redirects", "original_artifact_requests", "original_log_requests",
                    "blob_or_tree_body_requests", "proof_or_compiler_or_intake_calls"):
            assert diagnostic["scope"][key] == 0
        assert diagnostic["historical_failure"]["collector"] == failed["publisher_commit"]
        assert diagnostic["historical_failure"]["original_archives_not_reached"] is True
        assert diagnostic["historical_failure"]["exact_historical_HTTP_path_status"] == "UNKNOWN_NOT_INFERRED_FROM_LATER_SUCCESS"
        assert diagnostic["D4_native"]["head"] == ORIGINAL_HEAD
        assert diagnostic["D4_native"]["run"] == ORIGINAL_RUN and diagnostic["D4_native"]["job"] == ORIGINAL_JOB
        assert diagnostic["D4_native"]["targets"] == diagnostic["D4_native"]["endpoints"] == 5
        STATE["prior_metadata_authorities"] = {
            filename: {"bytes": size, "sha256": digest, "git_blob": oid}
            for filename, (size, digest, oid) in HISTORY_BINDINGS.items()}
        STATE["first_original_archive_acquisition"] = True
        save()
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
        assert original["status"] == "completed" and original["conclusion"] == ORIGINAL_CONCLUSION
        assert original["head_branch"] == ORIGINAL_BRANCH
        assert original["path"] == ORIGINAL_WORKFLOW
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["conclusion"] == ORIGINAL_CONCLUSION
        source = request("/git/commits/" + STATE["publisher_commit"])
        assert len(STATE["metadata_requests"]) == METADATA_REQUEST_LIMIT
        assert all(item["method"] == "GET" and item["status"] == 200 for item in STATE["metadata_requests"])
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
                        "directory": i.is_dir(),
                        "planned_representation": "directory_metadata" if i.is_dir() else
                            ("opaque_member_parts" if i.file_size > DIRECT_MEMBER_MAX else "original_member_file")} for i in infos],
                    "no_inner_archive_expansion": True, "no_recompression": True}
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
                STATE.setdefault("original_member_inventories", []).append(member_inventory)
                save()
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
