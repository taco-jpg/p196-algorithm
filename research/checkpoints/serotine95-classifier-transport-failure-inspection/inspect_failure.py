#!/usr/bin/env python3
"""Read only the fixed classifier transport-failure artifact. No original proof archive access."""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, re, stat, subprocess, sys, time
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-classifier-failure-inspection-20261224"
PACKET = "research/checkpoints/serotine95-classifier-transport-failure-inspection"
WORKFLOW = ".github/workflows/research-serotine95-classifier-failure-inspection.yml"
TEMPLATE = PACKET + "/research-serotine95-classifier-failure-inspection.yml.txt"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
API = "https://api.github.com/repos/" + REPO
FAILURE_ARTIFACT = {
    "id": 17859651595, "bytes": 11085,
    "sha256": "14643bfaf4079bd779e908bc2125c28cac2f1aa77ff7724346085757fee519f8",
    "run_id": 51814156524, "job_id": 160185799273,
    "head": "7be34f1e68232a7fb31fd690fa43871c78a741a6",
}
ORIGINAL_IDENTITY = {
    "run_id": 51800149642, "run_attempt": 1, "job_id": 160141239906,
    "head_sha": "738ac8f704dc5c5f45a91f923ffa65089fc9e73d", "conclusion": "failure",
    "artifact_id": 17855270025, "artifact_bytes": 38850129,
    "artifact_sha256": "36b623324f37cef4a7f536b7e09a8e0b9e1802b8b2101cf14b610090bfeeea99",
    "metadata_checkpoint": "84f0bb76a236987ea133a2d2f3dcc5718c83bb87",
}
CARRIER_PREFIX = "research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51800149642-1/original-byte-carrier"
STAGES = {
    "preflight", "original-metadata", "download-original-once", "preserve-original-archive",
    "verify-and-preserve-original-members", "preserve-transport-provenance",
    "create-and-verify-immutable-carrier", "expected-head-nonforce-publication",
}
MAX_API = 65536
MAX_MEMBER = 2 * 1024**2
MAX_TOTAL = 4 * 1024**2
BUDGET = 120
STARTED = time.monotonic()
GIT_DIAGNOSTICS = []

class Stop(Exception):
    pass

def need(condition, code):
    if not condition:
        raise Stop(code)

def remaining():
    value = BUDGET - (time.monotonic() - STARTED)
    need(value > 0, "INSPECTION_BUDGET_EXHAUSTED")
    return max(1, min(20, value))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def hex_id(value, length):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is not None

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode("utf-8")

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def parse_json(data):
    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=unique_object)
    except (UnicodeError, ValueError):
        raise Stop("INVALID_JSON") from None

def relative(value):
    need(isinstance(value, str) and value and "\\" not in value and "\0" not in value, "UNSAFE_PATH")
    path = PurePosixPath(value)
    need(not path.is_absolute() and all(part not in ("", ".", "..") for part in value.split("/")), "UNSAFE_PATH")
    return path

def git(*args):
    need(args and args[0] in ("rev-parse", "rev-list", "show", "diff", "merge-base"), "GIT_MUTATION_FORBIDDEN")
    workspace = os.environ.get("GITHUB_WORKSPACE", "")
    need(workspace and Path(workspace).resolve() == ROOT, "GIT_WORKSPACE_ROOT_MISMATCH")
    env = {key: os.environ[key] for key in ("PATH", "LANG", "LC_ALL") if key in os.environ}
    env.update({"GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull,
        "GIT_TRACE": "0", "GIT_TRACE_CURL": "0", "GIT_CURL_VERBOSE": "0"})
    diagnostic = {"call": len(GIT_DIAGNOSTICS) + 1, "verb": args[0],
        "returncode": None, "classification": "started"}
    GIT_DIAGNOSTICS.append(diagnostic)
    print("READ_ONLY_GIT_DIAGNOSTIC " + json.dumps(diagnostic, sort_keys=True), flush=True)
    result = subprocess.run(["git", "-c", "safe.directory=" + str(ROOT),
        "-c", "core.packedGitWindowSize=8m", "-c", "core.packedGitLimit=32m",
        "-c", "core.deltaBaseCacheLimit=8m", "-C", str(ROOT), *args], env=env,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=remaining(), check=False)
    diagnostic.update({"returncode": result.returncode, "classification": "ok" if result.returncode == 0
        else "other_nonzero", "stderr_bytes": len(result.stderr)})
    if result.returncode != 0:
        excerpt = result.stderr[:8192].lower()
        for fragment, label in (
                (b"detected dubious ownership", "dubious_ownership"),
                (b"cannot allocate memory", "memory_or_mapping"),
                (b"out of memory", "memory_or_mapping"),
                (b"mmap failed", "memory_or_mapping"),
                (b"not a git repository", "not_repository"),
                (b"not a valid object name", "missing_object"),
                (b"bad object", "missing_object"),
                (b"invalid object name", "missing_object"),
                (b"unknown revision", "missing_object")):
            if fragment in excerpt:
                diagnostic["classification"] = label
                break
        if args[:2] == ("merge-base", "--is-ancestor") and result.returncode == 1:
            diagnostic["classification"] = "not_ancestor"
    print("READ_ONLY_GIT_DIAGNOSTIC " + json.dumps(diagnostic, sort_keys=True), flush=True)
    need(result.returncode == 0, "READ_ONLY_GIT_FAILED")
    return result.stdout

def binding(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": git_blob(data)}

def check_binding(data, expected):
    need(len(data) == expected["bytes"] and sha(data) == expected["sha256"], "BINDING_MISMATCH")
    if "git_blob" in expected:
        need(git_blob(data) == expected["git_blob"], "GIT_BLOB_BINDING_MISMATCH")

def preflight():
    request = parse_json((HERE / "REQUEST.json").read_bytes())
    need(request["schema"] == "p196-fixed-failure-artifact-inspection-request-v1", "REQUEST_SCHEMA")
    need(request["status"] == "FROZEN", "REQUEST_NOT_FROZEN")
    need(request["repository"] == REPO and request["branch"] == BRANCH, "REQUEST_REPOSITORY_BRANCH")
    need(request["failure_artifact"] == FAILURE_ARTIFACT, "FAILURE_ARTIFACT_SCOPE")
    need(request["original_identity_for_metadata_comparison_only"] == ORIGINAL_IDENTITY, "ORIGINAL_IDENTITY")
    need(request["prior_connector_failure_artifact_acquisitions"] == 1, "PRIOR_ACQUISITION_NOT_DISCLOSED")
    need(request["planned_failure_artifact_acquisitions"] == 1, "FAILURE_DOWNLOAD_SCOPE")
    need(request["original_artifact_requests"] == request["native_proof_commands"] == request["git_mutations"] == 0,
        "FORBIDDEN_OPERATION_SCOPE")
    need(request["source_snapshot"] is not None and hex_id(request["source_snapshot"], 40), "SOURCE_SNAPSHOT_PENDING")
    need(hex_id(request["activation_base"], 40) and isinstance(request["root_control_review"], dict), "ROOT_FREEZE_PENDING")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_EVENT_NAME") == "push", "CI_EVENT")
    need(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
        "CI_BRANCH_ATTEMPT")
    head = git("rev-parse", "HEAD").decode().strip()
    need(os.environ.get("GITHUB_SHA") == head, "CI_HEAD")
    lineage = git("rev-list", "--parents", "-n", "1", "HEAD").decode().strip().split()
    need(lineage == [head, request["activation_base"]], "ACTIVATION_NOT_SINGLE_CHILD")
    changed = git("diff", "--name-only", request["activation_base"], "HEAD").decode().splitlines()
    need(sorted(changed) == sorted([PACKET + "/REQUEST.json", WORKFLOW]), "ACTIVATION_NOT_EXACT_TWO_PATHS")
    need(git("merge-base", "--is-ancestor", request["source_snapshot"], "HEAD") == b"", "SOURCE_NOT_ANCESTOR")
    script = (HERE / "inspect_failure.py").read_bytes()
    template = (ROOT / TEMPLATE).read_bytes()
    check_binding(script, request["controller"])
    check_binding(template, request["workflow_template"])
    need((ROOT / WORKFLOW).read_bytes() == template, "WORKFLOW_NOT_EXACT_TEMPLATE")
    for name, data in (("inspect_failure.py", script), (PurePosixPath(TEMPLATE).name, template)):
        need(git("show", request["source_snapshot"] + ":" + PACKET + "/" + name) == data,
            "SOURCE_SNAPSHOT_BYTES")
    review_pin = request["root_control_review"]
    need(hex_id(review_pin["commit"], 40), "ROOT_REVIEW_COMMIT")
    review_path = str(relative(review_pin["path"]))
    need(review_path == PACKET + "/ROOT_CONTROL_REVIEW.json" and 0 < review_pin["bytes"] <= 262144
        and hex_id(review_pin["sha256"], 64) and hex_id(review_pin["git_blob"], 40), "ROOT_REVIEW_PIN")
    need(git("merge-base", "--is-ancestor", review_pin["commit"], "HEAD") == b"", "ROOT_REVIEW_NOT_ANCESTOR")
    review_data = git("show", review_pin["commit"] + ":" + review_path)
    check_binding(review_data, review_pin)
    need((HERE / "ROOT_CONTROL_REVIEW.json").read_bytes() == review_data, "ROOT_REVIEW_COPY")
    review = parse_json(review_data)
    need(review["schema"] == "p196-r95-classifier-failure-inspection-control-review-v1", "ROOT_REVIEW_SCHEMA")
    need(review["status"] == "CONTROL_SOURCE_PASS_INSPECTION_PENDING", "ROOT_REVIEW_STATUS")
    need(review["reviewed_commit"] == request["source_snapshot"] and review["blockers"] == [], "ROOT_REVIEW_SCOPE")
    need(review["failure_artifact"] == FAILURE_ARTIFACT, "ROOT_REVIEW_ARTIFACT")
    need(review["prior_connector_failure_artifact_acquisitions"] == 1
        and review["planned_failure_artifact_acquisitions"] == 1, "ROOT_REVIEW_ACQUISITION_COUNT")
    need(review["original_artifact_requests"] == review["native_proof_commands"] == review["git_mutations"] == 0,
        "ROOT_REVIEW_OPERATION_SCOPE")
    check_binding(script, review["controller"])
    check_binding(template, review["workflow_template"])
    return request

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def signed_location(value):
    need(isinstance(value, str) and len(value) <= 16384, "INVALID_STORAGE_LOCATION")
    parsed = urllib.parse.urlsplit(value)
    need(parsed.scheme == "https" and parsed.username is None and parsed.password is None
        and parsed.port in (None, 443) and not parsed.fragment, "UNSAFE_STORAGE_LOCATION")
    host = (parsed.hostname or "").lower()
    need(any(host.endswith(suffix) for suffix in
        (".blob.core.windows.net", ".githubusercontent.com", ".amazonaws.com")), "UNAPPROVED_STORAGE_HOST")
    return value

def acquire_failure_zip(out, state):
    token = os.environ.get("GITHUB_TOKEN", "")
    need(bool(token), "MISSING_ACTIONS_READ_TOKEN")
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-fixed-failure-metadata-inspection"}
    opener = urllib.request.build_opener(NoRedirect())
    path = API + "/actions/artifacts/" + str(FAILURE_ARTIFACT["id"])
    with opener.open(urllib.request.Request(path, headers=headers, method="GET"), timeout=remaining()) as response:
        raw_meta = response.read(MAX_API + 1)
    need(len(raw_meta) <= MAX_API, "FAILURE_ARTIFACT_METADATA_SIZE")
    metadata = parse_json(raw_meta)
    need(metadata["id"] == FAILURE_ARTIFACT["id"] and metadata["size_in_bytes"] == FAILURE_ARTIFACT["bytes"],
        "FAILURE_ARTIFACT_METADATA_IDENTITY")
    need(metadata["digest"] == "sha256:" + FAILURE_ARTIFACT["sha256"] and metadata["expired"] is False,
        "FAILURE_ARTIFACT_DIGEST_OR_EXPIRATION")
    need(metadata["workflow_run"]["id"] == FAILURE_ARTIFACT["run_id"]
        and metadata["workflow_run"]["head_sha"] == FAILURE_ARTIFACT["head"], "FAILURE_ARTIFACT_RUN")
    (out / "failure-artifact-api.json").write_bytes(raw_meta)
    need(state["new_failure_artifact_acquisitions"] == 0, "DUPLICATE_FAILURE_ARTIFACT_REQUEST")
    state["new_failure_artifact_acquisitions"] = 1
    (out / "INSPECTION_STATE.json").write_bytes(json_bytes(state))
    try:
        with opener.open(urllib.request.Request(path + "/zip", headers=headers, method="GET"),
                timeout=remaining()) as response:
            response.read(0)
            raise Stop("EXPECTED_FAILURE_ARTIFACT_REDIRECT")
    except urllib.error.HTTPError as error:
        need(error.code in (302, 303, 307), "FAILURE_ARTIFACT_DOWNLOAD_HTTP")
        location = signed_location(error.headers.get("Location"))
    storage = urllib.request.build_opener(NoRedirect())
    response = None
    for redirect in range(4):
        request = urllib.request.Request(location, headers={"Accept-Encoding": "identity",
            "User-Agent": "p196-fixed-failure-metadata-inspection"}, method="GET")
        need(not request.has_header("Authorization"), "STORAGE_AUTHORIZATION_FORBIDDEN")
        try:
            response = storage.open(request, timeout=remaining())
            break
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308) and redirect < 3, "FAILURE_STORAGE_HTTP")
            location = signed_location(urllib.parse.urljoin(location, error.headers.get("Location", "")))
    need(response is not None, "MISSING_FAILURE_STORAGE_RESPONSE")
    with response:
        need(response.status == 200, "FAILURE_STORAGE_STATUS")
        raw = response.read(FAILURE_ARTIFACT["bytes"] + 1)
    need(len(raw) == FAILURE_ARTIFACT["bytes"] and sha(raw) == FAILURE_ARTIFACT["sha256"],
        "FAILURE_ZIP_BYTES_OR_SHA")
    (out / "original-failure-artifact.zip").write_bytes(raw)
    return raw

def inspect_zip(raw, out, state):
    need(len(raw) == FAILURE_ARTIFACT["bytes"] and sha(raw) == FAILURE_ARTIFACT["sha256"], "FAILURE_ZIP_PIN")
    members = {}
    member_pins = []
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        need(len(infos) == 3, "FAILURE_MEMBER_COUNT")
        total = 0
        for item in infos:
            name = item.filename
            need(str(relative(name)) == name and "/" not in name, "FAILURE_MEMBER_PATH")
            need(name not in members and not item.is_dir(), "FAILURE_DUPLICATE_OR_DIRECTORY")
            need(name in ("RECEIPT.json", "PARTIAL_BLOBS.json") or re.fullmatch(r"[A-Za-z0-9_.-]+\.log", name),
                "UNEXPECTED_FAILURE_MEMBER")
            mode = item.external_attr >> 16
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG), "FAILURE_MEMBER_NOT_REGULAR")
            need(not item.flag_bits & 1 and item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                "FAILURE_MEMBER_ENCODING")
            need(0 <= item.file_size <= MAX_MEMBER, "FAILURE_MEMBER_SIZE")
            total += item.file_size
            need(total <= MAX_TOTAL, "FAILURE_EXPANDED_SIZE")
            data = archive.read(item)
            need(len(data) == item.file_size, "FAILURE_MEMBER_BYTES")
            members[name] = data
            member_pins.append({"path": name, **binding(data), "crc32": format(item.CRC, "08x"),
                "crc_verified_by_zipfile": True})
    need("RECEIPT.json" in members and "PARTIAL_BLOBS.json" in members
        and sum(name.endswith(".log") for name in members) == 1, "FAILURE_EXACT_MEMBER_ROLES")
    receipt = parse_json(members["RECEIPT.json"])
    partial = parse_json(members["PARTIAL_BLOBS.json"])
    need(receipt["schema"] == "p196-original-byte-carrier-receipt-v1"
        and receipt["status"] == "ARCHIVAL_FAILED" and receipt["error"] == "RemoteDisconnected", "ORIGINAL_FAILURE_RECEIPT")
    need(receipt["original"] == partial["original"] == ORIGINAL_IDENTITY, "ORIGINAL_IDENTITY_COMPARISON")
    need(receipt["carrier_prefix"] == CARRIER_PREFIX and receipt["carrier_commit"] is None, "ORIGINAL_NULL_CARRIER")
    need(receipt["proof_native_commands"] == 0 and receipt["mathematical_acceptance"] is None, "NO_NEW_PROOF_CREDIT")
    need(receipt["stage"] in STAGES and receipt["artifact_download_attempts"] in (0, 1), "ORIGINAL_PHASE_OR_COUNTER")
    for key, expected in (("archival_run_id", FAILURE_ARTIFACT["run_id"]),
            ("expected_activation_head", FAILURE_ARTIFACT["head"])):
        if key in receipt:
            need(receipt[key] == expected, "ORIGINAL_TRANSPORT_IDENTITY")
        else:
            need(receipt["stage"] == "preflight", "MISSING_POST_PREFLIGHT_TRANSPORT_IDENTITY")
    need(partial["status"] == "TRANSPORT_INVENTORY_ONLY" and partial["mathematical_acceptance"] is None
        and isinstance(partial["created"], dict) and len(partial["created"]) <= 280, "PARTIAL_INVENTORY_SCHEMA")
    for path, entry in partial["created"].items():
        relative(path)
        need(hex_id(entry.get("git_blob"), 40) and hex_id(entry.get("sha256"), 64)
            and type(entry.get("bytes")) is int and 0 <= entry["bytes"] <= 64 * 1024**2
            and isinstance(entry.get("role"), str), "PARTIAL_BLOB_DESCRIPTOR")
    verified = receipt.get("original_zip_verified") is True
    if verified:
        need(receipt["artifact_download_attempts"] == 1, "VERIFIED_ZIP_WITHOUT_RECORDED_REQUEST")
        need(receipt.get("original_archive_bytes") == ORIGINAL_IDENTITY["artifact_bytes"]
            and receipt.get("original_archive_sha256") == ORIGINAL_IDENTITY["artifact_sha256"],
            "ORIGINAL_RECORDED_COMPLETE_ZIP_BINDING")
    whole = partial["created"].get("original-artifact.zip")
    if whole is not None:
        need(verified, "RECORDED_WHOLE_BLOB_WITHOUT_ZIP_VERIFICATION")
        need(whole["bytes"] == ORIGINAL_IDENTITY["artifact_bytes"]
            and whole["sha256"] == ORIGINAL_IDENTITY["artifact_sha256"], "ORIGINAL_RECORDED_WHOLE_BLOB_BINDING")
    state.update({"status": "FAILURE_METADATA_INSPECTION_PASS",
        "failure_zip": binding(raw), "members": member_pins,
        "original_transport_stage": receipt["stage"],
        "original_artifact_request_attempts_recorded": receipt["artifact_download_attempts"],
        "original_complete_zip_verification_recorded": verified,
        "original_downloaded_bytes_if_verification_recorded": receipt.get("original_archive_bytes"),
        "original_recorded_whole_zip_blob": whole,
        "original_partial_blob_count": len(partial["created"]),
        "partial_blob_existence_independently_checked": False,
        "original_native_artifact_acquired_by_this_reader": False,
        "original_native_artifact_body_rehashed_by_this_reader": False,
        "original_carrier_commit": None, "mathematical_acceptance": None,
        "next_obligation": "Use the actual recorded phase and partial blob identities for root-reviewed recovery. No original proof artifact request is authorized by this inspection."})
    (out / "members").mkdir()
    for name, data in members.items():
        (out / "members" / name).write_bytes(data)
    (out / "INSPECTION_RESULT.json").write_bytes(json_bytes(state))
    print("FAILURE_INSPECTION_RESULT " + json.dumps(state, sort_keys=True), flush=True)
    print("ORIGINAL_FAILURE_RECEIPT_JSON " + json.dumps(receipt, sort_keys=True), flush=True)
    print("ORIGINAL_PARTIAL_BLOBS_JSON " + json.dumps(partial, sort_keys=True), flush=True)
    print("ORIGINAL_FAILURE_MEMBER_BYTES " + json.dumps({name: base64.b64encode(data).decode("ascii")
        for name, data in members.items()}, sort_keys=True), flush=True)
    print("ORIGINAL_FAILURE_ZIP_BYTES " + base64.b64encode(raw).decode("ascii"), flush=True)

def main():
    need(sys.argv[1:] == ["--inspect"], "EXPLICIT_FAILURE_INSPECTION_MODE_REQUIRED")
    out = Path(os.environ["RUNNER_TEMP"]) / "r140-classifier-failure-inspection"
    out.mkdir(parents=True, exist_ok=False)
    state = {"schema": "p196-classifier-failure-metadata-inspection-v1", "status": "STARTED",
        "failure_artifact": FAILURE_ARTIFACT, "prior_connector_failure_artifact_acquisitions": 1,
        "prior_connector_materialization_file_id": "file_00000000002492a7b943cbed3c7c8dcd",
        "prior_connector_materialization_unpacked": False, "new_failure_artifact_acquisitions": 0,
        "original_artifact_requests": 0, "native_proof_commands": 0, "git_mutations": 0,
        "new_mathematical_acceptance": None, "git_diagnostics": GIT_DIAGNOSTICS}
    try:
        preflight()
        raw = acquire_failure_zip(out, state)
        inspect_zip(raw, out, state)
        return 0
    except Exception as error:
        state.update({"status": "FAILURE_INSPECTION_FAILED",
            "error": str(error) if isinstance(error, Stop) else type(error).__name__})
        (out / "INSPECTION_STATE.json").write_bytes(json_bytes(state))
        print(json.dumps(state, sort_keys=True), flush=True)
        return 1

if __name__ == "__main__":
    sys.exit(main())
