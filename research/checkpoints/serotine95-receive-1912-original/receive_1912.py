"""Receive one already-accepted original object. No Lean or verifier process."""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, re, stat, subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
OUT = Path(os.environ["RUNNER_TEMP"]) / "r95-receive-1912"
REPO = "taco-jpg/p196-algorithm"
CONFIG = HERE / "RECEIVE_PLAN.json"
STATE = {"status": "PREPARED", "original_download_requests": 0, "native_processes": 0, "accepted_proof_replays": 0, "ref_mutations": 0}
TOKEN = os.environ.get("GITHUB_TOKEN", "")
SAFE_HEADERS = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-single-original-receiving"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def pins(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": git_blob(data)}

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode()

def no_duplicates(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates)

def bounded_read(stream, maximum):
    chunks, size = [], 0
    while True:
        block = stream.read(min(1024 * 1024, maximum + 1 - size))
        if not block:
            return b"".join(chunks)
        size += len(block)
        require(size <= maximum, "Input exceeds frozen size limit")
        chunks.append(block)

def rel(name):
    require(isinstance(name, str) and bool(name) and "\0" not in name and "\\" not in name, "Invalid member spelling")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and "." not in path.parts, "Unsafe member path")
    require(str(path) == name.rstrip("/") and name.rstrip("/") != "", "Noncanonical member path")
    return path

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

OPENER = urllib.request.build_opener(NoRedirect())

def api(suffix, method="GET", value=None, allow_artifact_redirect=False):
    require(not suffix.startswith("/") and ".." not in suffix, "Invalid GitHub API suffix")
    if method != "GET":
        require(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"), "Forbidden GitHub mutation")
    data = None if value is None else json_bytes(value)
    headers = {**SAFE_HEADERS, "Authorization": "Bearer " + TOKEN}
    if data is not None:
        headers["Content-Type"] = "application/json"
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + "/" + suffix, data=data, method=method, headers=headers)
    try:
        return OPENER.open(request, timeout=60)
    except urllib.error.HTTPError as exc:
        if allow_artifact_redirect and exc.code in (301, 302, 303, 307, 308):
            location = exc.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(location)
            hostname = parsed.hostname or ""
            allowed_host = hostname.endswith(".blob.core.windows.net") or hostname.endswith(".githubusercontent.com")
            require(parsed.scheme == "https" and allowed_host and not parsed.username and not parsed.password, "Invalid artifact redirect destination")
            # No Authorization header crosses to the signed object URL.
            anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})
            try:
                return OPENER.open(anonymous, timeout=60)
            except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError):
                raise RuntimeError("Anonymous original transfer failed; no retry") from None
        raise RuntimeError("GitHub API request failed with HTTP " + str(exc.code)) from None
    except (urllib.error.URLError, TimeoutError):
        raise RuntimeError("GitHub API request failed before completion; no retry") from None

def api_json(suffix, method="GET", value=None):
    with api(suffix, method, value) as stream:
        return parse(bounded_read(stream, 2 * 1024 * 1024))

def write_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)

def record_state():
    OUT.mkdir(parents=True, exist_ok=True)
    temporary = OUT / "CUSTODY.json.tmp"
    temporary.write_bytes(json_bytes(STATE))
    temporary.replace(OUT / "CUSTODY.json")

def actual_head():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()

def review_gate(config, head):
    require(config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE", "Unarmed receiving plan")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Push-only receiving")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Receiving rerun forbidden")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == config["branch"], "Wrong execution branch")
    require(os.environ.get("GITHUB_SHA") == head, "Checkout/head mismatch")
    require(TOKEN != "", "Missing authorized repository token")
    commit = api_json("git/commits/" + head)
    require(len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == config["activation_base"], "Activation parent mismatch")
    require(re.fullmatch(r"[0-9a-f]{40}", config["reviewed_source_commit"] or "") is not None, "Missing immutable reviewed source")
    reviewers = set()
    for role in ("root_review", "independent_review"):
        expected = config[role]
        require(isinstance(expected, dict) and expected.get("status") == "PASS", "Missing actual receiver review")
        path = rel(expected["path"])
        raw = subprocess.check_output(["git", "show", expected["commit"] + ":" + str(path)], cwd=ROOT)
        require(pins(raw) == expected["pin"], "Review bytes changed")
        report = parse(raw)
        require(report["status"] == "PASS" and report["source_commit"] == config["reviewed_source_commit"], "Review source mismatch")
        require(report["receiver_sha256"] == sha((HERE / "receive_1912.py").read_bytes()), "Receiver not reviewed")
        require(report["prepared_plan_sha256"] == config["prepared_plan_sha256"], "Frozen plan does not bind reviewed plan")
        require(report["checks_failed"] == 0 and report["checks_passed"] > 0, "Review has failed or missing checks")
        require(report["workflow_sha256"] == sha((ROOT / rel(config["workflow_path"])).read_bytes()), "Workflow not reviewed")
        reviewers.add(report["reviewer"])
    require(len(reviewers) == 2, "Two distinct receiver reviewers required")
    prepared = subprocess.check_output(["git", "show", config["reviewed_source_commit"] + ":" + str(CONFIG.relative_to(ROOT))], cwd=ROOT)
    require(sha(prepared) == config["prepared_plan_sha256"], "Prepared plan pin mismatch")
    frozen = dict(config)
    for key in ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256"):
        frozen.pop(key, None)
    original = parse(prepared)
    for key in ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256"):
        original.pop(key, None)
    require(frozen == original, "Nonbinding prepared-plan edit")
    saved_raw = subprocess.check_output(["git", "show", config["native_evidence_commit"] + ":" + str(rel(config["native_result"]["path"]))], cwd=ROOT)
    require(pins(saved_raw) == {k: config["native_result"][k] for k in ("bytes", "sha256", "git_blob")}, "Saved native result pin mismatch")
    saved = parse(saved_raw)
    require(saved["transcript_valid"] is True and saved["checks_failed"] == 0 and saved["checks_passed"] == 1277, "Saved original parser result is not accepted")
    require(saved["identity"]["head"] == config["original"]["head"] and saved["identity"]["run_id"] == config["original"]["run_id"] and saved["identity"]["job_id"] == config["original"]["job_id"], "Saved native identity differs")
    require(config["accepted_record"] in saved["accepted"] and config["module"] in saved["verified_accepted_modules"], "Selected native record is not established")
    require(config["source_packet_commit"] == config["accepted_record"]["original_source_packet_commit"], "Selected source packet differs")

def verify_original_metadata(config):
    original = config["original"]
    meta = api_json("actions/artifacts/" + str(original["artifact_id"]))
    run = api_json("actions/runs/" + str(original["run_id"]))
    jobs = api_json("actions/runs/" + str(original["run_id"]) + "/jobs?filter=all&per_page=100")
    selected = [job for job in jobs["jobs"] if job["id"] == original["job_id"]]
    require(meta["id"] == original["artifact_id"] and meta["name"] == original["artifact_name"] and meta["expired"] is False, "Original artifact identity changed")
    require(meta["size_in_bytes"] == original["zip_bytes"] and meta["digest"] == "sha256:" + original["zip_sha256"], "Original ZIP identity changed")
    require(meta["workflow_run"]["id"] == original["run_id"] and meta["workflow_run"]["head_sha"] == original["head"], "Artifact run binding changed")
    require(run["id"] == original["run_id"] and run["head_sha"] == original["head"] and run["run_attempt"] == original["run_attempt"], "Original run identity changed")
    require(run["status"] == "completed" and run["conclusion"] == "failure", "Original run is not the preserved terminal")
    require(len(selected) == 1 and selected[0]["run_id"] == original["run_id"] and selected[0]["status"] == "completed" and selected[0]["conclusion"] == "failure", "Original job identity changed")
    return {"artifact": meta, "run": run, "job": selected[0]}

def receive(config):
    original, limits = config["original"], config["limits"]
    metadata = verify_original_metadata(config)
    STATE.update({"status": "IN_FLIGHT", "original": original, "original_download_requests": 1, "receiver_head": actual_head()})
    record_state()
    # This is the sole original-archive request. No fallback or retry exists.
    archive_path = OUT / "ORIGINAL_ARTIFACT.zip"
    with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", allow_artifact_redirect=True) as stream, archive_path.open("xb") as saved:
        size = 0
        while True:
            block = stream.read(min(1024 * 1024, limits["max_zip_bytes"] + 1 - size))
            if not block:
                break
            saved.write(block)
            saved.flush()
            size += len(block)
            require(size <= limits["max_zip_bytes"], "Original transfer exceeds frozen size limit; partial bytes retained")
    raw = archive_path.read_bytes()
    STATE.update({"status": "RECEIVED_VERIFYING", "actual_zip": {"bytes": len(raw), "sha256": sha(raw)}})
    record_state()
    require(len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"], "Actual original ZIP pin mismatch")
    members, inventory = {}, []
    module = config["module"]
    path = module.replace(".", "/")
    wanted = {
        "source": "actual-target-files/" + path + ".lean",
        "object": "actual-target-files/" + path + ".olean",
        "audit": "original-target-inputs/" + module + "/audit.lean.txt",
        "accepted_record": "accepted-modules/" + module + ".json",
        "dependency_context": "dependency-context.json",
        "run_identity": "actual-run-identity.json",
        "artifact_bindings": "artifact-bindings.json",
        "compile_receipt": "stages/01-compile.json",
        "replay_receipt": "stages/01-replay.json",
        "audit_receipt": "stages/01-audit.json",
    }
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        require(len(infos) <= limits["max_archive_members"], "Excessive ZIP member count")
        names = [item.filename for item in infos]
        require(len(set(names)) == len(names), "Duplicate ZIP member")
        total = 0
        for item in infos:
            rel(item.filename)
            mode = stat.S_IFMT(item.external_attr >> 16)
            require(mode in (0, stat.S_IFREG, stat.S_IFDIR) and not item.flag_bits & 1, "Special or encrypted ZIP member")
            require(item.file_size >= 0 and item.compress_size >= 0, "Invalid ZIP size")
            total += item.file_size
            inventory.append({"path": item.filename, "bytes": item.file_size, "compressed_bytes": item.compress_size, "crc32": item.CRC})
        require(total <= limits["max_total_uncompressed_bytes"], "ZIP uncompressed size cap exceeded")
        selected_total = 0
        for role, name in wanted.items():
            info = archive.getinfo(name)
            require(not info.is_dir() and info.file_size <= limits["max_selected_member_bytes"], "Invalid selected member size")
            with archive.open(info) as stream:
                data = bounded_read(stream, min(info.file_size, limits["max_selected_member_bytes"]))
            require(len(data) == info.file_size, "Truncated selected member")
            if role not in ("source", "object", "audit"):
                require(len(data) <= limits["max_json_bytes"], "Selected JSON size cap exceeded")
            selected_total += len(data)
            require(selected_total <= limits["max_selected_total_bytes"], "Selected data cap exceeded")
            members[role] = {"member": name, "data": data, "pin": pins(data)}
    for role in ("source", "audit"):
        require(members[role]["pin"] == config[role], "Selected " + role + " pin mismatch")
    require({k: members["object"]["pin"][k] for k in ("bytes", "sha256")} == config["object"], "Selected object pin mismatch")
    accepted = parse(members["accepted_record"]["data"])
    require(accepted == config["accepted_record"], "Original accepted record differs from preserved terminal")
    binding = parse(members["artifact_bindings"]["data"])
    require(binding["head"] == original["head"] and binding["mode"] == "standalone", "Original artifact bindings mismatch")
    for role, member in members.items():
        if role != "artifact_bindings":
            require(binding["files"][member["member"]] == {k: member["pin"][k] for k in ("bytes", "sha256")}, "Original member inventory mismatch")
    identity = parse(members["run_identity"]["data"])
    require(identity["source_commit"] == original["head"] and identity["github_run_id"] == str(original["run_id"]) and identity["github_run_attempt"] == str(original["run_attempt"]), "Actual original run record mismatch")
    require(identity["mode"] == "standalone" and identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False, "Unexpected original acceptance mode")
    context = parse(members["dependency_context"]["data"])
    require(sha(members["dependency_context"]["data"]) == accepted["dependency_context_sha256"] and context["head"] == original["head"], "Original context changed")
    require(context["old_module_count"] == 6 and context["old_builds"] == 0 and context["old_replays"] == 0 and context["new_tool_builds"] == 0, "Original restoration mode changed")
    require(any(item["sha256"] == accepted["checker"]["sha256"] for item in context["toolchain"].values()), "Original official checker changed")
    for record, role, kind in zip(accepted["stage_receipts"], ("compile_receipt", "replay_receipt", "audit_receipt"), ("compile", "replay", "audit")):
        data = members[role]["data"]
        require(sha(data) == record["sha256"], "Original stage receipt pin mismatch")
        stage = parse(data)
        require(members[role]["member"] == "stages/" + record["name"] + ".json", "Original stage filename differs")
        require(stage["module"] == module and stage["kind"] == kind and stage["status"] == "PASS" and stage["returncode"] == 0, "Original stage failed")
        require(stage["timed_out"] is False and stage["interrupted"] is False and stage["failure"] is None and stage["warning_seen"] is False, "Unclean original stage")
        require(stage["dependency_context_sha256"] == accepted["dependency_context_sha256"], "Original stage context differs")
        require(stage["source_hashes_before"][module] == config["source"]["sha256"] and stage["source_hashes_after"][module] == config["source"]["sha256"], "Original stage source differs")
        require(stage["object_hashes_after"][module] == config["object"], "Original stage object differs")
        if kind != "compile":
            require(stage["object_hashes_before"][module] == config["object"], "Original same-object replay mismatch")
    require(accepted["canonical_replay_key"] is None and accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False, "Invented canonical acceptance")
    require(all(sorted(v) == ["Classical.choice", "Quot.sound", "propext"] for v in accepted["observed_axioms"].values()), "Unapproved original axiom")
    STATE.update({"status": "VERIFIED", "zip": {"bytes": len(raw), "sha256": sha(raw)}, "selected_members": {k: {"member": v["member"], **v["pin"]} for k, v in members.items()}, "metadata_checked": True, "canonical_key": None})
    record_state()
    write_new(OUT / "ORIGINAL_METADATA.json", json_bytes(metadata))
    write_new(OUT / "ZIP_INVENTORY.json", json_bytes(inventory))
    for role, item in members.items():
        write_new(OUT / "members" / role, item["data"])
    return members

def publish_blob(data):
    expected = git_blob(data)
    result = api_json("git/blobs", "POST", {"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"})
    require(result["sha"] == expected, "Published Git blob differs")
    return expected

def publish_files(parent, base_tree, paths, message):
    rows = []
    for path, data in sorted(paths.items()):
        rel(path)
        rows.append({"path": path, "mode": "100644", "type": "blob", "sha": publish_blob(data)})
    tree = api_json("git/trees", "POST", {"base_tree": base_tree, "tree": rows})
    commit = api_json("git/commits", "POST", {"message": message, "tree": tree["sha"], "parents": [parent]})
    require(re.fullmatch(r"[0-9a-f]{40}", commit.get("sha", "")) is not None, "Missing actual publication commit")
    actual = api_json("git/commits/" + commit["sha"])
    require(actual["tree"]["sha"] == tree["sha"] and [p["sha"] for p in actual["parents"]] == [parent], "Actual publication metadata mismatch")
    return actual, rows

def publish(config, members):
    head = actual_head()
    base = api_json("git/commits/" + head)
    prefix = config["output_prefix"]
    files = {prefix + "/members/" + role: item["data"] for role, item in members.items()}
    for name in ("CUSTODY.json", "ORIGINAL_METADATA.json", "ZIP_INVENTORY.json"):
        files[prefix + "/" + name] = (OUT / name).read_bytes()
    core, rows = publish_files(head, base["tree"]["sha"], files, "research: preserve exactly received accepted1912 original members")
    STATE["data_core_commit"] = core["sha"]
    record_state()
    print("R95_RECEIVE1912_DATA_CORE " + json.dumps({"commit": core["sha"], "tree": core["tree"]["sha"]}), flush=True)
    descriptor = {
        "schema": "p196-verified-original-module-receiving-v1", "status": "VERIFIED", "module": config["module"],
        "original": config["original"], "source": members["source"]["pin"], "audit": members["audit"]["pin"], "object": members["object"]["pin"],
        "accepted_record": config["accepted_record"], "stage_receipts": config["accepted_record"]["stage_receipts"],
        "dependency_context": members["dependency_context"]["pin"], "original_terminal": config["terminal"],
        "carrier": {"format": "immutable-git-members", "commit": core["sha"], "tree": core["tree"]["sha"],
                    "members": {role: {"commit": core["sha"], "path": prefix + "/members/" + role, **item["pin"], "original_member": item["member"]} for role, item in members.items()}},
        "receiver": {"head": head, "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "job": os.environ["GITHUB_JOB"]},
        "received_original_requests": 1, "accepted_proof_processes": 0, "native_processes": 0, "canonical_key": None, "ref_mutations": 0,
        "original196_status": "UNDECIDED", "qualification": "Exact custody of an already accepted object; no new theorem or fresh Lean process."
    }
    write_new(OUT / "VERIFIED1912.json", json_bytes(descriptor))
    final, final_rows = publish_files(core["sha"], core["tree"]["sha"], {prefix + "/VERIFIED1912.json": json_bytes(descriptor)}, "research: bind immutable accepted1912 receiving descriptor")
    STATE.update({"status": "CLOSED_VERIFIED_PUBLISHED", "descriptor_commit": final["sha"], "descriptor_path": prefix + "/VERIFIED1912.json", "descriptor_pin": pins(json_bytes(descriptor))})
    record_state()
    print("R95_RECEIVE1912_RESULT " + json.dumps({"status": STATE["status"], "data_core": core["sha"], "final_commit": final["sha"], "tree": final["tree"]["sha"], "descriptor_path": STATE["descriptor_path"], "descriptor_pin": STATE["descriptor_pin"], "original_requests": 1, "native_processes": 0, "ref_mutations": 0}), flush=True)

def main():
    require(len(sys.argv) == 2 and sys.argv[1] == "receive", "One receiving command only")
    require(not OUT.exists(), "Existing receiving directory; no retry")
    OUT.mkdir()
    config = parse(CONFIG.read_bytes())
    try:
        head = actual_head()
        review_gate(config, head)
        STATE.update({"status": "ARMED", "receiver_head": head, "original": config["original"]})
        record_state()
        members = receive(config)
        publish(config, members)
    except BaseException as exc:
        STATE["status"] = "UNKNOWN_NO_RETRY" if STATE["original_download_requests"] else "FAILED_BEFORE_ORIGINAL_REQUEST"
        STATE["failure_type"] = type(exc).__name__
        STATE["failure"] = str(exc) if isinstance(exc, RuntimeError) else "Receiving process failed; exact local evidence retained"
        record_state()
        print("R95_RECEIVE1912_FAILED " + json.dumps(STATE), flush=True)
        raise SystemExit(1)

if __name__ == "__main__":
    main()
