#!/usr/bin/env python3
"""Receive one exact original bundle and publish the accepted Task19 and Task26 module carriers.
The receiver has one persisted request latch, separate from Root's closed archive-tool acquisition.
One explicitly authorized additional transfer is recorded as combined archive transfers2.
No Lean, proof checker, terminal/log endpoint or ref mutation is invoked.
"""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, importlib.util, io, json, os, re, signal, stat
import subprocess, sys, tarfile, urllib.error, urllib.parse, urllib.request, zipfile

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
OUT = Path(os.environ["RUNNER_TEMP"]) / "r95-receive-task19-task26-original"
REPO = "taco-jpg/p196-algorithm"
PREFIX = "research/checkpoints/serotine95-receive-task19-task26-carry-original"
CONFIG = HERE / "RECEIVE_PLAN.json"
TOKEN = os.environ.get("GITHUB_TOKEN", "")
SAFE_HEADERS = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
    "User-Agent": "p196-exact-task19-task26-original-receiving"}
STATE = {"status": "PREPARED", "original_download_requests": 0, "native_processes": 0,
    "prior_archive_tool_requests": 1, "combined_archive_transfer_limit": 2,
    "accepted_proof_replays": 0, "ref_mutations": 0, "original_bytes_verified": False,
    "selected_members_verified": False, "publication_requests": [], "groups": {}, "published_groups": []}

ORIGINAL_IDS = ((52289908648, 18048615761),)
ORIGINAL_READS = {suffix for run, artifact in ORIGINAL_IDS for suffix in
    ("actions/artifacts/" + str(artifact), "actions/artifacts/" + str(artifact) + "/zip",
     "actions/runs/" + str(run), "actions/runs/" + str(run) + "/jobs?filter=all&per_page=100")}
ORIGINAL_ZIPS = {"actions/artifacts/" + str(artifact) + "/zip" for _, artifact in ORIGINAL_IDS}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pins(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("utf-8")

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    require(len(raw) <= 2 * 1024 * 1024, "API/metadata JSON cap")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates,
        parse_constant=lambda value: (_ for _ in ()).throw(RuntimeError("Nonfinite JSON number")))

def relative(value):
    require(type(value) is str and value and "\0" not in value and "\\" not in value, "Invalid path spelling")
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts and "." not in path.parts and str(path) == value, "Unsafe path")
    return path

def write_new(path, raw):
    require(not path.exists() and not path.is_symlink(), "Refuse overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(parent.is_symlink() for parent in path.parents), "Symlink destination")
    with path.open("xb") as handle:
        handle.write(raw)

def record_state():
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / "CUSTODY.json.tmp"
    require(not path.is_symlink(), "State symlink")
    path.write_bytes(json_bytes(STATE))
    path.replace(OUT / "CUSTODY.json")

def bounded_read(stream, maximum):
    chunks, size = [], 0
    while True:
        block = stream.read(min(1024 * 1024, maximum + 1 - size))
        if not block:
            return b"".join(chunks)
        size += len(block)
        require(size <= maximum, "Input exceeds frozen byte limit")
        chunks.append(block)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

OPENER = urllib.request.build_opener(NoRedirect())

def api(suffix, method="GET", value=None, original_redirect=False):
    read_ok = (re.fullmatch(r"git/(commits|trees)/[0-9a-f]{40}", suffix) is not None or
        suffix in ORIGINAL_READS)
    require((method == "GET" and read_ok) or
        (method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")), "Forbidden API operation")
    require(not original_redirect or (method == "GET" and suffix in ORIGINAL_ZIPS), "Unexpected redirect permission")
    data = None if value is None else json_bytes(value)
    headers = {**SAFE_HEADERS, "Authorization": "Bearer " + TOKEN}
    if data is not None:
        headers["Content-Type"] = "application/json"
        STATE["publication_requests"].append({"suffix": suffix, "request_pin": pins(data), "status": "SUBMITTED_ONCE"})
        record_state()
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + "/" + suffix,
        data=data, method=method, headers=headers)
    try:
        return OPENER.open(request, timeout=60)
    except urllib.error.HTTPError as exc:
        if original_redirect and exc.code in (301, 302, 303, 307, 308):
            location = exc.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(location)
            host = parsed.hostname or ""
            allowed = host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")
            require(parsed.scheme == "https" and allowed and not parsed.username and not parsed.password and parsed.port in (None, 443), "Invalid signed artifact destination")
            anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})
            try:
                return OPENER.open(anonymous, timeout=60)
            except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError):
                raise RuntimeError("Anonymous original transfer failed; no retry") from None
        raise RuntimeError("GitHub API failed with HTTP " + str(exc.code) + "; no retry") from None
    except (urllib.error.URLError, TimeoutError):
        raise RuntimeError("GitHub API completion unknown; no retry") from None

def api_json(suffix, method="GET", value=None):
    with api(suffix, method, value) as stream:
        result = parse(bounded_read(stream, 2 * 1024 * 1024))
    if method == "POST":
        STATE["publication_requests"][-1]["status"] = "RETURNED"
        STATE["publication_requests"][-1]["response"] = result
        record_state()
    return result

def git_show(commit, path):
    require(re.fullmatch(r"[0-9a-f]{40}", commit or "") is not None, "Actual Git commit required")
    return subprocess.check_output(["git", "show", commit + ":" + str(relative(path))], cwd=ROOT)

def actual_head():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()

def review_gate(config, head):
    require(config["schema"] == "p196-one-bundle-task19-task26-receiver-plan-v1" and
        config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE", "Unarmed receiving plan")
    require(config["repository"] == REPO and config["branch"] ==
        "research/serotine95-affine-nine-consumers-r1-native-20261224", "Repository/branch scope")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Push-only attempt1")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == config["branch"], "Execution repository/branch")
    require(os.environ.get("GITHUB_SHA") == head and TOKEN, "Checkout/head/token")
    require(config["original_download_limit"] == 1 and config["per_original_download_limit"] == 1 and
        config["automatic_retry"] is False and config["forbidden_ref_mutation"] is True, "One persisted one-shot latch")
    require(config["native_processes"] == config["accepted_proof_replays"] == 0, "Data-only receiving")
    commit = api_json("git/commits/" + head)
    require([row["sha"] for row in commit["parents"]] == [config["activation_base"]], "Exact activation parent")
    require(tree_lookup(commit["tree"]["sha"], config["output_prefix"], {}) is None,
        "Receiving output already exists in current owner ancestry")
    source = config["reviewed_source_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", source or "") is not None, "Actual reviewed source required")
    receiver_raw = (HERE / "receive_originals.py").read_bytes()
    validator_raw = (HERE / "validate_originals.py").read_bytes()
    workflow_raw = (ROOT / relative(config["workflow_path"])).read_bytes()
    require(pins(workflow_raw) == config["workflow_pin"], "Frozen workflow pin")
    for name, raw in (("receive_originals.py", receiver_raw), ("validate_originals.py", validator_raw)):
        require(git_show(source, PREFIX + "/" + name) == raw, "Actual reviewed code differs")
    for name in config["forbidden_active_workflows"]:
        require(not (ROOT / relative(name)).exists(), "Another native/receiving workflow is still active")
    prepared = git_show(source, PREFIX + "/RECEIVE_PLAN.json")
    require(sha(prepared) == config["prepared_plan_sha256"], "Prepared plan hash")
    original_plan = parse(prepared)
    changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")
    require({k: v for k, v in config.items() if k not in changed} ==
        {k: v for k, v in original_plan.items() if k not in changed}, "Only six binding fields may change")
    reviewers = set()
    for role in ("root_review", "independent_review"):
        expected = config[role]
        require(type(expected) is dict and expected["status"] == "PASS", "Current control report required")
        require(expected["path"].startswith(PREFIX + "/control-reviews/"), "Review outside checked-out control scope")
        raw = git_show(expected["commit"], expected["path"])
        require(pins(raw) == expected["pin"], "Current report full pin")
        report = parse(raw)
        require(report["schema"] == "p196-one-bundle-task19-task26-receiver-control-review-v1" and report["status"] == "PASS", "Current report schema/status")
        require(report["source_commit"] == source and report["checks_failed"] == 0 and report["checks_passed"] > 0, "Current report identity/checks")
        require(report["receiver_sha256"] == sha(receiver_raw) and report["validator_sha256"] == sha(validator_raw), "Both current programs reviewed")
        require(report["workflow_sha256"] == sha(workflow_raw) and report["prepared_plan_sha256"] == sha(prepared), "Plan/workflow reviewed")
        require(report["prior_archive_tool_requests"] == 1 and
            report["authorized_receiver_archive_requests"] == 1 and
            report["combined_archive_transfer_limit"] == 2 and
            report["transport_exception_sha256"] == config["input_pins"]["TRANSPORT_EXCEPTION.json"]["sha256"],
            "Explicit additional transfer independently reviewed")
        require(report["reviewer"] != "Native117 /root/native117_retry", "Author cannot supply an independent control")
        reviewers.add(report["reviewer"])
    require(len(reviewers) == 2, "Distinct Root and independent controls")
    for name, pin in config["input_pins"].items():
        path = HERE / relative(name)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == pin["bytes"], "Input file metadata")
        require(pins(path.read_bytes()) == pin, "Complete input file pin")
    spec = importlib.util.spec_from_file_location("exact_original_validator", HERE / "validate_originals.py")
    validator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(validator)
    cases = [parse((HERE / relative(row["path"])).read_bytes()) for row in config["cases"]]
    require(tuple((row["original"]["run_id"], row["original"]["artifact_id"]) for row in cases) == ORIGINAL_IDS, "Exact original order")
    require(sum(len(row["providers"]) for row in cases) == 2 and
        sum(row["selected_member_count"] for row in cases) == 17, "Two providers and17 original members")
    require(config["group_count"] == len(cases) == 1 and config["selected_module_count"] == 2 and
        config["selected_member_count"] == 17 and config["full_endpoint_count"] == 6 and
        sum(len(p["endpoints"]) for case in cases for p in case["providers"]) == 6,
        "Exact one-group two-module six-endpoint contract")
    require(config["transport_exception_file"] == "TRANSPORT_EXCEPTION.json" and
        config["prior_archive_tool_requests"] == 1 and config["combined_archive_transfer_limit"] == 2,
        "Exact separately authorized transport scope")
    transport_raw = (HERE / "TRANSPORT_EXCEPTION.json").read_bytes()
    transport = parse(transport_raw)
    require(transport["schema"] == "p196-task19-task26-explicit-transport-exception-v1" and
        transport["status"] == "ROOT_AUTHORIZED_ADDITIONAL_SINGLE_TRANSFER" and
        transport["original"] == cases[0]["original"], "Current explicit transport exception")
    prior = {"owner": "Root95", "requests": 1, "state": "CLOSED_SPENT1",
        "artifact_id": 18048615761, "saved_file_id": "file_0000000090009230bcb1a68cff3c14d5",
        "saved_filename": "P196_Task19_Task26_Original_52289908648.zip"}
    require(transport["prior_archive_tool_acquisition"] == prior and
        transport["combined_archive_transfer_limit"] == 2, "Preserve the closed prior acquisition")
    require(transport["authorized_receiver_transfer"] == {"owner": "Root95", "maximum_requests": 1,
        "initial_requests": 0, "initial_state": "UNREQUESTED0",
        "scope": "THIS_AUTHORIZED_RECEIVER_TRANSFER_ONLY", "transport": "STANDARD_GITHUB_TOKEN_ACTIONS_READ",
        "endpoint": "actions/artifacts/18048615761/zip", "automatic_retry": False},
        "One exact additional authenticated transfer")
    require(transport["original_terminal_latch"] == transport["saved_parser_latch"] == "CLOSED_SPENT1",
        "Transport does not reopen the terminal or parser")
    modules = [provider["module"] for case in cases for provider in case["providers"]]
    require(len(set(modules)) == 2 and modules == config["module_order"], "Exact distinct module order")
    for case in cases:
        require(case["archive_latch"]["owner"] == "Root95" and case["archive_latch"]["state"] == "UNREQUESTED0" and
            case["archive_latch"]["requests"] == 0 and case["archive_latch"]["maximum_requests"] == 1 and
            case["archive_latch"]["scope"] == "THIS_AUTHORIZED_RECEIVER_TRANSFER_ONLY", "Current owner receiver latch")
        require(case["prior_archive_tool_acquisition"] == prior and
            case["combined_archive_transfer_limit"] == 2 and
            case["transport_exception_sha256"] == sha(transport_raw), "Current CASE transport exception")
        require(case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1", "Original terminal/parser remain closed")
        scope_raw = (HERE / "cases" / case["case_id"] / "ORIGINAL_SCOPE.json").read_bytes()
        require(pins(scope_raw) == case["original_scope_pin"] and parse(scope_raw) == case["original_scope"], "Original scope exact bytes")
        require(case["output_prefix"] == config["output_prefix"] + "/" + case["case_id"], "Exact group output prefix")
        for provider in case["providers"]:
            short = provider["module"].split(".")[-1] + ".lean.txt"
            for role, folder in (("source", "sources"), ("audit", "audits")):
                require(pins((HERE / "cases" / case["case_id"] / folder / short).read_bytes()) ==
                    provider[role], "Current selected accepted text binding")
        validator.expected_member_paths(case)
    return cases, validator

def verify_original_metadata(case, work):
    original = case["original"]
    artifact = api_json("actions/artifacts/" + str(original["artifact_id"]))
    run = api_json("actions/runs/" + str(original["run_id"]))
    jobs = api_json("actions/runs/" + str(original["run_id"]) + "/jobs?filter=all&per_page=100")
    selected = [row for row in jobs["jobs"] if row["id"] == original["job_id"]]
    require(artifact["id"] == original["artifact_id"] and artifact["name"] == original["artifact_name"]
        and artifact["expired"] is False, "Original artifact identity")
    require(artifact["size_in_bytes"] == original["zip_bytes"] and artifact["digest"] ==
        "sha256:" + original["zip_sha256"], "Original ZIP identity")
    require(artifact["workflow_run"]["id"] == original["run_id"] and
        artifact["workflow_run"]["head_sha"] == original["head"], "Artifact original head")
    require(run["id"] == original["run_id"] and run["head_sha"] == original["head"] and
        run["run_attempt"] == original["run_attempt"] == 1, "Original run identity")
    require(run["status"] == "completed" and run["conclusion"] == case["original_conclusion"], "Original native conclusion")
    require(len(selected) == 1 and selected[0]["run_id"] == original["run_id"] and
        selected[0]["status"] == "completed" and selected[0]["conclusion"] == case["original_conclusion"], "Original job identity")
    result = {"artifact": artifact, "run": run, "job": selected[0]}
    write_new(work / "ORIGINAL_METADATA.json", json_bytes(result))
    return result

def copy_bounded(stream, destination, maximum):
    size = 0
    with destination.open("xb") as saved:
        while True:
            block = stream.read(min(1024 * 1024, maximum + 1 - size))
            if not block:
                break
            saved.write(block)
            saved.flush()
            size += len(block)
            require(size <= maximum, "Transfer exceeds frozen byte limit; partial bytes retained")
    return size

def receive(case, validator):
    original, limits = case["original"], case["limits"]
    work = OUT / case["case_id"]
    work.mkdir()
    group_state = STATE["groups"][case["case_id"]]
    require(group_state["original_download_requests"] == 0 and group_state["status"] == "UNREQUESTED0", "Original already spent")
    verify_original_metadata(case, work)
    group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})
    STATE["original_download_requests"] += 1
    require(STATE["original_download_requests"] <= 1, "Batch original request cap")
    STATE.update({"status": "IN_FLIGHT", "current_case": case["case_id"]})
    record_state()
    archive_path = work / "ORIGINAL_ARTIFACT.zip"
    # This single /zip call is the only original-archive request. No fallback/retry.
    with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:
        copy_bounded(stream, archive_path, limits["max_zip_bytes"])
    raw = archive_path.read_bytes()
    group_state.update({"status": "RECEIVED_VERIFYING", "actual_zip": pins(raw)})
    record_state()
    require(len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"], "Actual original ZIP pin")
    zip_inventory = []
    tar_path = work / "ORIGINAL_BUNDLE.tar.gz"
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        require(0 < len(infos) <= limits["max_zip_members"], "ZIP member count")
        require(len({item.filename for item in infos}) == len(infos), "Duplicate ZIP name")
        regular = []
        total = 0
        for item in infos:
            name = item.filename.rstrip("/") if item.is_dir() else item.filename
            relative(name)
            mode = stat.S_IFMT(item.external_attr >> 16)
            require(mode in (0, stat.S_IFREG, stat.S_IFDIR) and not item.flag_bits & 1, "Special/encrypted ZIP member")
            require(item.file_size >= 0 and item.compress_size >= 0, "ZIP size metadata")
            require(not item.is_dir() or item.file_size == 0, "Nonempty ZIP directory")
            total += item.file_size
            zip_inventory.append({"path": item.filename, "bytes": item.file_size,
                "compressed_bytes": item.compress_size, "crc32": item.CRC})
            if not item.is_dir():
                regular.append(item)
        require(total <= limits["max_zip_uncompressed_bytes"], "ZIP uncompressed cap")
        require(len(regular) == 1 and regular[0].filename == original["tar_member"] and regular[0].file_size == original["tar_bytes"], "Single exact raw bundle member")
        with archive.open(regular[0]) as stream:
            copy_bounded(stream, tar_path, limits["max_tar_gzip_bytes"])
    tar_raw = tar_path.read_bytes()
    group_state["actual_tar_gzip"] = pins(tar_raw)
    record_state()
    require(len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"], "Actual raw tar.gz pin")
    group_state["original_bytes_verified"] = True
    record_state()
    write_new(work / "ZIP_INVENTORY.json", json_bytes(zip_inventory))
    unpacked = work / "ORIGINAL_BUNDLE.tar"
    with gzip.open(tar_path, "rb") as stream:
        uncompressed_size = copy_bounded(stream, unpacked, limits["max_total_uncompressed_bytes"])
    wanted = validator.expected_member_paths(case)
    members, inventory, seen = {}, [], set()
    with tarfile.open(unpacked, "r:") as archive:
        total, selected_total, count = 0, 0, 0
        for item in archive:
            count += 1
            require(count <= limits["max_tar_members"], "Tar member count")
            relative(item.name)
            require(item.name not in seen, "Duplicate tar member")
            seen.add(item.name)
            require(item.isfile() and not item.issparse() and not item.linkname, "Only regular nonsparse tar members")
            require(type(item.size) is int and item.size >= 0 and item.offset_data + item.size <= uncompressed_size, "Tar member bounds")
            total += item.size
            require(total <= limits["max_total_uncompressed_bytes"], "Tar declared data cap")
            inventory.append({"path": item.name, "bytes": item.size, "mode": item.mode, "type": "regular"})
            if item.name not in wanted:
                continue
            spec = wanted[item.name]
            cap = spec["max_bytes"]
            if spec.get("exact_bytes") is not None:
                require(item.size == spec["exact_bytes"], "Exact original member length")
            require(0 < item.size <= cap, "Selected original member cap")
            stream = archive.extractfile(item)
            require(stream is not None, "Missing regular member stream")
            with stream:
                data = bounded_read(stream, cap)
            require(len(data) == item.size, "Selected member truncated")
            selected_total += len(data)
            require(selected_total <= limits["max_selected_total_bytes"], "Selected aggregate cap")
            write_new(work / "members" / relative(item.name), data)
            members[item.name] = data
    write_new(work / "TAR_INVENTORY.json", json_bytes(inventory))
    require(set(members) == set(wanted), "Every exact selected original member required")
    verified = validator.validate_original_members(case, members)
    validation = {"status": "VERIFIED", "module_order": list(verified), "providers": verified,
        "selected_members": {name: pins(data) for name, data in members.items()},
        "selected_member_count": case["selected_member_count"], "original_stage_receipts": 3 * len(verified),
        "historical_context_provider_count": case["original_old_module_count"],
        "original_partition": case["original_partition"], "accepted_proof_processes": 0, "native_processes": 0}
    write_new(work / "VALIDATION.json", json_bytes(validation))
    group_state.update({"status": "VERIFIED_UNPUBLISHED", "selected_members_verified": True,
        "selected_member_count": case["selected_member_count"], "module_order": list(verified)})
    record_state()
    return members, verified, work

def tree_lookup(tree, path, cache):
    segments = list(relative(path).parts)
    for index, segment in enumerate(segments):
        if tree not in cache:
            cache[tree] = api_json("git/trees/" + tree)
            require(cache[tree].get("truncated") is False, "Complete tree metadata required")
        matches = [row for row in cache[tree]["tree"] if row["path"] == segment]
        require(len(matches) <= 1, "Duplicate actual tree path")
        if not matches:
            return None
        row = matches[0]
        if index == len(segments) - 1:
            return row
        require(row["type"] == "tree" and row["mode"] == "040000", "Non-tree path ancestor")
        tree = row["sha"]

def publish_blob(raw):
    result = api_json("git/blobs", "POST",
        {"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"})
    require(result["sha"] == pins(raw)["git_blob"], "Published blob SHA mismatch")
    return result["sha"]

def publish_files(parent, base_tree, files, message, prefix):
    rows, cache = [], {}
    for path, raw in sorted(files.items()):
        require(path.startswith(prefix + "/"), "Publication outside exact receiving prefix")
        relative(path)
        require(tree_lookup(base_tree, path, cache) is None, "Receiving publication would overwrite")
        rows.append({"path": path, "mode": "100644", "type": "blob", "sha": publish_blob(raw)})
    tree = api_json("git/trees", "POST", {"base_tree": base_tree, "tree": rows})
    request = {"message": message, "tree": tree["sha"], "parents": [parent]}
    number = len(STATE["publication_requests"])
    write_new(OUT / "publication" / (str(number) + "-commit-request.json"), json_bytes(request))
    commit = api_json("git/commits", "POST", request)
    require(re.fullmatch(r"[0-9a-f]{40}", commit.get("sha", "")) is not None, "Missing actual commit SHA")
    actual = api_json("git/commits/" + commit["sha"])
    require(actual["tree"]["sha"] == tree["sha"] and [p["sha"] for p in actual["parents"]] == [parent], "Actual publication ancestry")
    cache = {}
    for path, raw in files.items():
        leaf = tree_lookup(actual["tree"]["sha"], path, cache)
        require(leaf is not None and leaf["type"] == "blob" and leaf["mode"] == "100644" and
            leaf["sha"] == pins(raw)["git_blob"] and leaf["size"] == len(raw), "Actual receiving leaf metadata")
    write_new(OUT / "publication" / (str(number) + "-actual-commit.json"), json_bytes(actual))
    return actual

def publish_group(config, case, members, verified, work, parent):
    base = api_json("git/commits/" + parent)
    prefix = case["output_prefix"]
    files = {prefix + "/members/" + name: raw for name, raw in members.items()}
    for name in ("ORIGINAL_METADATA.json", "ZIP_INVENTORY.json", "TAR_INVENTORY.json", "VALIDATION.json"):
        files[prefix + "/" + name] = (work / name).read_bytes()
    files[prefix + "/CASE.json"] = (HERE / "cases" / case["case_id"] / "CASE.json").read_bytes()
    files[prefix + "/CUSTODY_AT_VERIFICATION.json"] = json_bytes(STATE["groups"][case["case_id"]])
    require(len(files) == case["selected_member_count"] + 6, "Exact per-group publication count")
    core = publish_files(parent, base["tree"]["sha"], files,
        "research: preserve exact accepted original members from " + case["case_id"], prefix)
    group_state = STATE["groups"][case["case_id"]]
    group_state["data_core_commit"] = core["sha"]
    record_state()
    print("R95_RECEIVE_TASK19_TASK26_GROUP_DATA " + json.dumps({"case": case["case_id"], "commit": core["sha"],
        "tree": core["tree"]["sha"]}), flush=True)
    origins = {}
    for role, name in case["shared_member_paths"].items():
        origins[role] = {"commit": core["sha"], "path": prefix + "/members/" + name,
            **pins(members[name]), "original_member": name}
    for provider in case["providers"]:
        for role, name in provider["member_paths"].items():
            origins[provider["module"] + "/" + role] = {"commit": core["sha"],
                "path": prefix + "/members/" + name, **pins(members[name]), "original_member": name}
    carrier = {"format": "immutable-git-members", "commit": core["sha"], "tree": core["tree"]["sha"], "members": origins}
    descriptor = {
        "schema": "p196-verified-original-modules-receiving-v2", "status": "VERIFIED",
        "case_id": case["case_id"], "purpose": case["purpose"], "module_order": list(verified),
        "original": case["original"], "original_partition": case["original_partition"],
        "original_source_packet_commit": case["original_source_packet_commit"],
        "providers": verified, "accepted_records": [row["accepted_record"] for row in case["providers"]],
        "full_public_types": {row["module"]: row["full_type"] for row in case["providers"]},
        "dependency_context_sha256": case["dependency_context_sha256"],
        "historical_context_provider_count": case["original_old_module_count"],
        "expected_old_objects": case["expected_old_objects"], "carrier": carrier,
        "case_origin": {"commit": core["sha"], "path": prefix + "/CASE.json", **pins(files[prefix + "/CASE.json"])},
        "receiver": {"head": actual_head(), "reviewed_source_commit": config["reviewed_source_commit"],
            "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
            "job": os.environ["GITHUB_JOB"]},
        "received_original_requests": 1, "receiver_archive_requests": 1,
        "prior_archive_tool_requests": 1, "combined_archive_transfers": 2,
        "prior_archive_tool_acquisition": case["prior_archive_tool_acquisition"],
        "transport_exception_origin": {"commit": config["reviewed_source_commit"],
            "path": PREFIX + "/TRANSPORT_EXCEPTION.json", **config["input_pins"]["TRANSPORT_EXCEPTION.json"]},
        "archive_accounting_scope": "received_original_requests is receiver-local; prior tool1 plus receiver1 is combined2",
        "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys": {module: None for module in verified}, "ref_mutations": 0,
        "selected_member_count": case["selected_member_count"], "original_stage_receipts": 3 * len(verified),
        "original196_status": "UNDECIDED",
        "qualification": "Portable custody of only the exact selected accepted modules. Historical contexts are retained; no failed or unattempted module is promoted."
    }
    raw = json_bytes(descriptor)
    write_new(work / "VERIFIED_ORIGINALS.json", raw)
    published = publish_files(core["sha"], core["tree"]["sha"],
        {prefix + "/VERIFIED_ORIGINALS.json": raw},
        "research: bind exact accepted original descriptor for " + case["case_id"], prefix)
    origin = {"commit": published["sha"], "path": prefix + "/VERIFIED_ORIGINALS.json", **pins(raw)}
    group_state.update({"status": "CLOSED_VERIFIED_PUBLISHED", "descriptor_origin": origin,
        "final_commit": published["sha"]})
    STATE["published_groups"].append({"case_id": case["case_id"], "descriptor_origin": origin,
        "module_order": list(verified), "data_core_commit": core["sha"]})
    record_state()
    print("R95_RECEIVE_TASK19_TASK26_GROUP_RESULT " + json.dumps(STATE["published_groups"][-1]), flush=True)
    return published["sha"]

def publish_batch(config, cases, parent):
    require(STATE["original_download_requests"] == 1 and len(STATE["published_groups"]) == 1, "Complete exact batch")
    require(all(row["status"] == "CLOSED_VERIFIED_PUBLISHED" and row["original_download_requests"] == 1
        for row in STATE["groups"].values()), "The original latch closed once")
    result = {"schema": "p196-verified-one-original-task19-task26-bundle-batch-v1", "status": "VERIFIED",
        "groups": STATE["published_groups"], "module_order": config["module_order"],
        "group_count": 1, "selected_module_count": 2, "selected_member_count": 17,
        "full_endpoint_count": sum(len(p["endpoints"]) for case in cases for p in case["providers"]),
        "original_stage_receipts": 6,
        "received_original_requests": 1, "receiver_archive_requests": 1,
        "prior_archive_tool_requests": 1, "combined_archive_transfers": 2,
        "prior_archive_tool_acquisition": cases[0]["prior_archive_tool_acquisition"],
        "transport_exception_origin": {"commit": config["reviewed_source_commit"],
            "path": PREFIX + "/TRANSPORT_EXCEPTION.json", **config["input_pins"]["TRANSPORT_EXCEPTION.json"]},
        "archive_accounting_scope": "received_original_requests is receiver-local; prior tool1 plus receiver1 is combined2",
        "native_processes": 0, "accepted_proof_processes": 0, "ref_mutations": 0,
        "task19_task26_accepted_provider_modules": [p["module"] for case in cases if case["case_id"] ==
            "run-52289908648" for p in case["providers"]],
        "qualification": "Receiving does not activate any future native selection or widen its import closure."}
    base = api_json("git/commits/" + parent)
    raw = json_bytes(result)
    write_new(OUT / "VERIFIED_BATCH.json", raw)
    final = publish_files(parent, base["tree"]["sha"],
        {config["output_prefix"] + "/VERIFIED_BATCH.json": raw},
        "research: seal the accepted Task19 and Task26 objects from the authorized additional bundle transfer", config["output_prefix"])
    STATE.update({"status": "CLOSED_VERIFIED_PUBLISHED", "final_commit": final["sha"],
        "batch_origin": {"commit": final["sha"], "path": config["output_prefix"] + "/VERIFIED_BATCH.json", **pins(raw)}})
    record_state()
    print("R95_RECEIVE_TASK19_TASK26_RESULT " + json.dumps({"status": STATE["status"], "final_commit": final["sha"],
        "tree": final["tree"]["sha"], "batch_origin": STATE["batch_origin"], "groups": STATE["published_groups"],
        "original_requests": 1, "prior_archive_tool_requests": 1, "combined_archive_transfers": 2,
        "native_processes": 0, "ref_mutations": 0}), flush=True)

def interrupted(signum, frame):
    raise RuntimeError("Receiving interrupted by signal " + str(signum) + "; no retry")

def main():
    require(len(sys.argv) == 2 and sys.argv[1] == "receive", "One receiving command only")
    require(not OUT.exists() and not OUT.is_symlink(), "Existing receiving directory; no retry")
    OUT.mkdir()
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    try:
        config = parse(CONFIG.read_bytes())
        head = actual_head()
        cases, validator = review_gate(config, head)
        STATE.update({"status": "ARMED", "receiver_head": head, "groups": {
            row["case_id"]: {"status": "UNREQUESTED0", "original": row["original"],
                "original_download_requests": 0, "prior_archive_tool_requests": 1,
                "combined_archive_transfer_limit": 2, "original_bytes_verified": False,
                "selected_members_verified": False} for row in cases}})
        record_state()
        parent = head
        for case in cases:
            STATE["current_case"] = case["case_id"]
            record_state()
            members, verified, work = receive(case, validator)
            parent = publish_group(config, case, members, verified, work, parent)
        publish_batch(config, cases, parent)
    except BaseException as error:
        group = STATE["groups"].get(STATE.get("current_case"))
        if group is not None and group["status"] != "CLOSED_VERIFIED_PUBLISHED":
            if group["original_download_requests"] == 0:
                group["status"] = "FAILED_BEFORE_ORIGINAL_REQUEST"
            elif group["selected_members_verified"]:
                group["status"] = "CLOSED_VERIFIED_PUBLICATION_INCOMPLETE"
            elif group["original_bytes_verified"]:
                group["status"] = "CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED"
            else:
                group["status"] = "UNKNOWN_NO_RETRY"
            work = OUT / STATE["current_case"]
            for name, key in (("ORIGINAL_ARTIFACT.zip", "retained_zip"), ("ORIGINAL_BUNDLE.tar.gz", "retained_tar_gzip")):
                path = work / name
                if path.is_file():
                    group[key] = pins(path.read_bytes())
        STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"
        STATE["failure_type"] = type(error).__name__
        STATE["failure"] = str(error) if isinstance(error, RuntimeError) else "Receiving failed; exact local evidence retained"
        record_state()
        print("R95_RECEIVE_TASK19_TASK26_FAILED " + json.dumps(STATE), flush=True)
        raise SystemExit(1)

if __name__ == "__main__":
    main()
