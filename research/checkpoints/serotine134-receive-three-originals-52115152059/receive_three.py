#!/usr/bin/env python3
"""Receive one exact original bundle and publish three accepted module carriers.
No Lean, proof checker, terminal/log endpoint or ref mutation is invoked.
Original transfer and immutable publication are separate one-attempt operations.
"""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, importlib.util, io, json, os, re, signal, stat
import subprocess, sys, tarfile, urllib.error, urllib.parse, urllib.request, zipfile

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
OUT = Path(os.environ["RUNNER_TEMP"]) / "r134-receive-three-originals"
REPO = "taco-jpg/p196-algorithm"
PREFIX = "research/checkpoints/serotine134-receive-three-originals-52115152059"
CONFIG = HERE / "RECEIVE_PLAN.json"
TOKEN = os.environ.get("GITHUB_TOKEN", "")
SAFE_HEADERS = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
    "User-Agent": "p196-exact-three-original-receiving"}
STATE = {"status": "PREPARED", "original_download_requests": 0, "native_processes": 0,
    "accepted_proof_replays": 0, "ref_mutations": 0, "original_bytes_verified": False,
    "selected_members_verified": False, "publication_requests": []}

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
        suffix in ("actions/artifacts/17978452969", "actions/artifacts/17978452969/zip",
            "actions/runs/52115152059", "actions/runs/52115152059/jobs?filter=all&per_page=100"))
    require((method == "GET" and read_ok) or
        (method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")), "Forbidden API operation")
    require(not original_redirect or (method == "GET" and suffix == "actions/artifacts/17978452969/zip"), "Unexpected redirect permission")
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
    require(config["schema"] == "p196-single-original-three-receiver-plan-v1" and
        config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE", "Unarmed receiving plan")
    require(config["repository"] == REPO and config["branch"] == "research/serotine95-affine-nine-consumers-r1-native-20261224", "Repository/branch scope")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Push-only attempt1")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == config["branch"], "Execution repository/branch")
    require(os.environ.get("GITHUB_SHA") == head and TOKEN, "Checkout/head/token")
    require(config["original_download_limit"] == 1 and config["automatic_retry"] is False and config["forbidden_ref_mutation"] is True, "One-shot boundary")
    require(config["native_processes"] == config["accepted_proof_replays"] == 0, "Data-only receiving")
    commit = api_json("git/commits/" + head)
    require([row["sha"] for row in commit["parents"]] == [config["activation_base"]], "Exact activation parent")
    source = config["reviewed_source_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", source or "") is not None, "Actual reviewed source required")
    receiver_raw = (HERE / "receive_three.py").read_bytes()
    restorer_raw = (HERE / "restore_received_git3.py").read_bytes()
    workflow_raw = (ROOT / relative(config["workflow_path"])).read_bytes()
    require(sha(workflow_raw) == config["workflow_sha256"], "Frozen workflow pin")
    for name, raw in (("receive_three.py", receiver_raw), ("restore_received_git3.py", restorer_raw)):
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
        require(report["schema"] == "p196-original-three-receiver-control-review-v1" and report["status"] == "PASS", "Current report schema/status")
        require(report["source_commit"] == source and report["checks_failed"] == 0 and report["checks_passed"] > 0, "Current report identity/checks")
        require(report["receiver_sha256"] == sha(receiver_raw) and report["restorer_sha256"] == sha(restorer_raw), "Both programs reviewed")
        require(report["workflow_sha256"] == sha(workflow_raw) and report["prepared_plan_sha256"] == sha(prepared), "Plan/workflow reviewed")
        require(report["reviewer"] != "R134 / verification_access", "Author cannot supply an independent control")
        reviewers.add(report["reviewer"])
    require(len(reviewers) == 2, "Distinct Root and independent controls")
    for name, pin in config["input_pins"].items():
        path = HERE / relative(name)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == pin["bytes"], "Input file metadata")
        require(pins(path.read_bytes()) == pin, "Complete input file pin")
    require(pins(restorer_raw) == config["restorer_pin"], "Shared validator source pin")
    expected = parse((HERE / "EXTRA_PROVIDER_RESTORATION_PLAN.json").read_bytes())
    union = parse((HERE / "PROVIDER_UNION.json").read_bytes())
    require(expected["original"] == config["original"] and expected["status"] == "PREPARED_AWAITING_VERIFIED_RECEIVING", "Exact expected original")
    require(expected["carrier"] is None and expected["shared_members"] is None and expected["descriptor_origin"] is None, "No prior receiving claim")
    saved = parse((HERE / "SAVED_PARTIAL_ACCEPTANCES.json").read_bytes())
    access = parse((HERE / "SAVED_ORIGINAL_ACCESS.json").read_bytes())
    scope = parse((HERE / "SAVED_FROZEN_SCOPE.json").read_bytes())
    metadata = parse((HERE / "SAVED_ARTIFACT_METADATA.json").read_bytes())
    require(saved["status"] == "TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT" and saved["checks_passed"] == 414 and saved["checks_failed"] == 0, "Saved parsed partial acceptance")
    require(saved["identity"] == {key: config["original"][key] for key in ("head", "run_id", "job_id", "run_attempt")}, "Saved original identity")
    require(saved["original_full_receipts"] == [row["accepted_record"] for row in expected["providers"]] and saved["partition"] == expected["original_partition"], "Exact selected original records/partition")
    require(access["archive_requests"] == 0 and access["original_terminal"]["state"] == access["saved_parser"]["state"] == "CLOSED_SPENT1", "Preserved original custody")
    require(access["original_terminal"]["pin"] == expected["original_terminal_pin"], "Original terminal pin only")
    require(scope["source_commit"] == expected["original_source_packet_commit"], "Original source packet")
    require([row["module"] for row in scope["targets"][:3]] == [row["module"] for row in expected["providers"]], "Original selected prefix")
    candidates = [row for row in metadata["artifacts"] if row["id"] == config["original"]["artifact_id"]]
    require(len(candidates) == 1 and candidates[0]["digest"] == "sha256:" + config["original"]["zip_sha256"], "Saved archive metadata")
    spec = importlib.util.spec_from_file_location("verified_git3_data", HERE / "restore_received_git3.py")
    validator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(validator)
    validator.expected_member_paths(expected)
    return expected, union, validator

def verify_original_metadata(config):
    original = config["original"]
    artifact = api_json("actions/artifacts/17978452969")
    run = api_json("actions/runs/52115152059")
    jobs = api_json("actions/runs/52115152059/jobs?filter=all&per_page=100")
    selected = [row for row in jobs["jobs"] if row["id"] == original["job_id"]]
    require(artifact["id"] == original["artifact_id"] == 17978452969 and artifact["name"] == original["artifact_name"] and artifact["expired"] is False, "Original artifact identity")
    require(artifact["size_in_bytes"] == original["zip_bytes"] and artifact["digest"] == "sha256:" + original["zip_sha256"], "Original ZIP identity")
    require(artifact["workflow_run"]["id"] == original["run_id"] and artifact["workflow_run"]["head_sha"] == original["head"], "Artifact original head")
    require(run["id"] == original["run_id"] == 52115152059 and run["head_sha"] == original["head"] and run["run_attempt"] == original["run_attempt"] == 1, "Original run identity")
    require(run["status"] == "completed" and run["conclusion"] == "failure", "Preserved partial native run")
    require(len(selected) == 1 and selected[0]["run_id"] == original["run_id"] and selected[0]["status"] == "completed" and selected[0]["conclusion"] == "failure", "Original job identity")
    result = {"artifact": artifact, "run": run, "job": selected[0]}
    write_new(OUT / "ORIGINAL_METADATA.json", json_bytes(result))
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

def receive(config, expected, union, validator):
    original, limits = config["original"], config["limits"]
    verify_original_metadata(config)
    STATE.update({"status": "IN_FLIGHT", "original": original, "original_download_requests": 1,
        "receiver_head": actual_head()})
    record_state()
    archive_path = OUT / "ORIGINAL_ARTIFACT.zip"
    # This single /zip call is the only original-archive request. No fallback/retry.
    with api("actions/artifacts/17978452969/zip", original_redirect=True) as stream:
        copy_bounded(stream, archive_path, limits["max_zip_bytes"])
    raw = archive_path.read_bytes()
    STATE.update({"status": "RECEIVED_VERIFYING", "actual_zip": pins(raw)})
    record_state()
    require(len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"], "Actual original ZIP pin")
    zip_inventory = []
    tar_path = OUT / "ORIGINAL_BUNDLE.tar.gz"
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
    STATE["actual_tar_gzip"] = pins(tar_raw)
    record_state()
    require(len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"], "Actual raw tar.gz pin")
    STATE["original_bytes_verified"] = True
    record_state()
    write_new(OUT / "ZIP_INVENTORY.json", json_bytes(zip_inventory))
    unpacked = OUT / "ORIGINAL_BUNDLE.tar"
    with gzip.open(tar_path, "rb") as stream:
        uncompressed_size = copy_bounded(stream, unpacked, limits["max_total_uncompressed_bytes"])
    wanted = validator.expected_member_paths(expected)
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
            cap = limits["max_object_bytes"] if wanted[item.name] == "object" else limits["max_metadata_bytes"]
            require(0 < item.size <= cap, "Selected original member cap")
            stream = archive.extractfile(item)
            require(stream is not None, "Missing regular member stream")
            with stream:
                data = bounded_read(stream, cap)
            require(len(data) == item.size, "Selected member truncated")
            selected_total += len(data)
            require(selected_total <= limits["max_selected_total_bytes"], "Selected aggregate cap")
            write_new(OUT / "members" / relative(item.name), data)
            members[item.name] = data
    write_new(OUT / "TAR_INVENTORY.json", json_bytes(inventory))
    require(set(members) == set(wanted), "All24 selected original members required")
    verified = validator.validate_original_members(expected, members, union)
    validation = {"status": "VERIFIED", "module_order": list(verified), "providers": verified,
        "selected_members": {name: pins(data) for name, data in members.items()},
        "selected_member_count": 24, "original_stage_receipts": 9,
        "base_provider_count": 91, "result_provider_count": 94,
        "original_partition": expected["original_partition"], "accepted_proof_processes": 0, "native_processes": 0}
    write_new(OUT / "VALIDATION.json", json_bytes(validation))
    STATE.update({"status": "VERIFIED_UNPUBLISHED", "selected_members_verified": True,
        "selected_member_count": 24, "module_order": list(verified)})
    record_state()
    return members, verified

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

def publish(config, expected, members, verified):
    head = actual_head()
    base = api_json("git/commits/" + head)
    prefix = config["output_prefix"]
    files = {prefix + "/members/" + name: raw for name, raw in members.items()}
    for name in ("CUSTODY.json", "ORIGINAL_METADATA.json", "ZIP_INVENTORY.json", "TAR_INVENTORY.json", "VALIDATION.json"):
        files[prefix + "/" + name] = (OUT / name).read_bytes()
    require(len(files) == 29, "Exact core file count")
    core = publish_files(head, base["tree"]["sha"], files,
        "research: preserve exactly three accepted original module carriers", prefix)
    STATE["data_core_commit"] = core["sha"]
    record_state()
    print("R134_RECEIVE3_DATA_CORE " + json.dumps({"commit": core["sha"], "tree": core["tree"]["sha"]}), flush=True)
    origins = {}
    for role, name in expected["shared_member_paths"].items():
        origins[role] = {"commit": core["sha"], "path": prefix + "/members/" + name,
            **pins(members[name]), "original_member": name}
    for provider in expected["providers"]:
        for role, name in provider["member_paths"].items():
            origins[provider["module"] + "/" + role] = {"commit": core["sha"],
                "path": prefix + "/members/" + name, **pins(members[name]), "original_member": name}
    carrier = {"format": "immutable-git-members", "commit": core["sha"], "tree": core["tree"]["sha"], "members": origins}
    descriptor = {
        "schema": "p196-verified-original-modules-receiving-v1", "status": "VERIFIED",
        "module_order": list(verified), "original": expected["original"],
        "original_terminal": expected["original_terminal_pin"],
        "original_partition": expected["original_partition"],
        "original_source_packet_commit": expected["original_source_packet_commit"],
        "providers": verified, "accepted_records": [row["accepted_record"] for row in expected["providers"]],
        "dependency_context_sha256": expected["dependency_context_sha256"],
        "base_union_pin": expected["base_union_pin"], "carrier": carrier,
        "receiver": {"head": head, "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "job": os.environ["GITHUB_JOB"]},
        "received_original_requests": 1, "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys": {module: None for module in verified}, "ref_mutations": 0,
        "selected_member_count": 24, "original_stage_receipts": 9, "original196_status": "UNDECIDED",
        "qualification": "Portable custody of only the three already accepted modules; no failed/unattempted module is promoted."
    }
    descriptor_raw = json_bytes(descriptor)
    write_new(OUT / "VERIFIED_NEW3.json", descriptor_raw)
    published_descriptor = publish_files(core["sha"], core["tree"]["sha"],
        {prefix + "/VERIFIED_NEW3.json": descriptor_raw},
        "research: bind immutable three-module receiving descriptor", prefix)
    descriptor_origin = {"commit": published_descriptor["sha"], "path": prefix + "/VERIFIED_NEW3.json", **pins(descriptor_raw)}
    STATE["descriptor_origin"] = descriptor_origin
    record_state()
    ready = parse(json_bytes(expected))
    ready["status"] = "VERIFIED_RECEIVED_MEMBERS"
    ready["carrier"] = carrier
    ready["descriptor_origin"] = descriptor_origin
    ready["shared_members"] = {role: origins[role] for role in ready["shared_member_paths"]}
    for provider in ready["providers"]:
        provider["members"] = {role: origins[provider["module"] + "/" + role] for role in provider["member_paths"]}
    ready["qualification"] = "Verified original three-module Git custody. This installer plan performs no original acquisition or accepted proof replay."
    ready_raw = json_bytes(ready)
    write_new(OUT / "EXTRA_PROVIDER_RESTORATION_PLAN.json", ready_raw)
    old_source = (HERE / "restore_received_git3.py").read_bytes()
    old_line = "PLAN_PIN = " + json.dumps(pins((HERE / "EXTRA_PROVIDER_RESTORATION_PLAN.json").read_bytes()), separators=(",", ":"))
    new_line = "PLAN_PIN = " + json.dumps(pins(ready_raw), separators=(",", ":"))
    text = old_source.decode("utf-8")
    require(text.count(old_line + "\n") == 1, "Single prepared plan pin literal")
    bound_source = text.replace(old_line + "\n", new_line + "\n", 1).encode("utf-8")
    require(bound_source.decode("utf-8").replace(new_line + "\n", old_line + "\n", 1).encode("utf-8") == old_source, "Exact installer pin inverse")
    write_new(OUT / "restore_received_git3.py", bound_source)
    binding = {"schema": "p196-received-git3-plan-pin-binding-v1", "status": "EXACT_ONE_LITERAL_BINDING",
        "prepared_source": pins(old_source), "bound_source": pins(bound_source),
        "prepared_plan": pins((HERE / "EXTRA_PROVIDER_RESTORATION_PLAN.json").read_bytes()),
        "bound_plan": pins(ready_raw), "before": old_line, "after": new_line,
        "inverse_equal": True, "all_other_program_bytes_unchanged": True,
        "descriptor_origin": descriptor_origin, "actual_source_origin": None,
        "qualification": "The enclosing SIX control must bind the actual returned final commit and complete bound source/plan pins before any restoration."}
    binding_raw = json_bytes(binding)
    write_new(OUT / "RESTORER_BINDING.json", binding_raw)
    final = publish_files(published_descriptor["sha"], published_descriptor["tree"]["sha"],
        {prefix + "/EXTRA_PROVIDER_RESTORATION_PLAN.json": ready_raw,
         prefix + "/restore_received_git3.py": bound_source, prefix + "/RESTORER_BINDING.json": binding_raw},
        "research: bind received original3 plan to the unchanged installer logic", prefix)
    STATE.update({"status": "CLOSED_VERIFIED_PUBLISHED", "final_commit": final["sha"],
        "plan_origin": {"commit": final["sha"], "path": prefix + "/EXTRA_PROVIDER_RESTORATION_PLAN.json", **pins(ready_raw)},
        "restorer_origin": {"commit": final["sha"], "path": prefix + "/restore_received_git3.py", **pins(bound_source)}})
    record_state()
    print("R134_RECEIVE3_RESULT " + json.dumps({"status": STATE["status"], "data_core": core["sha"],
        "descriptor_origin": descriptor_origin, "final_commit": final["sha"], "tree": final["tree"]["sha"],
        "plan_origin": STATE["plan_origin"], "restorer_origin": STATE["restorer_origin"],
        "original_requests": 1, "native_processes": 0, "ref_mutations": 0}), flush=True)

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
        expected, union, validator = review_gate(config, head)
        STATE.update({"status": "ARMED", "receiver_head": head, "original": config["original"]})
        record_state()
        members, verified = receive(config, expected, union, validator)
        publish(config, expected, members, verified)
    except BaseException as error:
        if STATE["original_download_requests"] == 0:
            STATE["status"] = "FAILED_BEFORE_ORIGINAL_REQUEST"
        elif STATE["selected_members_verified"]:
            STATE["status"] = "CLOSED_VERIFIED_PUBLICATION_INCOMPLETE"
        elif STATE["original_bytes_verified"]:
            STATE["status"] = "CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED"
        else:
            STATE["status"] = "UNKNOWN_NO_RETRY"
        for name, key in (("ORIGINAL_ARTIFACT.zip", "retained_zip"), ("ORIGINAL_BUNDLE.tar.gz", "retained_tar_gzip")):
            path = OUT / name
            if path.is_file():
                STATE[key] = pins(path.read_bytes())
        STATE["failure_type"] = type(error).__name__
        STATE["failure"] = str(error) if isinstance(error, RuntimeError) else "Receiving failed; exact local evidence retained"
        record_state()
        print("R134_RECEIVE3_FAILED " + json.dumps(STATE), flush=True)
        raise SystemExit(1)

if __name__ == "__main__":
    main()
