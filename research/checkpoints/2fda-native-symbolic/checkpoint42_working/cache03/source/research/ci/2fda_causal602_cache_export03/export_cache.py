#!/usr/bin/env python3
"""Data-only export of twenty already-verified objects from one exact Actions cache.

No project module is imported and no subprocess, compiler, verifier, replay,
solver, or proof audit is invoked. Every result has acceptance_delta == 0.
"""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import os
import re
import stat
import sys
import time
import traceback
import zlib

CI = "research/ci/2fda_causal602_cache_export03"
BRANCH = "refs/heads/research/2fda-causal602-cache-export03"
VERIFICATION_CACHE_KEY = ("lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
                          "92af573a93dc23479019fd189ca711318fb086a1-51571338698-1")
CACHE_KEY = ("lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
             "956673006f6631300d7d53b51decefbb4aa0258f-51727637628-1")
OUTPUT_NAME = "p196-causal602-cache-export03"
MAX_OBJECT = 64 * 1024**2
MAX_TRACE = 16 * 1024**2
MAX_LEDGER = 4 * 1024**2
MAX_SOURCE = 1024**2
MAX_REPORT = 8 * 1024**2
MAX_RAW_EXPORT = 256 * 1024**2
MAX_TRANSPORT = 128 * 1024**2
CHUNK_BYTES = 1536 * 1024
MIN_FREE_BEFORE_CACHE = 6 * 1024**3
MIN_FREE_BEFORE_EXPORT = 512 * 1024**2
SEEN = {}
ABSENT = set()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def byte_pin(data):
    return {"bytes": len(data), "sha256": digest(data),
            "git_blob_sha1_computed": blob_id(data)}


def safe_relative(value):
    require(isinstance(value, str), "Path is not text")
    p = PurePosixPath(value)
    require(value and p.parts and not p.is_absolute() and ".." not in p.parts
            and "." not in p.parts and "\\" not in value and p.as_posix() == value,
            "Unsafe relative path: " + repr(value))
    return p


def signature(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_mode)


def check_directory(path):
    s = path.lstat()
    require(stat.S_ISDIR(s.st_mode) and not path.is_symlink(),
            "Not a regular directory: " + str(path))


def checked_path(base, relative):
    p = safe_relative(relative)
    check_directory(base)
    current = base
    for part in p.parts[:-1]:
        current = current / part
        check_directory(current)
    return current / p.name


def read_file(base, relative, limit, optional=False):
    path = checked_path(base, relative)
    try:
        before = path.lstat()
    except FileNotFoundError:
        require(optional, "Required file absent: " + str(path))
        ABSENT.add(str(path))
        return None
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink(),
            "Not a regular file: " + str(path))
    require(0 <= before.st_size <= limit, "Input size bound exceeded: " + str(path))
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(signature(os.fstat(fd)) == signature(before), "Input changed before read")
        chunks, total = [], 0
        while True:
            b = os.read(fd, 1024 * 1024)
            if not b:
                break
            total += len(b)
            require(total <= limit, "Input grew beyond bound")
            chunks.append(b)
        require(signature(os.fstat(fd)) == signature(before), "Input changed during read")
    finally:
        os.close(fd)
    after = path.lstat()
    data = b"".join(chunks)
    require(signature(after) == signature(before) and len(data) == before.st_size,
            "Input identity changed: " + str(path))
    meta = dict(byte_pin(data), mode=stat.S_IMODE(before.st_mode),
                device=before.st_dev, inode=before.st_ino,
                mtime_ns=before.st_mtime_ns, ctime_ns=before.st_ctime_ns)
    previous = SEEN.get(str(path))
    require(previous is None or previous["meta"] == meta, "Repeated input read differs")
    SEEN[str(path)] = {"base": str(base), "relative": relative,
                       "limit": limit, "meta": meta}
    return data


def recheck_inputs():
    baseline = dict(SEEN)
    for path, row in baseline.items():
        read_file(Path(row["base"]), row["relative"], row["limit"])
        require(SEEN[path] == row, "Original input changed before export")
    for path in sorted(ABSENT):
        require(not os.path.lexists(path), "Previously absent trace appeared: " + path)
    return {"file_count": len(baseline), "absent_trace_count": len(ABSENT),
            "all_hashes_identities_modes_unchanged": True}


def unique_pairs(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "Duplicate JSON key: " + str(key))
        out[key] = value
    return out


def parse_json(data):
    return json.loads(data, object_pairs_hook=unique_pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          ValueError("Nonfinite JSON constant: " + value)))


def pinned_file(base, row, limit):
    data = read_file(base, row["path"], limit)
    require(len(data) == row["bytes"] and digest(data) == row["sha256"]
            and blob_id(data) == row["blob"], "Pinned input mismatch: " + row["path"])
    return data


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()


def ensure_directory(root, relative):
    current = root
    check_directory(current)
    for part in safe_relative(relative).parts:
        current = current / part
        try:
            current.mkdir(mode=0o700)
        except FileExistsError:
            check_directory(current)
    return current


def put(root, relative, data):
    p = safe_relative(relative)
    if len(p.parts) > 1:
        ensure_directory(root, PurePosixPath(*p.parts[:-1]).as_posix())
    path = root.joinpath(*p.parts)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o444)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(data)
            stream.flush()
        os.fsync(fd)
        os.fchmod(fd, 0o444)
    finally:
        os.close(fd)
    require(path.read_bytes() == data and stat.S_IMODE(path.lstat().st_mode) == 0o444,
            "Export readback mismatch: " + str(path))
    return dict(byte_pin(data), path=relative, mode=0o444)


def put_json(root, relative, value):
    return put(root, relative, json_bytes(value))


def roots(create):
    workspace_given = Path(os.environ["GITHUB_WORKSPACE"])
    workspace = workspace_given.resolve(strict=True)
    require(workspace_given.absolute() == workspace and not workspace_given.is_symlink(),
            "Workspace must resolve without a symlink")
    temp_given = Path(os.environ["RUNNER_TEMP"])
    temp = temp_given.resolve(strict=True)
    require(temp_given.absolute() == temp and not temp_given.is_symlink(),
            "Runner temporary root must resolve without a symlink")
    check_directory(workspace)
    check_directory(temp)
    out = temp / OUTPUT_NAME
    require(not out.is_symlink(), "Output is a symlink")
    require(out.resolve(strict=False).is_relative_to(temp), "Output leaves runner temporary root")
    if create:
        out.mkdir(mode=0o700, exist_ok=False)
    else:
        check_directory(out)
        require(out.resolve(strict=True) == out, "Output resolution changed")
    return workspace, out


def environment():
    require(__debug__, "Optimized Python is not allowed")
    require(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm",
            "Wrong repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the new branch push is allowed")
    require(os.environ.get("GITHUB_REF") == BRANCH, "Wrong new data branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "A workflow rerun is not allowed")
    require(os.environ.get("RUNNER_OS") == "Linux" and os.environ.get("RUNNER_ARCH") == "X64",
            "Original Linux x86_64 platform required")
    source = os.environ.get("GITHUB_SHA", "")
    run = os.environ.get("GITHUB_RUN_ID", "")
    require(re.fullmatch(r"[0-9a-f]{40}", source) is not None and run.isdecimal(),
            "Invalid original run identity")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    event_parent = event_path.parent.resolve(strict=True)
    require(event_path.absolute() == event_parent / event_path.name
            and not event_path.is_symlink(), "Event path is not canonical")
    event_raw = read_file(event_parent, event_path.name, MAX_REPORT)
    event = parse_json(event_raw)
    require(event["repository"]["full_name"] == "taco-jpg/p196-algorithm"
            and event["repository"]["default_branch"] == "main",
            "Default-branch cache visibility contract differs")
    require(event["ref"] == BRANCH and event["after"] == source,
            "Push event identity mismatch")
    return {"source_commit": source, "run_id": run, "run_attempt": 1,
            "event": "push", "ref": BRANCH, "repository": "taco-jpg/p196-algorithm",
            "observed_default_branch": "main",
            "event_file": byte_pin(event_raw),
            "runner_os": "Linux", "runner_arch": "X64"}


def validate_later_transport(pins, controls):
    """Bind later cached bytes separately from original full92 verification."""
    t = pins["cache_transport"]
    require(t["authority"] == "TRANSPORT_ONLY_NOT_NEW_VERIFICATION"
            and t["run_id"] == 51727637628 and t["attempt"] == 1
            and t["verify_job_id"] == 159927238349
            and t["source_commit"] == "956673006f6631300d7d53b51decefbb4aa0258f"
            and t["lean_tree"] == "e46e6f8d1af0c5660dfa3c001c8f0dbaf1f13ab6",
            "Later transport scope differs")
    run = parse_json(controls["transport_run"])
    require(run["id"] == t["run_id"] and run["run_attempt"] == t["attempt"]
            and run["workflow_id"] == 388054124
            and run["head_sha"] == t["source_commit"]
            and run["head_branch"] == "main" and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Later successful main transport run differs")
    jobs = parse_json(controls["transport_jobs"])["jobs"]
    verify = [j for j in jobs if j["id"] == t["verify_job_id"]]
    require(len(verify) == 1 and verify[0]["name"] == "verify"
            and verify[0]["status"] == "completed"
            and verify[0]["conclusion"] == "success",
            "Later transport verify job differs")
    require(pins["cache"]["transport_run_id"] == t["run_id"]
            and pins["cache"]["transport_attempt"] == t["attempt"]
            and pins["cache"]["transport_verify_job"] == t["verify_job_id"]
            and pins["cache"]["saved_source_commit"] == t["source_commit"],
            "Restore key provenance differs from later transport run")
    log = controls["transport_job_log"]
    require(("Cache saved with key: " + CACHE_KEY).encode() in log,
            "Later exact-key save is absent from original log")
    require(b"0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in log
            and b"ALL CHECKS PASSED (changed files only, against ff568744dc8222332959f770de02783b0573f067)" in log,
            "Later transport verification scope differs")
    commit = parse_json(controls["transport_commit"])
    tree = parse_json(controls["transport_root_tree"])
    require(commit["sha"] == t["source_commit"]
            and commit["tree"]["sha"] == t["source_tree"] == tree["sha"]
            and tree["truncated"] is False, "Later transport source tree differs")
    lean = [x for x in tree["tree"] if x["path"] == "lean"]
    require(len(lean) == 1 and lean[0]["mode"] == "040000"
            and lean[0]["type"] == "tree" and lean[0]["sha"] == t["lean_tree"],
            "Later complete Lean tree differs from the pinned source parent")
    prior = parse_json(controls["prior_export_result"])
    require(prior["run"]["run_id"] == "51756332352"
            and prior["run"]["source_commit"] == "8af8efc307e81794c60115101afe61eeddf6a56a"
            and prior["status"] == "DATA_EXPORT_FAILED_NOT_ADMITTED"
            and prior["acceptance_delta"] == 0 and prior["exported_modules"] == []
            and prior["module_observations"] == []
            and prior["cache_restore"]["outcome"] == "failure"
            and prior["cache_restore"]["primary_key"] == VERIFICATION_CACHE_KEY
            and prior["cache_restore"]["hit"] == ""
            and prior["cache_restore"]["matched_key"] == "",
            "Original exact92 cache-miss outcome differs")
    require(pins["prior_export"]["original_run_id"] == 51756332352
            and pins["prior_export"]["never_restarted"] is True,
            "Separate failed-export history differs")


def validate_prior_export02(pins, controls):
    """Bind the failed original02 and its limited independent assessment."""
    previous = pins["prior_export02"]
    result = parse_json(controls["prior_export02_result"])
    binding = parse_json(controls["prior_export02_terminal_binding"])
    assessment = parse_json(controls["prior_export02_assessment"])
    require(result["run"]["source_commit"] == previous["source_commit"]
            == "69529d3568cd8cc8805ebe2e12e33116a9f2097f"
            and result["run"]["run_id"] == str(previous["run_id"]) == "51760202535"
            and result["run"]["run_attempt"] == previous["attempt"] == 1
            and result["status"] == "DATA_EXPORT_FAILED_NOT_ADMITTED"
            and result["acceptance_delta"] == 0 and result["exported_modules"] == []
            and result["module_observations"] == [],
            "Original02 failed outcome differs")
    restore = result["cache_restore"]
    require(restore["outcome"] == "success" and restore["hit"] == "true"
            and restore["primary_key"] == restore["matched_key"] == CACHE_KEY,
            "Original02 exact cache hit differs")
    require(binding["source_commit"] == previous["source_commit"]
            and binding["run_id"] == previous["run_id"]
            and binding["job_id"] == previous["job_id"] == 160013382620
            and binding["status"] == "ORIGINAL_FAILED_DATA_EXPORT_NO_ADMISSION"
            and binding["result"] == previous["result"],
            "Original02 terminal binding differs")
    require(assessment["schema"] == "p196.causal602.cache-export02-limited-original-failure-independent-review.v1"
            and assessment["status"] == "PASS_LIMITED_ORIGINAL_FAILURE_BINDING_NOT_ADMITTED"
            and assessment["original_records"]["result"] == previous["result"]
            and assessment["reviewed_exporter"]["source"] == previous["source"]
            and assessment["findings"] == [],
            "Original02 limited independent assessment differs")
    require(assessment["conclusion"]["exported_modules"] == 0
            and assessment["conclusion"]["acceptance_delta"] == 0
            and assessment["independent_packet_checks"]["boundary_key_absent"] is True
            and assessment["independent_packet_checks"]["ledger_entries"] == 48
            and assessment["independent_packet_checks"]["selected_modules_with_a_ledger_entry"] == [],
            "Original02 observation scope differs")
    require(previous["never_restarted"] is True
            and previous["old_source_and_outcome_unchanged"] is True
            and previous["boundary_observed_fingerprint_status"] == "UNKNOWN",
            "Original02 preservation contract differs")
    require(pins["ledger_policy"] == {
        "fingerprint_authority": "ORIGINAL_SUCCESSFUL_FULL92_REPORT",
        "all_twenty_plus_boundary_observed_fingerprints_required": True,
        "accepted_A120Base_raw_sha_required": True,
        "absent_key": "DIAGNOSTIC_ONLY_AFTER_EXACT_ORIGINAL_FINGERPRINT_MATCH",
        "present_key": "MUST_EQUAL_ORIGINAL_KEY_INCLUDING_REJECTION_OF_NULL",
        "membership_test": "module in ledger",
        "cache_or_ledger_mutation": False},
        "Reviewed ledger policy differs")


def static_context(workspace):
    self_raw = read_file(workspace, CI + "/export_cache.py", MAX_SOURCE)
    require(digest(self_raw) == os.environ["EXPORTER_SHA256"], "Exporter hash mismatch")
    pins_raw = read_file(workspace, CI + "/pins.json", MAX_SOURCE)
    require(digest(pins_raw) == os.environ["PINS_SHA256"], "Pins hash mismatch")
    pins = parse_json(pins_raw)
    require(pins["schema"] == "p196.causal602.exact-cache20.pins.v3"
            and pins["module_count"] == 20 and pins["acceptance_delta"] == 0,
            "Unexpected export scope")
    require(pins["cache"]["key"] == CACHE_KEY and pins["cache"]["path"] == "lean/.lake"
            and pins["cache"]["saved_head_branch"] == "main"
            and pins["cache"]["restore_keys"] == [], "Cache identity differs")
    require(pins["parent"]["commit"] == "12dc1755e0a2c2ae3a585de7df88a44a18bb52bf",
            "Immutable source parent differs")
    require(pins["limits"] == {
        "object_bytes": MAX_OBJECT, "trace_bytes": MAX_TRACE, "ledger_bytes": MAX_LEDGER,
        "source_bytes": MAX_SOURCE, "report_bytes": MAX_REPORT,
        "raw_object_trace_bytes": MAX_RAW_EXPORT, "transport_bytes": MAX_TRANSPORT,
        "chunk_bytes": CHUNK_BYTES, "free_before_cache_bytes": MIN_FREE_BEFORE_CACHE,
        "free_before_export_bytes": MIN_FREE_BEFORE_EXPORT}, "Declared limits differ")
    require(pins["exporter"]["sha256"] == digest(self_raw)
            and pins["exporter"]["blob"] == blob_id(self_raw), "Exporter pin differs")
    controls = {}
    for label, record in pins["controls"].items():
        controls[label] = pinned_file(workspace, record, MAX_REPORT)
    inv = parse_json(controls["dependency_inventory"])
    registry = parse_json(controls["accepted318_registry"])
    original_run = parse_json(controls["original_run"])
    require(original_run["id"] == 51571338698
            and original_run["run_attempt"] == 1
            and original_run["head_sha"] == pins["original_verification"]["source_commit"]
            and original_run["head_branch"] == "main"
            and original_run["event"] == "push", "Original verification run binding differs")
    jobs = parse_json(controls["original_jobs"])["jobs"]
    observed_jobs = [j for j in jobs if j["id"] == 159390537147]
    require(len(observed_jobs) == 1 and observed_jobs[0]["name"] == "verify"
            and observed_jobs[0]["status"] == "completed"
            and observed_jobs[0]["conclusion"] == "success",
            "Original verification job is not the recorded successful job")
    require(("Cache saved with key: " + VERIFICATION_CACHE_KEY).encode() in controls["original_job_log"],
            "Original successful cache save is absent")
    require(inv["additional_module_count"] == 20
            and inv["main_commit"] == pins["parent"]["commit"]
            and inv["exact_saved_cache"]["key"] == VERIFICATION_CACHE_KEY, "Dependency inventory differs")
    validate_later_transport(pins, controls)
    validate_prior_export02(pins, controls)
    modules = inv["modules"]
    require(len(modules) == 20 and [x["module"] for x in modules] == inv["topological_order"]
            and len(set(inv["topological_order"])) == 20, "Module order/count differs")
    require(registry["count"] == 318 and len(registry["pairs"]) == 318,
            "Accepted boundary registry count differs")
    old_pairs = {x["module"]: x for x in registry["pairs"]}
    require(len(old_pairs) == 318, "Duplicate accepted module")
    boundary = pins["accepted_boundary"]
    boundary_pair = old_pairs[boundary["module"]]
    require(boundary_pair["source_sha256"] == boundary["source"]["sha256"]
            and boundary_pair["object_sha256"] == boundary["object_sha256"],
            "Accepted A120Base identity differs")
    require(not set(inv["topological_order"]) & set(old_pairs), "Export includes an old318 module")

    report_raw = pinned_file(workspace, pins["original_verification"]["report"], MAX_REPORT)
    report = parse_json(report_raw)
    require(report["schema"] == 1 and report["mode"] == "full"
            and report["status"] == "passed" and report["errors"] == []
            and report["source_commit"] == pins["original_verification"]["source_commit"],
            "Original full verification did not pass")
    require(report["phases"]["build"] ==
            {"returncode": 0, "selected_module_count": 6784, "status": "passed"},
            "Original build receipt differs")
    kr = report["phases"]["kernel_replay"]
    require(kr["status"] == "passed" and kr["errors"] == []
            and kr["incomplete_count"] == 0 and kr["module_count"] == 6784,
            "Original kernel-replay receipt differs")
    require(report["phases"]["axioms"]["status"] == "passed"
            and report["phases"]["axioms"]["errors"] == [],
            "Original endpoint audit did not pass")
    require(report["verification_script_sha256"] ==
            pins["original_verification"]["verifier_sha256"]
            == digest(controls["original_verifier"]), "Original verifier differs")
    toolchain_raw = pinned_file(workspace, pins["toolchain"]["file"], 1024)
    toolchain = toolchain_raw.decode("utf-8").strip()
    require(toolchain == pins["toolchain"]["name"] == report["toolchain"]
            and report["compiler_version"] == pins["toolchain"]["reported_compiler"],
            "Original toolchain differs")

    available = {boundary["module"]}
    for row in modules:
        module = row["module"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None,
                "Invalid pinned module name")
        require(row["path"] == "lean/" + module.replace(".", "/") + ".lean",
                "Source path differs from module")
        source_raw = pinned_file(workspace, row, MAX_SOURCE)
        require(report["source_modules_sha256"][module] == row["sha256"]
                and module in report["requested_build_modules"]
                and kr["accepted_module_keys"][module] == row["replay_key"],
                "Original source/replay fingerprint differs: " + module)
        imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",
                             source_raw.decode("utf-8"))
        require(imports == row["imports"], "Source import record differs: " + module)
        require(all(x in available or x == "Std" or x.startswith("Std.") for x in imports),
                "Topological dependency is outside exact20 plus accepted A120Base")
        require(row["olean_path"] == "lean/.lake/build/lib/lean/" +
                module.replace(".", "/") + ".olean"
                and row["trace_path"] == "lean/.lake/build/lib/lean/" +
                module.replace(".", "/") + ".trace", "Cache member path differs")
        available.add(module)
    pinned_file(workspace, boundary["source"], MAX_SOURCE)
    require(report["source_modules_sha256"][boundary["module"]] ==
            boundary["source"]["sha256"]
            and kr["accepted_module_keys"][boundary["module"]] == boundary["replay_key"],
            "Original A120Base source/replay fingerprint differs")
    return pins, pins_raw, inv, registry, report, toolchain_raw, controls


def free_bytes(path):
    s = os.statvfs(path)
    return s.f_bavail * s.f_frsize


def observation_base(mode):
    return {"schema": "p196.causal602.exact-cache20.observation.v3",
            "mode": mode, "status": "STARTED", "acceptance_delta": 0,
            "new_mathematical_verification": False, "proof_tools_invoked": False,
            "project_code_imported": False, "existing_cache_files_modified": False,
            "standalone_object_git_publication_claimed": False,
            "started_time_ns": time.time_ns(), "errors": []}


def preflight():
    workspace, out = roots(True)
    obs = observation_base("preflight")
    rc = 1
    try:
        obs["run"] = environment()
        pins, pins_raw, inv, registry, report, toolchain, controls = static_context(workspace)
        require(not os.path.lexists(workspace / "lean/.lake"),
                "Cache destination was not absent before restore")
        obs["free_bytes_before_restore"] = free_bytes(workspace)
        require(obs["free_bytes_before_restore"] >= MIN_FREE_BEFORE_CACHE,
                "Insufficient data-restoration reserve")
        obs["pins"] = byte_pin(pins_raw)
        obs["source_module_count"] = len(inv["modules"])
        obs["original_verification"] = pins["original_verification"]
        obs["exact_cache"] = pins["cache"]
        obs["cache_transport"] = pins["cache_transport"]
        obs["prior_export"] = pins["prior_export"]
        obs["prior_export02"] = pins["prior_export02"]
        obs["ledger_policy"] = pins["ledger_policy"]
        obs["static_input_recheck"] = recheck_inputs()
        obs["input_files"] = {p: v["meta"] for p, v in sorted(SEEN.items())}
        obs["status"] = "PREFLIGHT_PASSED_DATA_ONLY"
        rc = 0
    except Exception as error:
        obs["status"] = "PREFLIGHT_FAILED_DATA_ONLY"
        obs["errors"].append({"error": repr(error), "traceback": traceback.format_exc()})
    obs["finished_time_ns"] = time.time_ns()
    put_json(out, "preflight.json", obs)
    print(json.dumps({"status": obs["status"], "acceptance_delta": 0}), flush=True)
    return rc


def read_cached_module(workspace, row, toolchain, ledger, observations):
    module = row["module"]
    item = {"module": module, "expected_replay_key": row["replay_key"],
            "source_pin": {k: row[k] for k in ("path", "blob", "sha256", "bytes")}}
    observations.append(item)
    obj = read_file(workspace, row["olean_path"], MAX_OBJECT)
    require(len(obj) > 0, "Empty object: " + module)
    item["object"] = dict(byte_pin(obj), cache_path=row["olean_path"])
    trace = read_file(workspace, row["trace_path"], MAX_TRACE, optional=True)
    item["trace"] = (dict(byte_pin(trace), present=True, cache_path=row["trace_path"])
                     if trace is not None else {"present": False, "cache_path": row["trace_path"]})
    h = hashlib.sha256(toolchain.decode("utf-8").strip().encode("utf-8"))
    h.update(obj)
    if trace is not None:
        h.update(trace)
    item["observed_replay_key"] = h.hexdigest()
    item["ledger_entry_present"] = module in ledger
    if item["ledger_entry_present"]:
        item["ledger_replay_key"] = ledger[module]
    item["observed_fingerprint_matches_original"] = (item["observed_replay_key"] == row["replay_key"])
    require(item["observed_fingerprint_matches_original"],
            "Original full92 replay fingerprint mismatch: " + module)
    if item["ledger_entry_present"]:
        require(item["ledger_replay_key"] == row["replay_key"],
                "Present cached ledger entry conflicts with original full92 key: " + module)
        item["ledger_diagnostic"] = "PRESENT_MATCHING_ORIGINAL_KEY"
    else:
        item["ledger_diagnostic"] = "ABSENT_WITH_EXACT_ORIGINAL_FINGERPRINT"
    item["fingerprint_authority"] = "ORIGINAL_SUCCESSFUL_FULL92_REPORT"
    item["fingerprint_validated"] = True
    return item, obj, trace


def encoded(data):
    packed = zlib.compress(data, 9)
    require(zlib.decompress(packed) == data, "Lossless encoding roundtrip failed")
    return dict(byte_pin(data), encoding="zlib+base64",
                data=base64.b64encode(packed).decode("ascii"))


def transport(out, record_bytes, obs):
    packet = {"schema": "p196.causal602.exact-cache20.portable.v3",
              "status": obs["status"], "acceptance_delta": 0,
              "original_run": obs.get("original_verification"),
              "cache_transport": obs.get("cache_transport"),
              "prior_export": obs.get("prior_export"),
              "run": obs.get("run"), "cache_restore": obs["cache_restore"],
              "module_observations": obs["module_observations"],
              "accepted_boundary": obs.get("accepted_boundary"),
              "boundary_observations": obs.get("boundary_observations", []),
              "ledger_policy": obs.get("ledger_policy"),
              "prior_export02": obs.get("prior_export02"),
              "files": {name: encoded(data) for name, data in sorted(record_bytes.items())}}
    raw = json_bytes(packet)
    require(len(raw) <= MAX_TRANSPORT, "Bounded public transport size exceeded")
    parts = []
    for index, offset in enumerate(range(0, len(raw), CHUNK_BYTES)):
        part = raw[offset:offset + CHUNK_BYTES]
        record = put(out, "public/packet.part-" + str(index).zfill(4) + ".jsonpart", part)
        record["path"] = PurePosixPath(record["path"]).name
        parts.append(record)
    manifest = {"schema": "p196.lossless-utf8-json-parts.v1",
                "acceptance_delta": 0, "encoding": "concatenated-utf8-json",
                "packet": byte_pin(raw), "chunk_bytes": CHUNK_BYTES,
                "parts": parts, "standalone_object_git_publication_claimed": False,
                "decode": "Concatenate parts in order; check whole SHA256/size; decode each zlib+base64 record."}
    joined = b"".join((out / "public").joinpath(*safe_relative(x["path"]).parts).read_bytes()
                       for x in parts)
    require(joined == raw, "Transport part readback differs")
    obs["transport"] = put_json(out, "public/transport.json", manifest)
    obs["transport"]["report_relative_path"] = "transport.json"


def collect():
    workspace, out = roots(False)
    obs = observation_base("collect")
    obs["cache_restore"] = {k: os.environ.get(v, "") for k, v in {
        "outcome": "CACHE_OUTCOME", "conclusion": "CACHE_CONCLUSION",
        "hit": "CACHE_HIT", "primary_key": "CACHE_PRIMARY_KEY",
        "matched_key": "CACHE_MATCHED_KEY"}.items()}
    obs["module_observations"] = []
    records = {}
    rc = 1
    try:
        obs["run"] = environment()
        pre_raw = read_file(out, "preflight.json", MAX_REPORT)
        pre = parse_json(pre_raw)
        records["context/preflight.json"] = pre_raw
        require(pre["status"] == "PREFLIGHT_PASSED_DATA_ONLY"
                and pre["run"] == obs["run"], "Original data preflight did not pass")
        pins, pins_raw, inv, registry, report, toolchain, controls = static_context(workspace)
        require(pre["pins"] == byte_pin(pins_raw), "Preflight pins changed")
        obs["pins"] = byte_pin(pins_raw)
        obs["original_verification"] = pins["original_verification"]
        obs["cache_transport"] = pins["cache_transport"]
        obs["prior_export"] = pins["prior_export"]
        obs["prior_export02"] = pins["prior_export02"]
        obs["ledger_policy"] = pins["ledger_policy"]
        records["context/pins.json"] = pins_raw
        for label in ("transport_run", "transport_jobs", "transport_job_log",
                      "transport_commit", "transport_root_tree", "transport_workflow",
                      "prior_export_result", "prior_export02_result",
                      "prior_export02_terminal_binding", "prior_export02_assessment"):
            records["context/" + label + ".original"] = controls[label]
        records["context/dependency_inventory.json"] = controls["dependency_inventory"]
        records["context/accepted318_registry.json"] = controls["accepted318_registry"]
        records["context/lean-toolchain"] = toolchain
        r = obs["cache_restore"]
        require(r["outcome"] == "success" and r["hit"] == "true"
                and r["primary_key"] == CACHE_KEY and r["matched_key"] == CACHE_KEY,
                "Exact saved cache was not successfully restored; no fallback or rebuild")
        ledger_raw = read_file(workspace, "lean/.lake/kernel-replay-ok.json", MAX_LEDGER)
        ledger = parse_json(ledger_raw)
        require(isinstance(ledger, dict), "Cached replay ledger is not an object")
        records["context/restored-kernel-replay-ok.json"] = ledger_raw
        boundary = pins["accepted_boundary"]
        boundary_row = dict(boundary["source"], module=boundary["module"],
                            replay_key=boundary["replay_key"],
                            olean_path=boundary["olean_path"], trace_path=boundary["trace_path"])
        boundary_observations = []
        obs["boundary_observations"] = boundary_observations
        bmeta, bobj, btrace = read_cached_module(
            workspace, boundary_row, toolchain, ledger, boundary_observations)
        obs["accepted_boundary"] = bmeta
        require(digest(bobj) == boundary["object_sha256"],
                "A120Base object differs from the accepted318 boundary")
        obs["accepted_boundary"]["accepted_raw_object_sha256_matched"] = True
        obs["accepted_boundary"]["raw_object_exported"] = False
        candidates = {}
        total = 0
        for row in inv["modules"]:
            item, obj, trace = read_cached_module(
                workspace, row, toolchain, ledger, obs["module_observations"])
            suffix = row["module"].replace(".", "/")
            candidates["objects/" + suffix + ".olean"] = obj
            total += len(obj)
            if trace is not None:
                candidates["objects/" + suffix + ".trace"] = trace
                total += len(trace)
            require(total <= MAX_RAW_EXPORT, "Bounded raw object/trace export size exceeded")
        require(len(obs["module_observations"]) == 20, "Expected twenty module observations")
        obs["input_recheck"] = recheck_inputs()
        obs["input_files"] = {p: v["meta"] for p, v in sorted(SEEN.items())}
        obs["absent_traces_rechecked"] = sorted(ABSENT)
        obs["free_bytes_before_export"] = free_bytes(out)
        require(obs["free_bytes_before_export"] >= max(MIN_FREE_BEFORE_EXPORT, total * 3),
                "Insufficient output reserve")
        obs["raw_object_trace_bytes"] = total
        obs["exports"] = []
        for name, data in sorted(candidates.items()):
            obs["exports"].append(put(out, name, data))
        records.update(candidates)
        obs["exported_modules"] = inv["topological_order"]
        obs["status"] = "EXACT20_CACHE_DATA_EXPORTED_NOT_ADMITTED"
        rc = 0
    except Exception as error:
        obs["status"] = "DATA_EXPORT_FAILED_NOT_ADMITTED"
        obs["errors"].append({"error": repr(error), "traceback": traceback.format_exc()})
        obs.setdefault("exported_modules", [])
    obs["finished_time_ns"] = time.time_ns()
    # A failure retains observations and any partial raw files in the artifact.
    # Object records enter public transport only after all twenty and the boundary passed.
    try:
        transport(out, records, obs)
    except Exception as error:
        obs["status"] = "DATA_EXPORT_OR_TRANSPORT_FAILED_NOT_ADMITTED"
        obs["errors"].append({"error": repr(error), "traceback": traceback.format_exc()})
        rc = 1
    put_json(out, "result.json", obs)
    put_json(out, "public/result.json", obs)
    print(json.dumps({"status": obs["status"], "exported_modules": obs["exported_modules"],
                      "acceptance_delta": 0}), flush=True)
    return rc


if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("preflight", "collect"),
            "Expected one explicit data-only phase")
    sys.exit(preflight() if sys.argv[1] == "preflight" else collect())
