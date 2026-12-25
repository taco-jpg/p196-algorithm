#!/usr/bin/env python3
"""Data-only independent export of thirty-nine previously verified residual dependencies.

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

CI = "research/ci/2fda_causal_residual_cache_export04"
BRANCH = "refs/heads/research/2fda-causal-residual-cache-export04"
VERIFICATION_CACHE_KEY = ("lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
                          "92af573a93dc23479019fd189ca711318fb086a1-51571338698-1")
CACHE_KEY = ("lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
             "956673006f6631300d7d53b51decefbb4aa0258f-51727637628-1")
OUTPUT_NAME = "p196-causal-residual-cache-export04"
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
        "each_exported_observed_fingerprint_required": True,
        "each_observed_accepted_boundary_raw_sha_required": True,
        "per_module_failures_do_not_abort_other_module_reads": True,
        "absent_key": "DIAGNOSTIC_ONLY_AFTER_EXACT_ORIGINAL_FINGERPRINT_MATCH",
        "present_key": "MUST_EQUAL_ORIGINAL_KEY_INCLUDING_REJECTION_OF_NULL",
        "membership_test": "module in ledger",
        "cache_or_ledger_mutation": False},
        "Reviewed ledger policy differs")


def validate_prior_export03(pins, controls, report):
    """Retain the failed all20 export and its actual partial observations."""
    previous = pins["prior_export03"]
    result = parse_json(controls["prior_export03_result"])
    binding = parse_json(controls["prior_export03_terminal_binding"])
    union = parse_json(controls["four_draft_inventory"])
    require(result["run"]["source_commit"] == previous["source_commit"]
            == "115bf09cdd5972b2877bd78226e320f74c042625"
            and result["run"]["run_id"] == str(previous["run_id"]) == "51764567050"
            and result["run"]["run_attempt"] == previous["attempt"] == 1
            and result["status"] == "DATA_EXPORT_FAILED_NOT_ADMITTED"
            and result["acceptance_delta"] == 0 and result["exported_modules"] == [],
            "Original03 failed outcome differs")
    restore = result["cache_restore"]
    require(restore["outcome"] == "success" and restore["hit"] == "true"
            and restore["primary_key"] == restore["matched_key"] == CACHE_KEY,
            "Original03 exact cache hit differs")
    require(binding["source_commit"] == previous["source_commit"]
            and binding["original_run_id"] == previous["run_id"]
            and binding["original_job_id"] == previous["job_id"] == 160027368070
            and binding["status"] == "PASS_LIMITED_ORIGINAL_FAILURE_BINDING_NOT_ADMITTED"
            and binding["result"] == previous["result"]
            and binding["acceptance_delta"] == 0
            and binding["root_admission_claimed"] is False,
            "Original03 terminal binding differs")
    rows = result["module_observations"]
    expected = union["closures"]["Witness"]["topological_order"]
    require(len(expected) == 20 and len(rows) == 12
            and [x["module"] for x in rows] == expected[:12],
            "Original03 partial observation order differs")
    for item in rows[:11]:
        require(item["fingerprint_validated"] is True
                and item["observed_fingerprint_matches_original"] is True
                and item["observed_replay_key"] == item["expected_replay_key"]
                == report["phases"]["kernel_replay"]["accepted_module_keys"][item["module"]],
                "Original03 positive fingerprint observation differs")
    require(rows[-1]["module"] ==
            "P196.Orbit196N228Separation.Orbit602Checkpoints.Part602"
            and "object" not in rows[-1] and "observed_replay_key" not in rows[-1],
            "Original03 missing-object boundary differs")
    a120 = result["accepted_boundary"]
    require(a120["module"] == "P196.Drafts.Agent120NeutralBandCalibration.A120Base"
            and a120["fingerprint_validated"] is True
            and a120["observed_fingerprint_matches_original"] is True
            and a120["accepted_raw_object_sha256_matched"] is True
            and a120["raw_object_exported"] is False
            and a120["object"]["sha256"] == pins["accepted_boundaries"][0]["object_sha256"]
            and a120["observed_replay_key"] ==
            report["phases"]["kernel_replay"]["accepted_module_keys"][a120["module"]],
            "Original03 accepted-boundary observation differs")
    require(previous["never_restarted"] is True
            and previous["raw_objects_exported"] == 0
            and previous["later_residual_modules_observed"] == 0,
            "Original03 preservation contract differs")


def validate_components(workspace, inv, modules, boundaries):
    """Check each draft's actual imports and complete existing dependency cut."""
    components = inv["components"]
    require([x["name"] for x in components] ==
            ["Boundary", "ConcreteWitness", "Unbounded"],
            "Residual component names/order differ")
    require([len(x["required_modules"]) for x in components] == [28, 11, 22],
            "Residual component sizes differ")
    module_map = {x["module"]: x for x in modules}
    boundary_names = {x["module"] for x in boundaries}
    all_required = set()
    for component in components:
        source = pinned_file(workspace, component["source"], MAX_SOURCE)
        imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode("utf-8"))
        require(imports == component["direct_imports"],
                "Draft import identity differs: " + component["name"])
        order, accepted, visiting, seen = [], [], set(), set()

        def visit(module):
            if module == "Std" or module.startswith("Std."):
                return
            if module in boundary_names:
                if module not in accepted:
                    accepted.append(module)
                return
            require(module in module_map, "Component dependency is outside the frozen union")
            if module in seen:
                return
            require(module not in visiting, "Component import cycle")
            visiting.add(module)
            for dependency in module_map[module]["imports"]:
                visit(dependency)
            visiting.remove(module)
            seen.add(module)
            order.append(module)

        for module in imports:
            visit(module)
        require(order == component["required_modules"]
                and accepted == component["required_boundaries"],
                "Complete component closure differs: " + component["name"])
        require("P196.Orbit196N228Separation.Orbit602Checkpoints.Part602" not in seen,
                "Residual component unexpectedly depends on Part602")
        all_required.update(seen)
    require(all_required == set(module_map) and len(all_required) == 39,
            "Residual components do not cover exactly all39 modules")


def component_observations(inv, observations):
    """Separate data closure from any new mathematical or root admission."""
    exported = set(observations["exported_modules"])
    boundary_ok = {x["module"] for x in observations["boundary_observations"]
                   if x.get("status") == "ACCEPTED_BOUNDARY_FINGERPRINT_AND_RAW_SHA_MATCH"}
    module_rows = {x["module"]: x for x in observations["module_observations"]}
    boundary_rows = {x["module"]: x for x in observations["boundary_observations"]}
    out = []
    for component in inv["components"]:
        missing = [m for m in component["required_modules"] if m not in exported]
        missing_boundaries = [m for m in component["required_boundaries"] if m not in boundary_ok]
        complete = not missing and not missing_boundaries
        out.append({
            "name": component["name"], "draft_module": component["draft_module"],
            "draft_source": component["source"], "draft_compiled": False,
            "required_modules": component["required_modules"],
            "required_boundaries": component["required_boundaries"],
            "complete_dependency_data": complete,
            "status": ("EXACT_DEPENDENCY_DATA_COMPLETE_NOT_ADMITTED" if complete
                       else "DEPENDENCY_DATA_BLOCKED_NOT_ADMITTED"),
            "blocked_modules": [{"module": m, "status": module_rows.get(m, {}).get("status", "UNOBSERVED")}
                                for m in missing],
            "blocked_boundaries": [{"module": m, "status": boundary_rows.get(m, {}).get("status", "UNOBSERVED")}
                                   for m in missing_boundaries],
            "acceptance_delta": 0, "new_mathematical_conclusion": False})
    return out


def static_context(workspace):
    self_raw = read_file(workspace, CI + "/export_cache.py", MAX_SOURCE)
    require(digest(self_raw) == os.environ["EXPORTER_SHA256"], "Exporter hash mismatch")
    pins_raw = read_file(workspace, CI + "/pins.json", MAX_SOURCE)
    require(digest(pins_raw) == os.environ["PINS_SHA256"], "Pins hash mismatch")
    pins = parse_json(pins_raw)
    require(pins["schema"] == "p196.causal-residual39.exact-cache.pins.v1"
            and pins["module_count"] == 39 and pins["acceptance_delta"] == 0,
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
    require(inv["schema"] == "p196.causal-residual39.dependency-inventory.v1"
            and inv["additional_module_count"] == 39
            and inv["main_commit"] == pins["parent"]["commit"]
            and inv["exact_saved_cache"]["key"] == CACHE_KEY,
            "Residual dependency inventory differs")
    validate_later_transport(pins, controls)
    validate_prior_export02(pins, controls)
    modules = inv["modules"]
    require(len(modules) == 39 and [x["module"] for x in modules] == inv["topological_order"]
            and len(set(inv["topological_order"])) == 39, "Module order/count differs")
    require(registry["count"] == 318 and len(registry["pairs"]) == 318,
            "Accepted boundary registry count differs")
    old_pairs = {x["module"]: x for x in registry["pairs"]}
    require(len(old_pairs) == 318, "Duplicate accepted module")
    boundaries = pins["accepted_boundaries"]
    require([x["module"] for x in boundaries] ==
            ["P196.Drafts.Agent120NeutralBandCalibration.A120Base",
             "P196.Agent2SaturatedProfile.ExteriorCharge"],
            "Exact accepted boundary names/order differ")
    for boundary in boundaries:
        boundary_pair = old_pairs[boundary["module"]]
        require(boundary_pair["source_sha256"] == boundary["source"]["sha256"]
                and boundary_pair["object_sha256"] == boundary["object_sha256"],
                "Accepted boundary identity differs")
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

    available = {x["module"] for x in boundaries}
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
                "Topological dependency is outside exact39 plus the two accepted boundaries")
        require(row["olean_path"] == "lean/.lake/build/lib/lean/" +
                module.replace(".", "/") + ".olean"
                and row["trace_path"] == "lean/.lake/build/lib/lean/" +
                module.replace(".", "/") + ".trace", "Cache member path differs")
        available.add(module)
    for boundary in boundaries:
        pinned_file(workspace, boundary["source"], MAX_SOURCE)
        require(report["source_modules_sha256"][boundary["module"]] ==
                boundary["source"]["sha256"]
                and kr["accepted_module_keys"][boundary["module"]] == boundary["replay_key"],
                "Original accepted-boundary source/replay fingerprint differs")
        require(boundary["olean_path"] == "lean/.lake/build/lib/lean/" +
                boundary["module"].replace(".", "/") + ".olean"
                and boundary["trace_path"] == "lean/.lake/build/lib/lean/" +
                boundary["module"].replace(".", "/") + ".trace",
                "Accepted-boundary cache member path differs")
    validate_prior_export03(pins, controls, report)
    validate_components(workspace, inv, modules, boundaries)
    return pins, pins_raw, inv, registry, report, toolchain_raw, controls


def free_bytes(path):
    s = os.statvfs(path)
    return s.f_bavail * s.f_frsize


def observation_base(mode):
    return {"schema": "p196.causal-residual39.exact-cache.observation.v1",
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
        obs["prior_export03"] = pins["prior_export03"]
        obs["ledger_policy"] = pins["ledger_policy"]
        obs["components"] = inv["components"]
        obs["accepted_boundaries"] = pins["accepted_boundaries"]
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
    packet = {"schema": "p196.causal-residual39.exact-cache.portable.v1",
              "status": obs["status"], "acceptance_delta": 0,
              "original_run": obs.get("original_verification"),
              "cache_transport": obs.get("cache_transport"),
              "prior_export": obs.get("prior_export"),
              "run": obs.get("run"), "cache_restore": obs["cache_restore"],
              "module_observations": obs["module_observations"],
              "accepted_boundaries": obs.get("accepted_boundaries", []),
              "boundary_observations": obs.get("boundary_observations", []),
              "component_observations": obs.get("component_observations", []),
              "exported_modules": obs.get("exported_modules", []),
              "ledger_policy": obs.get("ledger_policy"),
              "prior_export02": obs.get("prior_export02"),
              "prior_export03": obs.get("prior_export03"),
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
    obs["boundary_observations"] = []
    obs["component_observations"] = []
    obs["exported_modules"] = []
    obs["exports"] = []
    records, candidates = {}, {}
    inv = None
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
        obs["prior_export03"] = pins["prior_export03"]
        obs["ledger_policy"] = pins["ledger_policy"]
        obs["accepted_boundaries"] = pins["accepted_boundaries"]
        obs["component_contract"] = inv["components"]
        records["context/pins.json"] = pins_raw
        for label in ("transport_run", "transport_jobs", "transport_job_log",
                      "transport_commit", "transport_root_tree", "transport_workflow",
                      "prior_export_result", "prior_export02_result",
                      "prior_export02_terminal_binding", "prior_export02_assessment",
                      "prior_export03_result", "prior_export03_terminal_binding",
                      "four_draft_inventory", "retained_transport_discovery",
                      "draft_Boundary", "draft_ConcreteWitness", "draft_Unbounded"):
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

        # Each accepted boundary is observed separately. Only a component's
        # actual required boundary can block that component's data closure.
        for boundary in pins["accepted_boundaries"]:
            boundary_row = dict(boundary["source"], module=boundary["module"],
                                replay_key=boundary["replay_key"],
                                olean_path=boundary["olean_path"],
                                trace_path=boundary["trace_path"])
            try:
                item, obj, trace = read_cached_module(
                    workspace, boundary_row, toolchain, ledger, obs["boundary_observations"])
                require(digest(obj) == boundary["object_sha256"],
                        "Accepted boundary object differs: " + boundary["module"])
                item["accepted_raw_object_sha256_matched"] = True
                item["raw_object_exported"] = False
                item["status"] = "ACCEPTED_BOUNDARY_FINGERPRINT_AND_RAW_SHA_MATCH"
            except Exception as error:
                item = obs["boundary_observations"][-1]
                require(item["module"] == boundary["module"], "Boundary observation identity differs")
                item["status"] = "ACCEPTED_BOUNDARY_REJECTED_NO_EXPORT"
                item["raw_object_exported"] = False
                item["error"] = {"error": repr(error), "traceback": traceback.format_exc()}
                obs["errors"].append(dict(item["error"], scope="boundary",
                                          module=boundary["module"]))

        # A missing or conflicting candidate never prevents later candidates
        # from being read. Publication still requires its exact full92 key.
        total = 0
        for row in inv["modules"]:
            try:
                item, obj, trace = read_cached_module(
                    workspace, row, toolchain, ledger, obs["module_observations"])
                needed = len(obj) + (len(trace) if trace is not None else 0)
                require(total + needed <= MAX_RAW_EXPORT,
                        "Bounded raw object/trace export size exceeded: " + row["module"])
                candidates[row["module"]] = {"object": obj, "trace": trace}
                total += needed
                item["status"] = "ORIGINAL_FINGERPRINT_VALIDATED_PENDING_PUBLICATION"
            except Exception as error:
                item = obs["module_observations"][-1]
                require(item["module"] == row["module"], "Module observation identity differs")
                item["status"] = "MODULE_REJECTED_NO_EXPORT"
                item["error"] = {"error": repr(error), "traceback": traceback.format_exc()}
                obs["errors"].append(dict(item["error"], scope="module", module=row["module"]))
        require(len(obs["module_observations"]) == 39
                and [x["module"] for x in obs["module_observations"]] == inv["topological_order"],
                "Expected exactly all39 independent module observations")
        obs["input_recheck"] = recheck_inputs()
        obs["input_files"] = {p: v["meta"] for p, v in sorted(SEEN.items())}
        obs["absent_traces_rechecked"] = sorted(ABSENT)
        obs["free_bytes_before_export"] = free_bytes(out)
        require(obs["free_bytes_before_export"] >= max(MIN_FREE_BEFORE_EXPORT, total * 3),
                "Insufficient output reserve")
        obs["validated_candidate_object_trace_bytes"] = total

        by_module = {x["module"]: x for x in obs["module_observations"]}
        for row in inv["modules"]:
            module = row["module"]
            if module not in candidates:
                continue
            item = by_module[module]
            candidate = candidates[module]
            suffix = module.replace(".", "/")
            names = {"objects/" + suffix + ".olean": candidate["object"]}
            if candidate["trace"] is not None:
                names["objects/" + suffix + ".trace"] = candidate["trace"]
            try:
                for name, data in names.items():
                    obs["exports"].append(put(out, name, data))
                # Both object and optional trace were exclusively written and
                # read back before this module enters the public packet.
                records.update(names)
                obs["exported_modules"].append(module)
                item["status"] = "ORIGINAL_FINGERPRINT_VALIDATED_BYTES_EXPORTED_NOT_ADMITTED"
            except Exception as error:
                item["status"] = "VALIDATED_BUT_PUBLICATION_FAILED_NOT_ADMITTED"
                item["publication_error"] = {"error": repr(error),
                                             "traceback": traceback.format_exc()}
                obs["errors"].append(dict(item["publication_error"], scope="publication",
                                          module=module))
        obs["post_export_input_recheck"] = recheck_inputs()
        obs["raw_object_trace_bytes"] = sum(
            len(data) for name, data in records.items() if name.startswith("objects/"))
        obs["component_observations"] = component_observations(inv, obs)
        all_boundaries = all(x["status"] == "ACCEPTED_BOUNDARY_FINGERPRINT_AND_RAW_SHA_MATCH"
                             for x in obs["boundary_observations"])
        if (len(obs["exported_modules"]) == 39 and all_boundaries
                and all(x["complete_dependency_data"] for x in obs["component_observations"])
                and not obs["errors"]):
            obs["status"] = "EXACT39_DEPENDENCY_DATA_EXPORTED_NOT_ADMITTED"
            rc = 0
        elif obs["exported_modules"]:
            obs["status"] = "PARTIAL39_DEPENDENCY_DATA_EXPORTED_NOT_ADMITTED"
        else:
            obs["status"] = "NO_MATCHING_DEPENDENCY_BYTES_EXPORTED_NOT_ADMITTED"
    except Exception as error:
        obs["status"] = "DATA_EXPORT_FAILED_NOT_ADMITTED"
        obs["errors"].append({"scope": "global", "error": repr(error),
                              "traceback": traceback.format_exc()})
        # Preserve any raw files already written in the original artifact.
        # A global guard failure prevents their admission to public transport.
        obs["raw_modules_written_before_global_failure"] = list(obs["exported_modules"])
        obs["exported_modules"] = []
        for name in list(records):
            if name.startswith("objects/"):
                del records[name]
        obs["raw_object_trace_bytes"] = 0
        if inv is not None:
            obs["component_observations"] = component_observations(inv, obs)
    obs["finished_time_ns"] = time.time_ns()
    try:
        transport(out, records, obs)
    except Exception as error:
        obs["status"] = "DATA_EXPORT_OR_TRANSPORT_FAILED_NOT_ADMITTED"
        obs["errors"].append({"scope": "transport", "error": repr(error),
                              "traceback": traceback.format_exc()})
        rc = 1
    put_json(out, "result.json", obs)
    put_json(out, "public/result.json", obs)
    print(json.dumps({"status": obs["status"], "exported_modules": obs["exported_modules"],
                      "complete_components": [x["name"] for x in obs["component_observations"]
                                              if x["complete_dependency_data"]],
                      "acceptance_delta": 0}), flush=True)
    return rc

if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("preflight", "collect"),
            "Expected one explicit data-only phase")
    sys.exit(preflight() if sys.argv[1] == "preflight" else collect())
