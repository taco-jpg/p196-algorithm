#!/usr/bin/env python3
"""Verify one corrected actual module using seven exact retained originals."""
from __future__ import annotations
import base64, gzip, hashlib, json, os, re, resource, shutil, signal, stat, subprocess, sys, tarfile, time, traceback, zipfile
from pathlib import Path, PurePosixPath

BASE = Path("/workspace/scratch/494839441414/runtime_native4_remaining_one_20261227")
TRANSPORT = Path("/dev/shm/p196_native4_originals_494839_20261226")
TOOLCHAIN = Path("/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4")
SUBJECTS = (("P196.W20ScalarT240.ClockZeroIncomingColumnActual","4969864e05a6f7f9990dbad702c7493aeeb8f493"),)
PRIOR_SUBJECTS = (("P196.W20ScalarT240.Terminal79ClosingCarry","0782a87e3c4a8fce9226c5136608751cc019167b"),("P196.W20ScalarT240.ClockZeroIncomingColumnImage","14403b13a4a9bc1a42b5888174670a933a2bc903"),("P196.W20ScalarT240.ClockZeroIncomingColumnActual","41492b9c7b187ad1f6c121a45d43d7967abaea7f"),("P196.W20ScalarT240.Terminal79Second","507e1e1f746855baf060e53c952016d769795f64"))
SUBJECT_PRIOR_STATUS = {SUBJECTS[0][0]: "LOCAL_COMPILE_FAILED"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
ACTIVE = set()
START = time.monotonic()
BLOBS = {}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
    }

def verify_bytes(data, expected, label):
    actual = pin_bytes(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], label + ": " + key + " mismatch")
    return actual

def pin_file(path):
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as stream:
        while block := stream.read(1024 * 1024):
            sha.update(block)
            git.update(block)
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def atomic_json(path, value):
    data = (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp-" + str(os.getpid()) + "-" + str(time.monotonic_ns()))
    with temporary.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)
    return pin_bytes(data)

def safe_name(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "invalid archive name")
    while name.startswith("./"):
        name = name[2:]
    require(name not in ("", "."), "empty or root archive file name")
    path = PurePosixPath(name)
    require(not path.is_absolute() and all(p not in ("", ".", "..") for p in path.parts),
            "unsafe archive path")
    require(str(path) == name.rstrip("/"), "noncanonical archive name")
    return str(path)

def module_file(module, suffix):
    require(MODULE_RE.fullmatch(module) is not None, "invalid module name")
    return Path(*module.split(".")).with_suffix(suffix)

def prepare_shared_import_root(original_library, new_library, shared_library, original_modules, subject_modules):
    original_library = original_library.resolve()
    new_library = new_library.resolve()
    shared_library = shared_library.resolve()
    require(original_library != new_library and shared_library not in (original_library, new_library),
            "distinct import and output directories")
    require(original_library.is_dir() and new_library.is_dir(), "import directory prerequisites")
    require(not shared_library.exists() and not shared_library.is_symlink(), "existing shared import root")
    original_modules = set(original_modules)
    subject_modules = set(subject_modules)
    require(not original_modules.intersection(subject_modules), "original and subject module overlap")
    originals = []
    subjects = []
    for module in sorted(original_modules):
        source = original_library / module_file(module, ".olean")
        require(source.is_file() and not source.is_symlink(), "original import file missing")
        require(source.stat().st_mode & 0o222 == 0, "original import must be read-only")
        originals.append((module, source.resolve(strict=True)))
    for module in sorted(subject_modules):
        source = new_library / module_file(module, ".olean")
        require(not source.exists() and not source.is_symlink(), "subject output already exists")
        subjects.append((module, source.resolve()))
    shared_library.mkdir()
    rows = []
    for kind, entries in (("retained-original", originals), ("new-subject-output", subjects)):
        for module, source in entries:
            destination = shared_library / module_file(module, ".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.symlink_to(source)
            require(destination.is_symlink() and destination.resolve() == source,
                    "shared import resolution")
            require(destination.is_file() == (kind == "retained-original"),
                    "original present and new output absent")
            rows.append({"module": module, "kind": kind, "import_path": str(destination),
                         "resolved_path": str(source)})
    actual = {p.relative_to(shared_library).as_posix() for p in shared_library.rglob("*")
              if p.is_symlink()}
    require(actual == {module_file(m, ".olean").as_posix()
                       for m in original_modules | subject_modules},
            "exact shared import links")
    return {"schema": "p196-cp114-shared-import-root-v1",
            "shared_root": str(shared_library), "original_imports": len(originals),
            "new_subject_destinations": len(subjects), "links": rows,
            "original_payloads_read": 0, "original_payloads_modified": 0,
            "old_source_compiles": 0, "old_proof_replays": 0}

def kill_group(pid):
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass

def run_process(command, cwd, env, stdout_path, stderr_path, seconds, memory, file_limit,
                log_limit=32 * 1024 * 1024):
    stdout_path.parent.mkdir(parents=True, exist_ok=True)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_FSIZE, (file_limit, file_limit))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    start = time.monotonic()
    reason = None
    status = usage = None
    process = None
    with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
        try:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err,
                                       start_new_session=True, preexec_fn=limits)
            ACTIVE.add(process.pid)
            while True:
                child, candidate, candidate_usage = os.wait4(process.pid, os.WNOHANG)
                if child:
                    status, usage = candidate, candidate_usage
                    break
                if reason is None and time.monotonic() - start > seconds:
                    reason = "WALL_TIMEOUT"
                    kill_group(process.pid)
                if reason is None and (stdout_path.stat().st_size > log_limit or
                                       stderr_path.stat().st_size > log_limit):
                    reason = "LOG_LIMIT"
                    kill_group(process.pid)
                time.sleep(0.05)
            process.returncode = os.waitstatus_to_exitcode(status)
        finally:
            if process is not None:
                if status is None:
                    kill_group(process.pid)
                    try:
                        _, status, usage = os.wait4(process.pid, 0)
                        process.returncode = os.waitstatus_to_exitcode(status)
                    except ChildProcessError:
                        pass
                ACTIVE.discard(process.pid)
    require(process is not None and status is not None and usage is not None, "missing process result")
    if reason is None and (stdout_path.stat().st_size > log_limit or stderr_path.stat().st_size > log_limit):
        reason = "LOG_LIMIT"
    return {
        "command": command, "returncode": process.returncode, "termination": reason,
        "elapsed_seconds": time.monotonic()-start, "user_seconds": usage.ru_utime,
        "system_seconds": usage.ru_stime, "peak_rss_kib": usage.ru_maxrss,
        "stdout": pin_file(stdout_path), "stderr": pin_file(stderr_path),
        "wall_limit_seconds": seconds, "address_space_limit_bytes": memory,
    }

def copy_original(data, destination, expected):
    require(not destination.exists() and not destination.is_symlink(), "original output already exists")
    verify_bytes(data, expected, "restored import")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as stream:
        stream.write(data)
    destination.chmod(0o444)

def read_foundation_tar(path, cache_files, selected, library, maximum_members, maximum_bytes, deadline=None):
    selected_map = {x["inner_path"]: x for x in selected}
    require(len(selected_map) == len(selected), "duplicate selected archive paths")
    seen_files, selected_seen, seen_names = set(), set(), set()
    declared_bytes = 0
    count = 0
    with tarfile.open(path, "r|") as stream:
        for member in stream:
            count += 1
            require(count <= maximum_members, "inner member count")
            require(deadline is None or time.monotonic() <= deadline, "original restoration wall limit")
            if member.isdir() and member.name in (".", "./"):
                require("." not in seen_names, "duplicate inner root directory")
                seen_names.add(".")
                continue
            name = safe_name(member.name)
            require(name not in seen_names, "duplicate inner member")
            seen_names.add(name)
            if member.isdir():
                continue
            require(member.isfile() and name in cache_files, "unexpected inner file or link")
            meta = cache_files[name]
            require(meta["archive_type"] == "regular" and member.size == meta["bytes"],
                    "inner file metadata")
            declared_bytes += member.size
            require(declared_bytes <= maximum_bytes, "inner declared byte limit")
            seen_files.add(name)
            if name in selected_map:
                row = selected_map[name]
                require(member.size == row["object"]["bytes"] and
                        meta["sha256"] == row["object"]["sha256"], "selected archive pin")
                handle = stream.extractfile(member)
                require(handle is not None, "selected member reader")
                data = handle.read(row["object"]["bytes"] + 1)
                require(handle.read(1) == b"", "selected member trailing bytes")
                copy_original(data, library / module_file(row["module"], ".olean"), row["object"])
                selected_seen.add(name)
    require(seen_files == set(cache_files), "complete inner file-name inventory")
    require(selected_seen == set(selected_map), "complete selected original restoration")
    return {"all_regular_members": len(seen_files), "selected_object_files": len(selected_seen),
            "declared_regular_bytes": declared_bytes, "inner_members_seen": count,
            "unselected_payload_hashes_computed": 0}

def audit_axioms(text, module, commands):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         re.MULTILINE)
    records = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "unapproved axiom")
        records.append({"declaration": match.group(1), "axioms": axioms})
    require(len(records) == len(commands), "axiom-print count")
    namespace = module.removeprefix("P196.")
    for record, command in zip(records, commands):
        expected = command if command.startswith((namespace + ".", "W20ScalarT240.")) else namespace + "." + command
        name = record["declaration"]
        require(name == expected or name.endswith("." + expected), "axiom declaration identity")
    return records

def terminate(signum, frame):
    for pid in tuple(ACTIVE):
        kill_group(pid)
    raise RuntimeError("controller interrupted by signal " + str(signum))


def git_blob(expected, token=None):
    require(expected["git_blob"] in BLOBS, "unstaged retained blob")
    path = BLOBS[expected["git_blob"]]
    require(path.is_file() and not path.is_symlink(), "retained blob must be a regular file")
    data = path.read_bytes()
    verify_bytes(data, expected, "staged retained Git blob")
    return data

def check_toolchain(expected):
    require(expected["root"] == str(TOOLCHAIN), "exact observed toolchain root")
    require(TOOLCHAIN.is_dir() and not TOOLCHAIN.is_symlink(), "regular toolchain root")
    start = time.monotonic()
    rows = []
    for path in sorted(TOOLCHAIN.rglob("*")):
        require(time.monotonic()-start <= 90, "toolchain verification deadline")
        relative = path.relative_to(TOOLCHAIN).as_posix()
        if path.is_symlink():
            require(path.resolve().is_relative_to(TOOLCHAIN.resolve()), "external toolchain symlink")
            rows.append({"path": relative, "kind": "symlink", "target": os.readlink(path)})
        elif path.is_file():
            pin = pin_file(path)
            rows.append({"path": relative, "kind": "file", "bytes": pin["bytes"], "sha256": pin["sha256"]})
        else:
            require(path.is_dir(), "unexpected toolchain entry")
    require(time.monotonic()-start <= 90, "toolchain final verification deadline")
    require(rows == expected["observed_entries"] and len(rows) == expected["entries"],
            "complete observed toolchain identity")
    return {"status": "ALL_OBSERVED_ENTRIES_EXACT", "entries": len(rows),
            "elapsed_seconds": time.monotonic()-start,
            "qualification": "LOCAL_QUALIFIED_DISTRIBUTION_NOT_OFFICIAL_ASSET_REACQUIRED"}

def validate_manifest(manifest, basis):
    require(manifest["schema"] == "p196-native4-remaining-one-local-manifest-v1", "manifest schema")
    subjects = manifest["subjects"]
    require(tuple((x["module"], x["source"]["git_blob"]) for x in subjects) == SUBJECTS,
            "exact one corrected source identity")
    require(all(x["prior_status"] == SUBJECT_PRIOR_STATUS[x["module"]] and x["status"] == "NOT_INVOKED" for x in subjects),
            "one prior failed subject")
    require([m for m, s in SUBJECTS if s != dict(PRIOR_SUBJECTS)[m]] ==
            [PRIOR_SUBJECTS[2][0]], "only the failed actual source changes")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 4, "exact four axiom commands")
    selected = manifest["foundation_bundle"]["selected"]
    require(len(selected) == 6 and len({x["module"] for x in selected}) == 6,
            "six unique selected accepted originals")
    recent = manifest["reused_previous_successes"]
    require(len(recent) == 1 and recent[0]["module"] == PRIOR_SUBJECTS[1][0] and
            recent[0]["source_git_blob"] == PRIOR_SUBJECTS[1][1] and
            recent[0]["status"] == "LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
            "only the original successful Image dependency")
    require(recent[0]["object"] == {
        "bytes": 830016, "git_blob": "03f08ee8f1a404f9371b93ef605ddbc418c54f89",
        "sha256": "89677aa3580ea2f3e47d2c54dd1b66585fe7be42e0c5cba3e01f6306a5c9c148"},
        "exact original successful Image bytes")
    subject_names = set(dict(SUBJECTS))
    foundation_names = {x["module"] for x in selected}
    originals = foundation_names | {recent[0]["module"]}
    require(not originals.intersection(subject_names), "no accepted-source replay")
    old = {x["module"]: x for x in basis["foundation_bundle"]["selected"]}
    require(all(row == old[row["module"]] for row in selected), "unchanged original object/source qualifications")
    expected_bundle = dict(basis["foundation_bundle"])
    expected_bundle["selected"] = selected
    require(manifest["foundation_bundle"] == expected_bundle, "unchanged retained archive and metadata")
    graph = manifest["imports"]
    require(set(graph) == originals | subject_names and len(graph) == 8, "exact eight-node graph")
    require(all(graph[n] == basis["imports"][n] for n in foundation_names), "unchanged original import lists")
    require(graph[recent[0]["module"]] == ["Std"], "exact original Image import")
    require(manifest["external"] == ["Std"], "exact external import")
    complete, visiting, visited = set(), set(), set()
    def visit(node):
        if node == "Std":
            return
        require(node in graph and node not in visiting, "unresolved import or cycle")
        if node in visited:
            return
        visiting.add(node)
        for child in graph[node]:
            visit(child)
        visiting.remove(node)
        visited.add(node)
    for row in subjects:
        require(row["imports"] == graph[row["module"]], "subject import list")
        visit(row["module"])
        require(subject_names.intersection(row["imports"]) <= complete, "new source dependency order")
        complete.add(row["module"])
    require(visited == set(graph), "exact reachable closure")
    require(manifest["scope"] == {"subjects": 1, "original_dependencies": 7,
        "accepted191_dependencies": 6, "other_original_dependencies": 1,
        "total_modules": 8, "new_source_axiom_commands": 4,
        "old_source_compiles": 0, "old_proof_replays": 0, "canonical_acceptance": False}, "exact scope")
    require(manifest["limits"]["per_subject_wall_seconds"] == 1200 and
            manifest["limits"]["per_subject_address_space_bytes"] == 6442450944 and
            manifest["limits"]["per_subject_file_bytes"] == 67108864 and
            manifest["limits"]["per_subject_log_bytes"] == 33554432 and
            manifest["limits"]["local_controller_wall_seconds"] == 7200, "unchanged compile limits")
    return originals

def retain_envelope(data, module, source, process):
    compressed = gzip.compress(data, mtime=0)
    return {"schema": "p196-native4-local-original-object-v1", "module": module,
        "source": source, "original_object": pin_bytes(data), "encoding": "gzip+base64",
        "compressed_bytes": len(compressed), "compressed_sha256": hashlib.sha256(compressed).hexdigest(),
        "data": base64.b64encode(compressed).decode(), "execution": process,
        "distribution_qualification": "LOCAL_QUALIFIED_OBSERVED_LEAN4.19",
        "old_object_recompiled": False, "canonical_acceptance": False,
        "inherited_original_qualification_preserved": True}

def restore_foundation(bundle, work, output, library, token, deadline):
    archives = strict_json(git_blob(bundle["archives_manifest"], token))
    cache = strict_json(git_blob(bundle["cache_files_manifest"], token))
    locator = strict_json(git_blob(bundle["root_locator"], token))
    archive = bundle["archive"]
    progress = {"status": "READING_COMMITTED_PARTS", "verified_parts": 0, "inner_stream_started": False,
                "original_actions_artifact_downloads": 0}
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    require([x for x in archives["archives"] if x["name"] == "closure"] == [archive],
            "retained archive descriptor")
    require(locator["retention_commit"] == bundle["retained_commit"] and
            locator["inner"] == bundle["inner"], "root retained-bundle locator")
    require(len(cache["files"]) == bundle["cache_regular_members"] == 1338 and
            sum(x["bytes"] for x in cache["files"].values()) == bundle["cache_regular_bytes"],
            "original cache-file inventory")
    require(len(archive["parts"]) == 167 and archive["zip_members"] == 281,
            "fixed retained archive counts")
    outer = work / "retained-native34-closure.zip"
    digest = hashlib.sha256()
    size = 0
    with outer.open("xb") as combined:
        for index, part in enumerate(archive["parts"]):
            require(time.monotonic() <= deadline, "original restoration wall limit")
            require(part["index"] == index, "retained part order")
            data = git_blob(part, token)
            combined.write(data)
            digest.update(data)
            size += len(data)
            progress.update(verified_parts=index+1, verified_part_bytes=size)
            atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    require(size == archive["zip_bytes"] and digest.hexdigest() == archive["zip_sha256"],
            "retained whole ZIP identity")
    inner = work / "foundation-lake.tar.zst"
    with zipfile.ZipFile(outer) as zipped:
        infos = zipped.infolist()
        require(len(infos) == 281, "outer member count")
        names = [safe_name(x.filename) for x in infos]
        require(len(set(names)) == len(names), "duplicate outer member")
        require(sum(x.file_size for x in infos) <= 536870912, "outer expanded size limit")
        for info in infos:
            require(not (info.flag_bits & 1), "encrypted member refused")
            require(stat.S_IFMT(info.external_attr >> 16) != stat.S_IFLNK, "outer symlink")
        info = zipped.getinfo(bundle["inner"]["path"])
        require(info.file_size == bundle["inner"]["bytes"], "inner container size")
        with zipped.open(info) as stream, inner.open("xb") as target:
            remaining = bundle["inner"]["bytes"]
            while remaining:
                block = stream.read(min(1024 * 1024, remaining))
                require(block, "truncated inner container")
                target.write(block)
                remaining -= len(block)
            require(stream.read(1) == b"", "inner trailing bytes")
    inner_pin = pin_file(inner)
    require(all(inner_pin[k] == bundle["inner"][k] for k in ("bytes", "sha256")),
            "inner container hash")
    tar_path = work / "foundation-lake.tar"
    process = run_process(["zstd", "-d", "--no-progress", "-o", str(tar_path), str(inner)],
        work, dict(os.environ), output / "foundation-zstd.stdout.txt",
        output / "foundation-zstd.stderr.txt", 300, 2147483648, 536870912)
    require(process["returncode"] == 0 and process["termination"] is None, "foundation decompression")
    require(tar_path.stat().st_size <= 536870912, "inner tar size limit")
    progress.update(status="READING_EXACT_INNER_ONCE", inner_stream_started=True)
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    inventory = read_foundation_tar(tar_path, cache["files"], bundle["selected"], library, 4096, 536870912, deadline)
    require(inventory["selected_object_files"] == 16 and
            inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"],
            "foundation restoration totals")
    receipt = {"retained_commit": bundle["retained_commit"], "original_run_id": bundle["original_run_id"],
        "archive_sha256": archive["zip_sha256"], "archive_bytes": size, "inner": inner_pin,
        "inspection": inventory, "decompression": process, "selected": bundle["selected"],
        "original_actions_artifact_downloads": 0, "new_scoped_inner_streams": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "ledger_read_or_installed": False, "old_acceptance_reclassified": False}
    atomic_json(output / "FOUNDATION_RESTORATION.json", receipt)
    progress.update(status="EXACT_16_ORIGINALS_RESTORED", selected_objects=16)
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    outer.unlink()
    inner.unlink()
    tar_path.unlink()
    return receipt


def main():
    config_raw = (BASE / "INPUTS.ready.json").read_bytes()
    cfg = strict_json(config_raw)
    require(cfg["schema"] == "p196-native4-remaining-one-local-inputs-v1" and cfg["ready"] is True,
            "explicit reviewed local readiness")
    verify_bytes(Path(__file__).read_bytes(), cfg["controller"], "frozen controller")
    verify_bytes((BASE / "ROOT_REVIEW.json").read_bytes(), cfg["root_review"], "independent controller peer")
    manifest_raw = (BASE / "MANIFEST.json").read_bytes()
    verify_bytes(manifest_raw, cfg["manifest"], "frozen remaining-one manifest")
    basis_raw = (BASE / "BASE_RESTORATION.json").read_bytes()
    verify_bytes(basis_raw, cfg["baseline_restoration"], "unchanged accepted-original basis")
    observation_raw = (BASE / "TOOLCHAIN_OBSERVED.json").read_bytes()
    verify_bytes(observation_raw, cfg["toolchain_observed"], "observed toolchain inventory")
    manifest, basis, observation = map(strict_json, (manifest_raw, basis_raw, observation_raw))
    originals = validate_manifest(manifest, basis)
    require(cfg["scope"] == manifest["scope"], "configuration scope")
    require(cfg["toolchain_root"] == str(TOOLCHAIN) and cfg["transport_root"] == str(TRANSPORT),
            "fixed local paths")
    require(shutil.which("zstd") is not None, "zstd prerequisite")
    output, work = TRANSPORT / "evidence03", TRANSPORT / "work03"
    require(not output.exists() and not output.is_symlink(), "single local invocation latch")
    require(not work.exists() and not work.is_symlink(), "unused local work directory")
    output.mkdir()
    result = {"schema": "p196-native4-remaining-one-local-verification-result-v1", "status": "SETUP_STARTED",
        "source_checkpoint": manifest["source_checkpoint"], "scope": manifest["scope"],
        "distribution_qualification": "LOCAL_QUALIFIED_OBSERVED_LEAN4.19",
        "canonical_acceptance": False, "old_source_compiles": 0, "old_proof_replays": 0,
        "original_actions_acquisitions": 0, "new_network_requests": 0,
        "subjects": [{"module": x["module"], "source": x["source"],
            "source_git_blob": x["source"]["git_blob"], "prior_status": SUBJECT_PRIOR_STATUS[x["module"]],
            "status": "NOT_INVOKED"} for x in manifest["subjects"]]}
    atomic_json(output / "STARTED.json", result)
    atomic_json(output / "RESULT.json", result)
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGALRM):
        signal.signal(sig, terminate)
    signal.alarm(7200)
    exit_code = 2
    passed = set()
    try:
        work.mkdir()
        for name, data in (("INPUTS.original.json", config_raw), ("MANIFEST.original.json", manifest_raw),
                           ("BASE_RESTORATION.original.json", basis_raw),
                           ("TOOLCHAIN_OBSERVED.original.json", observation_raw)):
            (output / name).write_bytes(data)
        for review in manifest["source_reviews"]:
            data = (BASE / "reviews" / (review["git_blob"] + ".json")).read_bytes()
            verify_bytes(data, review, "closed mathematical source peer")
        bundle = manifest["foundation_bundle"]
        prior_raw = (BASE / "PREVIOUS_RESULT.json").read_bytes()
        restoration_raw = (BASE / "PREVIOUS_RESTORATION.json").read_bytes()
        verify_bytes(prior_raw, cfg["previous_result"], "exact preceding local Native4 result")
        verify_bytes(restoration_raw, cfg["previous_restoration"], "exact original import restoration receipt")
        prior, restoration = strict_json(prior_raw), strict_json(restoration_raw)
        require(prior["status"] == "SUBJECT_FAILURES_PRESERVED" and
                tuple((x["module"], x["source_git_blob"]) for x in prior["subjects"]) == PRIOR_SUBJECTS,
                "exact previous source identities")
        require([x["status"] for x in prior["subjects"]] ==
                ["LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS", "LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                 "LOCAL_COMPILE_FAILED", "LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS"],
                "only the prior failed subject may be invoked")
        require(manifest["reused_previous_successes"] == [prior["subjects"][1]],
                "complete exact prior Image execution and object")
        require(prior["distribution_qualification"] == "LOCAL_QUALIFIED_OBSERVED_LEAN4.19" and
                prior["canonical_acceptance"] is False and
                prior["toolchain_before"]["status"] == "ALL_OBSERVED_ENTRIES_EXACT" and
                prior["toolchain_after"]["status"] == "ALL_OBSERVED_ENTRIES_EXACT",
                "preserved complete local distribution qualification")
        old_selected = {x["module"]: x for x in restoration["selected"]}
        require(len(old_selected) == 16 and
                all(row == old_selected[row["module"]] for row in bundle["selected"]) and
                restoration["retained_commit"] == bundle["retained_commit"],
                "six unchanged objects selected from the exact prior sixteen")
        (output / "PREVIOUS_RESULT.original.json").write_bytes(prior_raw)
        (output / "PREVIOUS_RESTORATION.original.json").write_bytes(restoration_raw)
        result["previous_result"] = cfg["previous_result"]
        result["previous_restoration"] = cfg["previous_restoration"]
        result["new_foundation_archive_passes"] = 0
        result["toolchain_before"] = check_toolchain(observation)
        atomic_json(output / "TOOLCHAIN_BEFORE.json", result["toolchain_before"])
        lean = TOOLCHAIN / "bin" / "lean"
        env = dict(os.environ)
        for name in ("GH_TOKEN", "GITHUB_TOKEN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
                     "LD_LIBRARY_PATH", "LD_PRELOAD", "ELAN_TOOLCHAIN"):
            env.pop(name, None)
        version = run_process([str(lean), "--version"], BASE, env,
            output / "lean-version.stdout.txt", output / "lean-version.stderr.txt",
            60, 1073741824, 1048576, 1048576)
        require(version["returncode"] == 0 and version["termination"] is None, "Lean version process")
        require((output / "lean-version.stdout.txt").read_text().strip() == observation["reported_version"],
                "exact Lean4.19 version")
        result["version_process"] = version
        source_root, old_library, new_library = work / "src", work / "original-lib", work / "new-lib"
        old_pool = TRANSPORT / "work01" / "original-lib"
        for path in (source_root, old_library, new_library):
            path.mkdir()
        for row in manifest["subjects"]:
            data = (BASE / row["stored_source"]).read_bytes()
            verify_bytes(data, row["source"], "exact new source")
            imports = re.findall(r"^import\s+(\S+)\s*$", data.decode(), re.MULTILINE)
            require(imports == row["imports"], "full current source import header")
            destination = source_root / module_file(row["module"], ".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            destination.chmod(0o444)
            retained = output / "sources" / (row["module"] + ".lean.txt")
            retained.parent.mkdir(parents=True, exist_ok=True)
            retained.write_bytes(data)
        result["status"] = "VERIFYING_SIX_EXISTING_ORIGINAL_BYTES"
        atomic_json(output / "RESULT.json", result)
        reused = []
        for original in bundle["selected"]:
            path = old_pool / module_file(original["module"], ".olean")
            require(path.is_file() and not path.is_symlink() and path.stat().st_mode & 0o222 == 0,
                    "existing original is a read-only regular file")
            actual_pin = pin_file(path)
            require(all(actual_pin[k] == original["object"][k] for k in ("bytes", "sha256")),
                    "existing original byte identity")
            reused.append({"module": original["module"], "object": actual_pin,
                           "source_sha256": original["source_sha256"],
                           "qualification": original["qualification"]})
            destination = old_library / module_file(original["module"], ".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            require(not destination.exists() and not destination.is_symlink(), "fresh selected original link")
            os.link(path, destination, follow_symlinks=False)
            require(destination.stat().st_ino == path.stat().st_ino and
                    destination.stat().st_dev == path.stat().st_dev, "exact existing original hard link")
        result["foundation_reuse"] = {"status": "SIX_EXISTING_ORIGINAL_BYTES_EXACT",
            "original_restoration": cfg["previous_restoration"], "originals": reused,
            "new_archive_passes": 0, "old_source_compiles": 0, "old_proof_replays": 0}
        atomic_json(output / "FOUNDATION_REUSE.json", result["foundation_reuse"])
        recent = manifest["reused_previous_successes"][0]
        recent_path = TRANSPORT / "work02" / "new-lib" / module_file(recent["module"], ".olean")
        require(recent_path.is_file() and not recent_path.is_symlink() and
                recent_path.stat().st_mode & 0o222 == 0, "existing Image object is read-only")
        require(pin_file(recent_path) == recent["object"], "existing original Image raw bytes")
        recent_destination = old_library / module_file(recent["module"], ".olean")
        recent_destination.parent.mkdir(parents=True, exist_ok=True)
        require(not recent_destination.exists() and not recent_destination.is_symlink(),
                "fresh Image dependency link")
        os.link(recent_path, recent_destination, follow_symlinks=False)
        require(recent_destination.stat().st_ino == recent_path.stat().st_ino and
                recent_destination.stat().st_dev == recent_path.stat().st_dev,
                "exact existing Image hard link")
        result["recent_original_reuse"] = {
            "status": "ORIGINAL_IMAGE_SOURCE_EXECUTION_AXIOMS_AND_RAW_BYTES_EXACT",
            "original_result": cfg["previous_result"], "original": recent,
            "distribution_qualification": prior["distribution_qualification"],
            "canonical_acceptance": False, "old_proof_replays": 0}
        atomic_json(output / "RECENT_ORIGINAL_REUSE.json", result["recent_original_reuse"])
        actual = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual == {module_file(n, ".olean").as_posix() for n in originals},
                "only the seven exact selected original files")
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, work / "import-lib", originals, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        env["LEAN_PATH"] = str(work / "import-lib")
        result["status"] = "VERIFYING_ONE_CORRECTED_SOURCE"
        atomic_json(output / "RESULT.json", result)
        subject_names = set(dict(SUBJECTS))
        for index, subject in enumerate(manifest["subjects"]):
            row = result["subjects"][index]
            module = subject["module"]
            required = subject_names.intersection(subject["imports"])
            if not required <= passed:
                row.update(status="BLOCKED_BY_FAILED_SUBJECT", unmet_dependencies=sorted(required-passed))
                atomic_json(output / "RESULT.json", result)
                continue
            relative = module_file(module, ".lean")
            source = source_root / relative
            object_path = new_library / module_file(module, ".olean")
            require(not object_path.exists() and not object_path.is_symlink(), "fresh subject output")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")
            directory = output / "subjects" / module
            directory.mkdir(parents=True)
            row.update(status="LOCAL_INVOCATION_STARTED",
                       source_changed=(subject["source"]["git_blob"] != dict(PRIOR_SUBJECTS)[module]))
            atomic_json(directory / "STARTED.json", row)
            atomic_json(output / "RESULT.json", result)
            process = run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()],
                source_root, env, directory / "STDOUT.txt", directory / "STDERR.txt",
                1200, 6442450944, 67108864, 33554432)
            row["execution"] = process
            atomic_json(directory / "PROCESS.json", process)
            atomic_json(output / "RESULT.json", result)
            verify_bytes(source.read_bytes(), subject["source"], "post-invocation source")
            if process["returncode"] != 0 or process["termination"] is not None:
                row["status"] = "LOCAL_COMPILE_FAILED"
                if object_path.exists():
                    row["partial_object"] = pin_file(object_path)
                    shutil.copyfile(object_path, directory / "PARTIAL_UNACCEPTED.olean.bin")
                    object_path.unlink()
            else:
                require(object_path.is_file(), "successful compiler output missing")
                data = object_path.read_bytes()
                require(len(data) <= 67108864, "subject object size limit")
                row["object"] = pin_bytes(data)
                retained_object = directory / "ORIGINAL.olean.bin"
                shutil.copyfile(object_path, retained_object)
                require(pin_file(retained_object) == row["object"], "retained original object copy")
                retained_object.chmod(0o444)
                row["retained_original_object"] = row["object"]
                atomic_json(directory / "ORIGINAL_OBJECT.json",
                            retain_envelope(data, module, subject["source"], process))
                try:
                    audit = audit_axioms((directory / "STDOUT.txt").read_text(),
                                         module, subject["axiom_commands"])
                    object_path.chmod(0o444)
                    row.update(status="LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS", axioms=audit)
                    passed.add(module)
                except BaseException as error:
                    if isinstance(error, (KeyboardInterrupt, SystemExit)) or (
                            isinstance(error, RuntimeError) and
                            str(error).startswith("controller interrupted by signal ")):
                        raise
                    passed.discard(module)
                    row.update(status="LOCAL_AXIOM_OUTPUT_REJECTED", audit_error=str(error))
                    object_path.unlink()
            atomic_json(directory / "EXECUTION.json", row)
            atomic_json(output / "RESULT.json", result)
        result["originals_after"] = []
        for original in bundle["selected"]:
            actual = pin_file(old_library / module_file(original["module"], ".olean"))
            require(all(actual[k] == original["object"][k] for k in ("bytes", "sha256")),
                    "original import unchanged after new verification")
            result["originals_after"].append({"module": original["module"], "object": actual})
        require(pin_file(recent_path) == recent["object"] and
                pin_file(recent_destination) == recent["object"], "original Image remains exact")
        result["originals_after"].append({"module": recent["module"], "object": recent["object"],
                                         "distribution_qualification": prior["distribution_qualification"]})
        result["toolchain_after"] = check_toolchain(observation)
        atomic_json(output / "TOOLCHAIN_AFTER.json", result["toolchain_after"])
        result["status"] = "ONE_CORRECTED_SOURCE_LOCAL_QUALIFIED_PASS" if len(passed) == 1 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        exit_code = 0 if len(passed) == 1 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
        for row in result["subjects"]:
            if row["status"] == "LOCAL_INVOCATION_STARTED":
                row["status"] = "UNKNOWN_INTERRUPTED_WITHOUT_FINAL_PROCESS_RECORD"
                path = work / "new-lib" / module_file(row["module"], ".olean")
                if path.is_file():
                    row["partial_unqualified_object"] = pin_file(path)
                    directory = output / "subjects" / row["module"]
                    shutil.copyfile(path, directory / "INTERRUPTED_UNQUALIFIED.olean.bin")
    finally:
        signal.alarm(0)
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["completed_execution_records"] = sum("execution" in r for r in result["subjects"])
        result["started_subject_markers"] = sum((output / "subjects" / r["module"] / "STARTED.json").is_file()
                                                for r in result["subjects"])
        result["compiler_invocation_count_qualification"] = "Completed records are a lower bound if a started marker lacks its final process record."
        atomic_json(output / "RESULT.json", result)
        print(json.dumps({"result": pin_file(output / "RESULT.json"), "status": result["status"],
                          "completed_execution_records": result["completed_execution_records"]}), flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
