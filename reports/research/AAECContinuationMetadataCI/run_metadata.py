#!/usr/bin/env python3
"""Run existing metadata checks on one detached report tree; never invoke proofs or publish refs."""
import ast
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time

CONTROL_ROOT = Path(__file__).resolve().parents[3]
PACKAGE = CONTROL_ROOT / "reports/research/AAECContinuationMetadataCI"
MANIFEST = PACKAGE / "input_manifest.json"
WORKFLOW = CONTROL_ROOT / ".github/workflows/research-aaec-continuation-metadata.yml"
ROOT = Path(os.environ["AAEC_TARGET_ROOT"]).resolve()
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-continuation-metadata" / (
    "run_" + os.environ["GITHUB_RUN_ID"] + "_attempt_" + os.environ["GITHUB_RUN_ATTEMPT"])
MEMORY = 8 * 1024**3
SECONDS = 1200
FLOOR = 180 * 1024**2
BRANCH = "research/aaec-continuation-metadata-01"
TARGET = "68cb773671f791843d46a3371da3715adca205ed"
TARGET_TREE = "a26be4ed125a501ecbc6d3ac36c74a74aafd0766"
BASE = "c7eef3eda285ce73899d25a204469d806f02dd2d"
REPORT_PREFIX = "reports/research/AAECContinuationCheckpoint/"
MAX_FILE = 32 * 1024**2
MAX_RAW = 64 * 1024**2
MAX_GZIP = 8 * 1024**2
MAX_FILES = 256
CHUNK = 12 * 1024
MAX_FRAMES = 1024

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def command(argv, cwd=ROOT):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()

def write_json(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temp, path)

def pin(path, row):
    require(path.is_file() and not path.is_symlink(), "Missing regular pinned file: " + str(path))
    require(digest(path) == row["sha256"], "Pinned bytes changed: " + str(path))
    require(path.stat().st_size == row["bytes"], "Pinned size changed: " + str(path))

def inputs():
    raw = MANIFEST.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == os.environ["EXPECTED_MANIFEST_SHA256"],
            "Manifest does not match workflow pin")
    m = json.loads(raw)
    require(m["schema"] == "p196-continuation-metadata-ci-v1", "Manifest schema")
    require(m["branch"] == BRANCH and m["target_commit"] == TARGET
            and m["target_tree"] == TARGET_TREE and m["baseline_commit"] == BASE, "Scope drift")
    require(m["resources"] == {"one_cpu": True, "address_space_bytes": MEMORY,
            "cpu_seconds_per_command": SECONDS, "wall_seconds_per_command": SECONDS,
            "prelaunch_free_bytes": FLOOR}, "Resource drift")
    require(m["transport_bounds"] == {"max_file_bytes": MAX_FILE, "max_raw_bytes": MAX_RAW,
            "max_gzip_bytes": MAX_GZIP, "max_files": MAX_FILES, "chunk_bytes": CHUNK,
            "max_frames": MAX_FRAMES}, "Transport drift")
    require(digest(__file__) == os.environ["EXPECTED_HELPER_SHA256"] == m["helper_sha256"],
            "Supervisor pin changed")
    yaml = WORKFLOW.read_text()
    for value, token in [(os.environ["EXPECTED_MANIFEST_SHA256"], "@MANIFEST_SHA256@"),
                         (os.environ["EXPECTED_HELPER_SHA256"], "@HELPER_SHA256@")]:
        require(yaml.count(value) == 1, "Workflow control pin must occur once")
        yaml = yaml.replace(value, token)
    require(hashlib.sha256(yaml.encode()).hexdigest() == m["workflow_template_sha256"],
            "Workflow template changed")
    require(ROOT != CONTROL_ROOT and not ROOT.is_relative_to(CONTROL_ROOT)
            and not CONTROL_ROOT.is_relative_to(ROOT), "Control and report checkouts overlap")
    require(not OUT.is_relative_to(ROOT) and not OUT.is_relative_to(CONTROL_ROOT),
            "Output is inside a checked tree")
    for rel, row in m["control_files"].items():
        pin(CONTROL_ROOT / rel, row)
    for rel, row in {**m["target_policy_files"], **m["report_files"]}.items():
        p = PurePosixPath(rel)
        require(not p.is_absolute() and ".." not in p.parts and str(p) == rel, "Unsafe relative input")
        pin(ROOT / rel, row)
    require(command(["git", "rev-parse", "HEAD"], CONTROL_ROOT) == os.environ["GITHUB_SHA"],
            "Control checkout/head mismatch")
    require(command(["git", "rev-parse", "HEAD"]) == TARGET
            and command(["git", "rev-parse", "HEAD^{tree}"]) == TARGET_TREE, "Report checkout changed")
    require(command(["git", "rev-parse", "--abbrev-ref", "HEAD"]) == "HEAD",
            "Report checkout is not detached")
    require(os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_EVENT_NAME"] == "push",
            "Wrong activation event or branch")
    require(command(["git", "status", "--porcelain", "--untracked-files=no", "--",
                     "lean", "tools", ".github", "reports", "research", "results", "AGENTS.md"]) == "",
            "Protected report input changed")
    working_tree_catalog_only()
    return m

def floor():
    observed = {str(p): shutil.disk_usage(p).free for p in (ROOT, OUT.parent)}
    require(all(v >= FLOOR for v in observed.values()), "Insufficient existing disk headroom")
    return observed

def catalog_outputs():
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    return [str(x) for x in OUTPUTS]

def working_tree_catalog_only():
    allowed = set(catalog_outputs())
    changed = set(command(["git", "diff", "--name-only"]).splitlines())
    added = set(command(["git", "ls-files", "--others", "--exclude-standard"]).splitlines())
    require((changed | added) <= allowed, "Unexpected working tree output: " + repr(sorted((changed | added) - allowed)))

def catalog_inventory():
    rows = {}
    for rel in catalog_outputs():
        p = PurePosixPath(rel)
        require(not p.is_absolute() and ".." not in p.parts and str(p) == rel, "Unsafe catalog output")
        path = ROOT / rel
        require(path.is_file() and not path.is_symlink(), "Catalog output is absent or nonregular: " + rel)
        rows[rel] = {"sha256": digest(path), "bytes": path.stat().st_size,
                     "git_blob": command(["git", "hash-object", "--no-filters", str(path)]),
                     "mode": "100644"}
    return rows

def preflight(m):
    require(not OUT.exists(), "Fresh output directory already exists")
    OUT.mkdir(parents=True)
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "",
            "Detached report checkout is not clean")
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, TARGET], cwd=ROOT, check=True, timeout=30)
    expected = set(m["report_files"])
    delta = command(["git", "diff", "--name-status", "--no-renames", BASE, TARGET]).splitlines()
    observed = {}
    for line in delta:
        fields = line.split("\t")
        require(len(fields) == 2 and fields[0] == "A" and fields[1].startswith(REPORT_PREFIX),
                "Report target changed outside its frozen added prefix")
        require(not fields[1].endswith(".lean"), "Archival Lean source lacks non-active suffix")
        observed[fields[1]] = fields[0]
    require(set(observed) == expected and len(expected) == 379, "Frozen report inventory changed")
    actual_report = command(["git", "ls-tree", "-r", "--full-tree", TARGET, "--",
                             REPORT_PREFIX]).splitlines()
    actual_map = {}
    for line in actual_report:
        meta, rel = line.split("\t", 1)
        mode, kind, blob = meta.split(" ")
        require(mode == "100644" and kind == "blob", "Unexpected report entry kind")
        actual_map[rel] = blob
    require(actual_map == {p: r["git_blob"] for p, r in m["report_files"].items()},
            "Report tree/blob inventory mismatch")
    for rel, tree in m["protected_tree_ids"].items():
        require(command(["git", "rev-parse", TARGET + ":" + rel]) == tree,
                "Protected tree identity differs: " + rel)
    control_expected = set(m["control_files"]) | {
        str(MANIFEST.relative_to(CONTROL_ROOT)), str(WORKFLOW.relative_to(CONTROL_ROOT))}
    control_delta = command(["git", "diff", "--name-status", "--no-renames", BASE, "HEAD"],
                            CONTROL_ROOT).splitlines()
    require(set(control_delta) == {"A\t" + p for p in control_expected},
            "CI input has unexpected changes")
    parent = (PACKAGE / "history/PARENT_HOSTED_HELPER.py").read_text()
    current = Path(__file__).read_text()
    parent_nodes = {x.name: x for x in ast.parse(parent).body if isinstance(x, ast.FunctionDef)}
    current_nodes = {x.name: x for x in ast.parse(current).body if isinstance(x, ast.FunctionDef)}
    common = {}
    for name, expected_hash in m["unchanged_functions"].items():
        a = ast.get_source_segment(parent, parent_nodes[name])
        b = ast.get_source_segment(current, current_nodes[name])
        require(a == b and hashlib.sha256(b.encode()).hexdigest() == expected_hash,
                "Reviewed metadata/watchdog function changed: " + name)
        common[name] = expected_hash
    require(len(common) == 11, "Common function inventory changed")
    before = catalog_inventory()
    write_json("CATALOG_BEFORE.json", {"input_commit": TARGET, "files": before})
    for rel in sorted(control_expected):
        target = OUT / "input_controls" / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(CONTROL_ROOT / rel, target)
    write_json("SOURCE_PREFLIGHT.json", {"status": "PASS", "input_commit": TARGET,
        "input_tree": TARGET_TREE, "control_commit": os.environ["GITHUB_SHA"],
        "baseline_commit": BASE, "report_paths": sorted(expected),
        "manifest_sha256": digest(MANIFEST), "helper_sha256": digest(__file__),
        "workflow_sha256": digest(WORKFLOW), "protected_trees": m["protected_tree_ids"],
        "unchanged_function_hashes": common, "free_bytes": floor(),
        "data_only": True, "compiler_invocations": 0, "solver_invocations": 0,
        "report_or_remote_ref_writes": 0, "old_ready_fixture_unchanged": True})

def local_catalog_tree(changed):
    index = OUT / "internal/catalog.index"
    index.parent.mkdir(parents=True, exist_ok=False)
    require(not index.exists(), "Private index already exists")
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    subprocess.run(["git", "read-tree", TARGET], cwd=ROOT, env=env, check=True, timeout=30)
    for rel, row in sorted(changed.items()):
        require(rel in set(catalog_outputs()), "Noncatalog staging refused")
        blob = subprocess.check_output(["git", "hash-object", "-w", "--no-filters", str(ROOT / rel)],
                                       cwd=ROOT, text=True, timeout=30).strip()
        require(blob == row["git_blob"], "Generated object changed while staging")
        subprocess.run(["git", "update-index", "--add", "--cacheinfo", "100644", blob, rel],
                       cwd=ROOT, env=env, check=True, timeout=30)
    tree = subprocess.check_output(["git", "write-tree"], cwd=ROOT, env=env,
                                   text=True, timeout=30).strip()
    actual = command(["git", "diff", "--name-only", TARGET, tree]).splitlines()
    require(set(actual) == set(changed), "Local candidate tree changed unexpected paths")
    return tree

def export_bytes(export, rel, path):
    p = PurePosixPath(rel)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == rel, "Unsafe export path")
    require(path.is_file() and not path.is_symlink()
            and stat.S_ISREG(path.stat().st_mode), "Export is not a regular file")
    size = path.stat().st_size
    require(size <= MAX_FILE, "Export file exceeds fixed transport bound")
    destination = export / rel
    destination.parent.mkdir(parents=True, exist_ok=True)
    require(not destination.exists(), "Duplicate export name")
    shutil.copyfile(path, destination)
    row = {"sha256": digest(destination), "bytes": size}
    require(row["sha256"] == digest(path) and destination.stat().st_size == size,
            "Export copy identity mismatch")
    with destination.open("rb") as stream:
        h = hashlib.sha1(("blob " + str(size) + "\0").encode())
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    row["git_blob"] = h.hexdigest()
    return row

def process_group_sample(group):
    ticks = os.sysconf("SC_CLK_TCK")
    page = os.sysconf("SC_PAGE_SIZE")
    live = []
    for item in Path("/proc").iterdir():
        if not item.name.isdigit():
            continue
        try:
            raw = (item / "stat").read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) != group:
                continue
            pid = int(item.name)
            argv = (item / "cmdline").read_bytes().split(b"\0")
            live.append({"pid": pid, "start_ticks": int(fields[19]),
                "cpu_seconds_including_reaped_children": sum(int(fields[j]) for j in (11,12,13,14)) / ticks,
                "rss_bytes": max(0, int(fields[21])) * page,
                "affinity": sorted(os.sched_getaffinity(pid)),
                "argv": [x.decode(errors="replace") for x in argv if x]})
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError, IndexError):
            continue
    return live

def bounded(label, argv, env=None):
    work = OUT / label
    work.mkdir(parents=True, exist_ok=False)
    cpu = min(os.sched_getaffinity(0))
    free = floor()
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {cpu})
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    child = None
    trigger = None
    seen = {}
    peak_rss = 0
    peak_cpu = 0.0
    write_json(label + "/START.json", {"status": "RUNNING", "argv": argv, "cwd": str(ROOT),
        "resources": {"affinity": [cpu], "address_space_bytes_per_process": MEMORY,
                      "cpu_seconds": SECONDS, "whole_invocation_wall_seconds": SECONDS},
        "free_bytes": free})
    try:
        with (work / "stdout.log").open("xb") as out, (work / "stderr.log").open("xb") as err:
            child = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=out, stderr=err,
                                     preexec_fn=limits, start_new_session=True)
            write_json(label + "/CHILD.json", {"pid": child.pid, "process_group": child.pid})
            while child.poll() is None:
                live = process_group_sample(child.pid)
                rss = sum(x["rss_bytes"] for x in live)
                elapsed_cpu = sum(x["cpu_seconds_including_reaped_children"] for x in live)
                peak_rss = max(peak_rss, rss)
                peak_cpu = max(peak_cpu, elapsed_cpu)
                for row in live:
                    key = str(row["pid"]) + ":" + str(row["start_ticks"]) + ":" + repr(row["argv"])
                    seen[key] = row
                if any(x["affinity"] != [cpu] for x in live):
                    trigger = "CHILD_AFFINITY_CHANGED"
                if rss > MEMORY:
                    trigger = "OBSERVED_PROCESS_GROUP_RSS_LIMIT"
                if elapsed_cpu >= SECONDS:
                    trigger = "OBSERVED_PROCESS_GROUP_CPU_LIMIT"
                if time.monotonic() - start >= SECONDS:
                    trigger = "WHOLE_INVOCATION_WALL_LIMIT"
                if shutil.disk_usage(ROOT).free < FLOOR or shutil.disk_usage(OUT).free < FLOOR:
                    trigger = "EXISTING_DISK_HEADROOM_GUARD"
                if trigger is not None:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                time.sleep(0.10)
            rc = child.wait()
            remaining = process_group_sample(child.pid)
            if remaining:
                trigger = trigger or "CHILDREN_REMAINED_AFTER_VERIFIER_EXIT"
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    except BaseException as exc:
        if child is not None and child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
        write_json(label + "/CONTROLLER_EXCEPTION.json", {
            "error": str(exc), "native_returncode": child.returncode if child is not None else None,
            "wall_seconds": time.monotonic() - start})
        raise
    elapsed = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu_used = (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime)
    if elapsed > SECONDS:
        trigger = trigger or "WHOLE_INVOCATION_WALL_LIMIT"
    if cpu_used > SECONDS:
        trigger = trigger or "REAPED_CHILD_CPU_LIMIT"
    receipt = {"status": "PASS" if rc == 0 and trigger is None else "FAILED_OR_INCOMPLETE",
        "native_returncode": rc, "wall_seconds": elapsed, "reaped_child_cpu_seconds": cpu_used,
        "watchdog_trigger": trigger, "peak_observed_process_group_rss_bytes": peak_rss,
        "peak_observed_process_group_cpu_seconds": peak_cpu, "observed_processes": list(seen.values()),
        "sampling_complete": False, "stdout_sha256": digest(work / "stdout.log"),
        "stderr_sha256": digest(work / "stderr.log")}
    write_json(label + "/receipt.json", receipt)
    print(json.dumps({"record": label + "/receipt.json", "status": receipt["status"],
                      "native_returncode": rc, "wall_seconds": elapsed,
                      "watchdog_trigger": trigger}), flush=True)
    return receipt

def metadata(m):
    require(json.loads((OUT / "SOURCE_PREFLIGHT.json").read_bytes())["status"] == "PASS", "Preflight missing")
    existing = ROOT / ".github/workflows/verify.yml"
    lines = existing.read_text().splitlines()
    starts = [i for i, line in enumerate(lines) if line.strip() == "python3 - <<'PY'"]
    require(len(starts) == 1, "Authoritative history-fetch block changed")
    start = starts[0]
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    script = "\n".join(line[indent:] for line in lines[start+1:end]) + "\n"
    history = OUT / "historical_snapshot_fetch.py"
    history.write_text(script)
    plan = [
        ("history_fetch", ["python3", "-B", str(history)]),
        ("metadata_01_tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("metadata_02_catalog_write", ["python3", "-B", "tools/research_catalog.py", "--write"]),
        ("metadata_03_catalog_check", ["python3", "-B", "tools/research_catalog.py", "--check"]),
        ("metadata_04_references", ["python3", "-B", "tools/check_references.py", "--check"]),
        ("metadata_05_checkpoints", ["python3", "-B", "tools/audit_checkpoints.py", "--check"]),
        ("metadata_06_preservation", ["python3", "-B", "tools/audit_preservation.py", "--check"]),
        ("metadata_07_alert", ["python3", "-B", "calculation/new_structures/U44/test_alert_check.py"]),
    ]
    steps = []
    write_json("METADATA_PLAN.json", {"commands": plan, "historical_fetch_sha256": digest(history),
               "authoritative_workflow_sha256": digest(existing)})
    for label, argv in plan:
        inputs()
        receipt = bounded(label, argv, dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        steps.append({"label": label, "status": receipt["status"], "native_returncode": receipt["native_returncode"]})
        write_json("METADATA_RECEIPT.json", {"status": "INCOMPLETE", "steps": steps})
        if receipt["status"] != "PASS":
            write_json("METADATA_RECEIPT.json", {"status": "FAILED_OR_INCOMPLETE", "steps": steps})
            return 1
    inputs()
    working_tree_catalog_only()
    generated = {}
    for rel in catalog_outputs():
        path = ROOT / rel
        if path.is_file():
            target = OUT / "generated_catalog" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            generated[rel] = {"sha256": digest(path), "bytes": path.stat().st_size}
    write_json("GENERATED_CATALOG.json", {"files": generated})
    write_json("METADATA_RECEIPT.json", {"status": "PASS", "steps": steps})
    return 0

def emit_transport(export, rows):
    transport = OUT / "transport"
    transport.mkdir(parents=True, exist_ok=False)
    compressed = {}
    total = 0
    for seq, (rel, row) in enumerate(sorted(rows.items())):
        destination = transport / (str(seq).zfill(4) + ".gz")
        with (export / rel).open("rb") as source, destination.open("xb") as target:
            with gzip.GzipFile(filename="", mode="wb", fileobj=target, compresslevel=6, mtime=0) as zipped:
                shutil.copyfileobj(source, zipped, length=1024 * 1024)
        size = destination.stat().st_size
        total += size
        require(total <= MAX_GZIP, "Compressed transport exceeds fixed bound; raw artifact remains")
        compressed[rel] = {**row, "gzip_sha256": digest(destination), "gzip_bytes": size,
                           "chunks": (size + CHUNK - 1) // CHUNK, "sequence": seq}
    manifest = {"schema": "AAEC_METADATA_TRANSPORT_V1", "target_commit": TARGET,
        "target_tree": TARGET_TREE, "control_commit": os.environ["GITHUB_SHA"],
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "codec": "gzip+base64", "chunk_bytes": CHUNK, "files": compressed,
        "raw_bytes": sum(x["bytes"] for x in compressed.values()), "gzip_bytes": total,
        "mathematical_acceptance": False, "metadata_status_is_in_result_json": True,
        "excluded_artifact_index_members": ["ARTIFACT_INDEX.json", "TRANSPORT_MANIFEST.json",
                                            "RETENTION_SUPERVISOR.json"]}
    manifest_raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    require(len(manifest_raw) <= 256 * 1024, "Transport manifest too large")
    manifest_hash = hashlib.sha256(manifest_raw).hexdigest()
    (export / "TRANSPORT_MANIFEST.json").write_bytes(manifest_raw)
    manifest_chunks = (len(manifest_raw) + CHUNK - 1) // CHUNK
    total_frames = 2 + manifest_chunks + sum(x["chunks"] for x in compressed.values())
    require(total_frames <= MAX_FRAMES, "Transport frame bound exceeded")
    def emit(value):
        print("AAEC_METADATA_V1 " + json.dumps(value, sort_keys=True, separators=(",", ":")), flush=True)
    emit({"kind": "begin", "manifest_sha256": manifest_hash, "manifest_bytes": len(manifest_raw),
          "manifest_chunks": manifest_chunks, "file_count": len(compressed),
          "target_commit": TARGET, "control_commit": os.environ["GITHUB_SHA"]})
    for i in range(manifest_chunks):
        emit({"kind": "manifest_chunk", "index": i,
              "data": base64.b64encode(manifest_raw[i*CHUNK:(i+1)*CHUNK]).decode()})
    for rel, row in sorted(compressed.items()):
        path = transport / (str(row["sequence"]).zfill(4) + ".gz")
        with path.open("rb") as stream:
            for i in range(row["chunks"]):
                part = stream.read(CHUNK)
                require(part, "Compressed transport truncated")
                emit({"kind": "file_chunk", "path": rel, "index": i,
                      "data": base64.b64encode(part).decode()})
            require(stream.read(1) == b"", "Compressed transport has extra bytes")
    emit({"kind": "complete", "manifest_sha256": manifest_hash,
          "file_count": len(compressed), "frame_count": total_frames,
          "target_commit": TARGET, "control_commit": os.environ["GITHUB_SHA"],
          "mathematical_acceptance": False})

def retain_metadata(m):
    integrity = True
    try:
        inputs()
    except BaseException as exc:
        integrity = False
        write_json("FINAL_INTEGRITY_FAILURE.json", {"error": str(exc), "no_acceptance_inferred": True})
    meta_path = OUT / "METADATA_RECEIPT.json"
    before_path = OUT / "CATALOG_BEFORE.json"
    meta = json.loads(meta_path.read_bytes()) if meta_path.is_file() else {}
    before = json.loads(before_path.read_bytes()).get("files", {}) if before_path.is_file() else {}
    complete = integrity and meta.get("status") == "PASS" and len(meta.get("steps", [])) == 8 \
        and all(x.get("status") == "PASS" and x.get("native_returncode") == 0 for x in meta["steps"])
    after = {}
    if integrity:
        try:
            after = catalog_inventory()
        except BaseException as exc:
            complete = False
            write_json("CATALOG_INVENTORY_FAILURE.json", {"error": str(exc), "no_acceptance_inferred": True})
    require(set(before) == set(after) or not complete, "Catalog output inventory changed")
    changed = {p: row for p, row in after.items() if before.get(p) != row}
    tree = local_catalog_tree(changed) if complete else None
    write_json("CATALOG_DELTA.json", {"input_commit": TARGET, "input_tree": TARGET_TREE,
        "complete_before_inventory": before, "complete_after_inventory": after,
        "changed_paths": sorted(changed), "changed_files": changed,
        "all_outputs_source": "research_catalog.OUTPUTS", "candidate_tree": tree,
        "partial_on_failure": not complete})
    result = {"schema": "p196-continuation-metadata-result-v1",
        "status": "PASS_METADATA_CANDIDATE_TREE" if complete else "FAILED_OR_INCOMPLETE",
        "target_commit": TARGET, "target_tree": TARGET_TREE, "control_commit": os.environ["GITHUB_SHA"],
        "proposed_local_tree": tree, "proposed_parent": TARGET,
        "catalog_delta_sha256": digest(OUT / "CATALOG_DELTA.json"),
        "metadata_receipt_sha256": digest(meta_path) if meta_path.is_file() else None,
        "changed_generated_count": len(changed), "changed_generated_files": changed,
        "all_generated_count": len(after), "all_control_and_report_pins_unchanged": integrity,
        "all_eight_existing_commands_passed": complete, "report_source_changed": False,
        "active_proof_source_changed": False, "new_compiler_invocations": 0,
        "new_solver_invocations": 0, "remote_ref_actions": 0,
        "mathematical_acceptance": False,
        "publication": "No commit or ref publication; root must review exact raw evidence, tree and fresh main."}
    write_json("RESULT.json", result)
    export = OUT / "export"
    export.mkdir(parents=True, exist_ok=False)
    candidates = []
    for path in sorted(OUT.rglob("*")):
        if not path.is_file():
            continue
        rel = str(path.relative_to(OUT))
        if rel.startswith(("generated_catalog/", "export/", "transport/", "internal/",
                           "retention_supervisor/")):
            continue
        candidates.append((rel, path))
    for rel in sorted(changed):
        candidates.append(("generated_catalog/" + rel, ROOT / rel))
    require(len(candidates) <= MAX_FILES - 1, "Too many export files")
    require(sum(p.stat().st_size for _, p in candidates) <= MAX_RAW, "Raw export total exceeds bound")
    rows = {rel: export_bytes(export, rel, path) for rel, path in candidates}
    require(len(rows) == len(candidates), "Duplicate export entries")
    index = {"schema": "p196-continuation-metadata-artifact-index-v1", "target_commit": TARGET,
        "control_commit": os.environ["GITHUB_SHA"], "files": rows,
        "excluded_members": ["ARTIFACT_INDEX.json", "TRANSPORT_MANIFEST.json", "RETENTION_SUPERVISOR.json"],
        "generated_files_exported": sorted(changed), "all_generated_hashes": after,
        "metadata_status": result["status"], "mathematical_acceptance": False}
    index_path = OUT / "ARTIFACT_INDEX.json"
    index_path.write_text(json.dumps(index, indent=2, sort_keys=True) + "\n")
    rows["ARTIFACT_INDEX.json"] = export_bytes(export, "ARTIFACT_INDEX.json", index_path)
    require(sum(r["bytes"] for r in rows.values()) <= MAX_RAW, "Indexed raw total exceeds bound")
    print(json.dumps({"record": "RESULT.json", "sha256": digest(OUT / "RESULT.json"),
                      "value": result}, sort_keys=True), flush=True)
    print(json.dumps({"artifact_index_sha256": digest(index_path), "file_count": len(rows),
                      "target_commit": TARGET, "output_directory": str(export)}), flush=True)
    emit_transport(export, rows)
    return 0 if complete else 1

def finalize():
    OUT.mkdir(parents=True, exist_ok=True)
    receipt = bounded("retention_supervisor", [sys.executable, "-B", __file__, "retain"],
                      dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
    for rel in ("retention_supervisor/stdout.log", "retention_supervisor/stderr.log"):
        path = OUT / rel
        if path.is_file():
            with path.open("r", errors="replace") as stream:
                for line in stream:
                    print(line, end="", flush=True)
    export = OUT / "export"
    if export.is_dir():
        target = export / "RETENTION_SUPERVISOR.json"
        require(not target.exists(), "Retention supervisor result already exists")
        target.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"record": "retention_supervisor/receipt.json", "value": receipt,
                      "scope": "Final transport supervisor record is outside the prebuilt artifact index"},
                     sort_keys=True), flush=True)
    return 0 if receipt["status"] == "PASS" else 1

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    require(mode in ("preflight", "metadata", "finalize", "retain"), "Expected one metadata lifecycle phase")
    try:
        if mode == "finalize":
            result = finalize()
        elif mode == "retain":
            result = retain_metadata(json.loads(MANIFEST.read_bytes()))
        else:
            manifest = inputs()
            if mode == "preflight":
                preflight(manifest)
                result = 0
            else:
                result = metadata(manifest)
    except BaseException as exc:
        if OUT.exists():
            write_json("CONTROLLER_FAILURE_" + mode + ".json", {"status": "FAILED_OR_INCOMPLETE",
                       "phase": mode, "error": str(exc), "no_acceptance_inferred": True})
        print(json.dumps({"controller_phase": mode, "error": str(exc)}), flush=True)
        raise
    sys.exit(result)
