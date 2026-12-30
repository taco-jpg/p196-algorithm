#!/usr/bin/env python3
"""Exact local staging for one explicitly selected NEW/strict-failed Gate02 attempt.
No downloads, provider builds, version probes, automatic retries, or gate edits.
Default action validates metadata only. Only --execute starts the frozen gate.
"""
from pathlib import Path, PurePosixPath
import argparse, copy, hashlib, json, os, re, shutil, signal, stat, subprocess, sys, tempfile, time

GATE_SHA = "56844ec578f64476e6f5b92a9bd61f8b5a1581b7dde06f610d614df577722d8b"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
RESTORED = "EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT"
MAX_PAYLOAD = 2 * 1024**3
MEMORY_RESERVE = 512 * 1024**2
OUTPUT_RESERVE = 256 * 1024**2
PRELOAD_SECONDS = 900
CHUNK = 1024**2
RUNTIME_SHAPE_SHA = "3e2cc5abc7f35494a8ff5fc5c71b804e71c854c8cfc2a96b6fae6ad72a4bd16d"
OFFICIAL_RUNTIME = "/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc/official/lean-4.19.0-linux"
ALTERNATE_RUNTIME = "/workspace/scratch/02f47ca1bccf/p196-root95-runtime-recovery147/lean-4.19.0-linux"
QUARANTINED_ORIGINALS = {
  "P196.NeutralNineCap.AlternatingOverflowFiniteJointPath": {
    "bytes": 4766,
    "git_blob": "66f3d8a5bed4e28c987707cb38b15aed3e763d97",
    "sha256": "fdcb7ebd1b3b137808a02fe69ee881fe3f369782ec38a648b0fae7db56550db9"
  },
  "P196.NeutralNineCap.AlternatingOverflowFiniteWidth": {
    "bytes": 1577,
    "git_blob": "49d10fa4c59b88096c55e66d17e4e503ecbefb60",
    "sha256": "6c7c64a77dab5e0212f82b64fd81b5f7bd3bd42e429c46ecaa7e3e388c0848b9"
  }
}

def safe_relative(value):
    p = PurePosixPath(value)
    if not value or p.is_absolute() or "\\" in value or any(x in ("", ".", "..") for x in value.split("/")):
        raise ValueError("Unsafe relative path")
    return p

def pin(path):
    p = Path(path); before = p.stat()
    if not stat.S_ISREG(before.st_mode):
        raise ValueError("Expected regular input: " + str(p))
    h = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    with p.open("rb") as f:
        for block in iter(lambda: f.read(CHUNK), b""):
            h.update(block); g.update(block)
    after = p.stat()
    if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) != (
            after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns):
        raise ValueError("File changed during read: " + str(p))
    return {"bytes": before.st_size, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def matches(got, expected):
    return all(got[k] == expected[k] for k in ("bytes", "sha256")) and (
        "git_blob" not in expected or got["git_blob"] == expected["git_blob"])

def require_pin(path, expected):
    actual = pin(path)
    if not matches(actual, expected):
        raise ValueError("Identity mismatch: " + str(path))
    return actual

def save(path, value):
    p = Path(path); p.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temp = p.with_name(p.name + ".writing")
    with temp.open("wb") as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    os.replace(temp, p)
    if p.read_bytes() != data:
        raise ValueError("Persistent JSON readback mismatch")
    return pin(p)

def load_bound(item):
    require_pin(item["path"], item["pin"])
    return json.loads(Path(item["path"]).read_bytes())

def copy_exact(source, destination, expected, executable=False, overwrite=False):
    source, destination = Path(source), Path(destination)
    if destination.exists() and not overwrite:
        raise FileExistsError(str(destination))
    destination.parent.mkdir(parents=True, exist_ok=True)
    before = source.stat()
    if not stat.S_ISREG(before.st_mode) or before.st_size != expected["bytes"]:
        raise ValueError("Source size/type mismatch")
    tmp = destination.with_name(destination.name + ".copying")
    h = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    count = 0
    created_tmp = False
    try:
        with source.open("rb") as src, tmp.open("xb") as dst:
            created_tmp = True
            for block in iter(lambda: src.read(CHUNK), b""):
                count += len(block); h.update(block); g.update(block); dst.write(block)
            dst.flush(); os.fsync(dst.fileno())
        after = source.stat()
        actual = {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
        if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) != (
                after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns):
            raise ValueError("Input changed while copied")
        if not matches(actual, expected):
            raise ValueError("Copied input differs from authority")
        require_pin(tmp, expected)
        os.chmod(tmp, 0o555 if executable else 0o444)
        os.replace(tmp, destination)
        require_pin(destination, expected)
        return actual
    finally:
        if created_tmp and tmp.exists():
            tmp.unlink()

def reject_active_or_passed(row, original_root):
    folder = original_root / "evidence" / row["short"]
    if not folder.exists():
        return
    for p in folder.glob("*/RESULT.json"):
        old = json.loads(p.read_bytes())
        if old.get("module") != row["module"]:
            raise ValueError("Conflicting prior module receipt")
        stages = old.get("stages", [])
        if old.get("status") != "STRICT_BUILD_FAILED_NO_ACCEPTANCE":
            raise ValueError("Prior active, accepted, or non-strict-failed attempt must not be selected")
        if not stages or stages[0].get("status") != "FAILED":
            raise ValueError("Prior receipt does not establish an actual strict failure")

def validate(request):
    if request["status"] != "FROZEN_NEW_OR_STRICT_FAILED_ONLY":
        raise ValueError("A frozen Root selection is required")
    plan = load_bound(request["plan"])
    restored = load_bound(request["restoration"])
    runtime = load_bound(request["runtime_manifest"])
    gate_pin = require_pin(request["gate"]["path"], request["gate"]["pin"])
    if gate_pin["sha256"] != GATE_SHA:
        raise ValueError("Gate02 bytes changed")
    if restored["status"] != RESTORED or restored["module_count"] != plan["accepted_module_count"]:
        raise ValueError("Restoration contract mismatch")
    files = restored["files"]
    if len(files) != 2 * plan["accepted_module_count"]:
        raise ValueError("Incomplete accepted source/object pairs")
    paths, pairs = set(), {}
    for f in files:
        relative = str(safe_relative(f["relative"]))
        if relative in paths or relative.split("/")[0] not in ("sources", "objects"):
            raise ValueError("Duplicate or unexpected provider path")
        paths.add(relative)
        pairs.setdefault(f["module"], set()).add(f["kind"])
        suffix = ".lean" if f["kind"] == "source" else ".olean" if f["kind"] == "object" else None
        prefix = "sources/" if f["kind"] == "source" else "objects/"
        if suffix is None or relative != prefix + f["module"].replace(".", "/") + suffix:
            raise ValueError("Provider module/path mismatch")
    if len(pairs) != plan["accepted_module_count"] or any(v != {"source", "object"} for v in pairs.values()):
        raise ValueError("Provider pair mismatch")
    selection = request["selection"]
    start, count = selection["start"], selection["count"]
    if not isinstance(start, int) or not isinstance(count, int) or start < 0 or count < 1:
        raise ValueError("Invalid selected interval")
    rows = plan["modules"][start:start+count]
    if len(rows) != count or len(selection["eligibility"]) != count:
        raise ValueError("Selection out of bounds")
    root = Path(request["original_root"]).resolve()
    if root != Path(request["plan"]["path"]).resolve().parent:
        raise ValueError("Original plan/root mismatch")
    excluded = set(request["excluded_active_source_sha256"])
    for row, authority in zip(rows, selection["eligibility"]):
        if row["module"] in pairs or authority["module"] != row["module"] or authority["source_pin"] != row["source_pin"]:
            raise ValueError("Accepted or differently authorized target")
        if row["source_pin"]["sha256"] in excluded:
            raise ValueError("Target is explicitly active or unresolved elsewhere")
        if row["module"] in QUARANTINED_ORIGINALS:
            release = load_bound(authority["original_terminal_failure"])
            if release.get("module") != row["module"] or release.get("source") != QUARANTINED_ORIGINALS[row["module"]]:
                raise ValueError("Unknown original attempt was not discharged by its exact receipt")
            if release.get("status") != "STRICT_BUILD_FAILED_NO_ACCEPTANCE" or not release.get("stages") or release["stages"][0].get("status") != "FAILED":
                raise ValueError("Do not duplicate either unresolved original gate")
        relative = str(safe_relative(row["relative"]))
        if relative != row["module"].replace(".", "/") + ".lean":
            raise ValueError("Target module/path mismatch")
        require_pin(root / "sources" / relative, row["source_pin"])
        if (root / "objects" / (row["module"].replace(".", "/") + ".olean")).exists():
            raise ValueError("A target object already exists; no automatic replay/rebuild")
        reject_active_or_passed(row, root)
        if authority["state"] == "STRICT_FAILED":
            failed = load_bound(authority["failure_receipt"])
            if failed.get("source") != row["source_pin"] or failed.get("module") != row["module"]:
                raise ValueError("Failure belongs to another source")
            if failed.get("status") != "STRICT_BUILD_FAILED_NO_ACCEPTANCE" or not failed.get("stages") or failed["stages"][0].get("status") != "FAILED":
                raise ValueError("Actual strict failure not established")
        elif authority["state"] != "NEVER_ENTERED":
            raise ValueError("Only new or actually strict-failed targets are allowed")
    if not re.fullmatch(r"[A-Za-z0-9_-]+", selection["attempt"]):
        raise ValueError("Unsafe attempt name")
    cpus = sorted(os.sched_getaffinity(0))
    if not 0 <= selection["cpu_index"] < len(cpus):
        raise ValueError("CPU index is outside the original affinity")
    if runtime["status"] != "EXACT_AUTHORIZED_RUNTIME_LEAVES_NO_NATIVE":
        raise ValueError("Runtime manifest is not complete")
    runtime_rows = runtime["rows"]
    if runtime["official_root"] != OFFICIAL_RUNTIME or runtime["alternate_root"] != ALTERNATE_RUNTIME:
        raise ValueError("Runtime source roots differ from the authorized inventory")
    shape = json.dumps([[r["relative"], r["bytes"]] for r in runtime_rows], separators=(",", ":")).encode()
    if hashlib.sha256(shape).hexdigest() != RUNTIME_SHAPE_SHA:
        raise ValueError("Runtime leaf set or size inventory differs from the frozen catalog")
    for row in runtime_rows:
        relative = str(safe_relative(row["relative"]))
        if row["source"] != ALTERNATE_RUNTIME + "/" + relative or row["official_source"] != OFFICIAL_RUNTIME + "/" + relative:
            raise ValueError("Runtime leaf is outside the bound local roots")
    rpaths = [str(safe_relative(x["relative"])) for x in runtime_rows]
    if len(rpaths) != len(set(rpaths)) or len(runtime_rows) != runtime["runtime_leaf_count"]:
        raise ValueError("Runtime manifest duplicate/count error")
    if any(not (p == "bin/lean" or p.startswith("lib/lean/") and p.endswith((".olean", ".so"))) for p in rpaths):
        raise ValueError("Unexpected runtime file type")
    lean = next(x for x in runtime_rows if x["relative"] == "bin/lean")
    if lean["sha256"] != LEAN_SHA or runtime["checker"]["sha256"] != CHECKER_SHA:
        raise ValueError("Original compiler/checker identity changed")
    if plan["runtime"]["lean_sha256"] != LEAN_SHA or plan["runtime"]["checker_sha256"] != CHECKER_SHA:
        raise ValueError("Plan tool identity changed")
    payload = sum(x["bytes"] for x in runtime_rows) + runtime["checker"]["bytes"] + sum(x["bytes"] for x in files) + sum(x["source_pin"]["bytes"] for x in rows) + gate_pin["bytes"]
    if payload > MAX_PAYLOAD:
        raise ValueError("Preload exceeds the fixed 2 GiB payload bound")
    return plan, restored, runtime, rows, payload

def available_memory():
    values = dict(line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())
    return int(values["MemAvailable"].split()[0]) * 1024

def tmpfs_base(path):
    base = Path(path).resolve()
    if str(base) not in ("/tmp", "/dev/shm"):
        raise ValueError("Fast base must be the explicit /tmp or /dev/shm mount")
    matches_mount = any(fields[1] == str(base) and fields[2] == "tmpfs"
                        for fields in (line.split() for line in Path("/proc/mounts").read_text().splitlines()))
    if not matches_mount:
        raise ValueError("Fast base is not the observed tmpfs mount")
    return base

def export_snapshot(fast, output, input_relatives, prior, terminal=False):
    records, errors = dict(prior), []
    for p in sorted(fast.rglob("*")):
        if not p.is_file():
            continue
        relative = str(p.relative_to(fast))
        if relative.startswith("runtime/") or relative in input_relatives or relative.endswith((".copying", ".writing")):
            continue
        if p.is_symlink():
            errors.append({"relative": relative, "error": "Unexpected output symlink"}); continue
        try:
            got = pin(p)
            if relative in records and records[relative]["pin"] == got:
                continue
            target = output / "original_outputs" / relative
            copy_exact(p, target, got, overwrite=True)
            records[relative] = {"original_path": str(p), "persistent_path": str(target), "pin": got,
                                 "full_readback_verified": True}
        except (OSError, ValueError) as exc:
            errors.append({"relative": relative, "error": str(exc)})
    save(output / "EXPORT_MANIFEST.json", {"status": "FINAL" if terminal and not errors else "SNAPSHOT",
         "files": records, "errors": errors, "original_receipt_paths_rewritten": False})
    if terminal and errors:
        raise RuntimeError("Final output export incomplete; tmpfs retained")
    return records

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--request", required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    request_bytes = Path(args.request).read_bytes()
    request = json.loads(request_bytes)
    plan, restored, runtime, selected, payload = validate(request)
    base = tmpfs_base(request["fast_base"])
    free = os.statvfs(base).f_bavail * os.statvfs(base).f_frsize
    memory = available_memory()
    export_parent = Path(request["output_root"]).resolve().parent
    while not export_parent.exists():
        export_parent = export_parent.parent
    export_stat = os.statvfs(export_parent)
    export_free = export_stat.f_bavail * export_stat.f_frsize
    capacity = {"payload_bytes": payload, "tmpfs_free_bytes": free, "mem_available_bytes": memory,
                "workspace_free_bytes": export_free,
                "memory_reserve_bytes": MEMORY_RESERVE, "output_reserve_bytes": OUTPUT_RESERVE,
                "adequate": free >= payload + OUTPUT_RESERVE and memory >= payload + MEMORY_RESERVE
                    and export_free >= OUTPUT_RESERVE}
    if os.environ.get("LD_PRELOAD"):
        raise ValueError("Unqualified LD_PRELOAD; no native started")
    if not args.execute:
        print(json.dumps({"status": "VALIDATED_NO_NATIVE", "capacity": capacity,
                          "selected_modules": [x["module"] for x in selected],
                          "gate_sha256": GATE_SHA}), flush=True)
        return 0
    if not capacity["adequate"]:
        raise RuntimeError("Insufficient measured tmpfs/memory headroom; no native started")
    output = Path(request["output_root"]).resolve()
    if output == Path(request["original_root"]).resolve() or not str(output).startswith("/workspace/"):
        raise ValueError("Export must be a distinct owned workspace path")
    output.mkdir(parents=True, exist_ok=False)
    with (output / "EXECUTION_INTENT.json").open("x") as f:
        json.dump({"status": "PRELOAD_ONLY", "request_pin": pin(args.request), "pid": os.getpid(),
                   "capacity": capacity, "native_started": False}, f, indent=2)
        f.flush(); os.fsync(f.fileno())
    fast = Path(tempfile.mkdtemp(prefix="p196-fast-gate-", dir=base))
    save(output / "FAST_ROOT.json", {"path": str(fast), "owned_by_this_attempt": True,
                                    "automatic_cleanup": False})
    original_root = Path(request["original_root"])
    for name, item in (("PLAN.original.json", request["plan"]), ("RESTORE.original.json", request["restoration"]),
                       ("RuntimeManifest.original.json", request["runtime_manifest"])):
        copy_exact(item["path"], output / "inputs" / name, item["pin"])
    copy_exact(args.request, output / "inputs" / "REQUEST.original.json", pin(args.request))
    staging, inputs, exports = [], set(), {}
    process = None
    start = time.monotonic()
    def deadline(_sig, _frame):
        raise TimeoutError("Preload exceeded900 seconds; no native started")
    old_alarm = signal.signal(signal.SIGALRM, deadline)
    signal.setitimer(signal.ITIMER_REAL, PRELOAD_SECONDS)
    try:
        for index, row in enumerate(runtime["rows"]):
            if index % 25 == 0:
                if available_memory() < MEMORY_RESERVE + row["bytes"]:
                    raise MemoryError("Concurrent memory pressure; preload stopped before a new gate")
                save(output / "STAGING_PROGRESS.json", {"status": "PRELOAD_ONLY", "completed": index,
                     "total": len(runtime["rows"]), "seconds": time.monotonic()-start,
                     "native_started": False})
            dest = fast / "runtime" / row["relative"]
            actual = copy_exact(row["source"], dest, row, executable=row["relative"] == "bin/lean")
            staging.append({"kind": "runtime", "relative": "runtime/" + row["relative"], "pin": actual})
        checker = runtime["checker"]
        copy_exact(checker["path"], fast / "runtime/bin/lean4checker", checker, executable=True)
        derived_restore = copy.deepcopy(restored)
        for original, row in zip(restored["files"], derived_restore["files"]):
            relative = str(safe_relative(original["relative"]))
            got = copy_exact(original["local"], fast / relative, original)
            row["local"] = str(fast / relative)
            inputs.add(relative); staging.append({"kind": "accepted", "relative": relative, "pin": got})
        derived_restore["restoration_method"] = "Exact verified local byte copies; original restoration receipt preserved separately"
        for row in selected:
            relative = "sources/" + row["relative"]
            got = copy_exact(original_root / relative, fast / relative, row["source_pin"])
            staging.append({"kind": "new_source", "relative": relative, "pin": got})
        copy_exact(request["gate"]["path"], fast / "gate.py", request["gate"]["pin"])
        derived_plan = copy.deepcopy(plan)
        derived_plan["runtime"]["lean"] = str(fast / "runtime/bin/lean")
        derived_plan["runtime"]["checker"] = str(fast / "runtime/bin/lean4checker")
        save(fast / "PLAN.json", derived_plan)
        save(fast / "RESTORE_RECEIPT.json", derived_restore)
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_alarm)
        save(output / "STAGING_RECEIPT.json", {"status": "EXACT_BYTES_READY_NO_OLD_PROOF_REPEAT",
             "files": staging, "runtime_manifest": request["runtime_manifest"]["pin"],
             "original_plan": request["plan"]["pin"], "derived_plan": pin(fast / "PLAN.json"),
             "original_restore": request["restoration"]["pin"],
             "derived_restore": pin(fast / "RESTORE_RECEIPT.json"),
             "allowed_plan_delta": ["runtime.lean", "runtime.checker"],
             "allowed_restore_delta": ["files[*].local", "restoration_method"],
             "gate_unchanged": GATE_SHA, "seconds": time.monotonic()-start})
        exports = export_snapshot(fast, output, inputs, exports)
        selection = request["selection"]
        command = [sys.executable, str(fast / "gate.py"), "--plan", str(fast / "PLAN.json"),
                   "--start", str(selection["start"]), "--count", str(selection["count"]),
                   "--attempt", selection["attempt"], "--cpu-index", str(selection["cpu_index"])]
        env = os.environ.copy()
        if env.get("LD_PRELOAD"):
            raise ValueError("Unqualified LD_PRELOAD; no native started")
        env["P196_ROOT"] = str(fast)
        env["LEAN_SYSROOT"] = str(fast / "runtime")
        env["LD_LIBRARY_PATH"] = str(fast / "runtime/lib/lean") + ":" + str(fast / "runtime/lib")
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        if available_memory() < MEMORY_RESERVE:
            raise MemoryError("Insufficient fresh headroom after staging; no native started")
        save(output / "NATIVE_INTENT.json", {"argv": command, "cwd": str(fast),
             "environment_paths": {k: env[k] for k in ("P196_ROOT", "LEAN_SYSROOT", "LD_LIBRARY_PATH")},
             "gate_sha256": GATE_SHA, "automatic_retry": False, "resume_build": False})
        with (fast / "gate.stdout.log").open("xb") as stream:
            process = subprocess.Popen(command, cwd=fast, env=env, stdout=stream,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            def stop_own_gate(_sig, _frame):
                # Gate02's KeyboardInterrupt cleanup terminates only its own stage process.
                if process.poll() is None:
                    process.send_signal(signal.SIGINT)
            signal.signal(signal.SIGINT, stop_own_gate)
            signal.signal(signal.SIGTERM, stop_own_gate)
            save(output / "NATIVE_STARTED.json", {"gate_pid": process.pid,
                 "fast_root": str(fast), "native_started": True})
            while process.poll() is None:
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    exports = export_snapshot(fast, output, inputs, exports)
            code = process.wait()
        for row in derived_restore["files"]:
            require_pin(row["local"], row)
        exports = export_snapshot(fast, output, inputs, exports, terminal=True)
        save(output / "ADAPTER_RESULT.json", {"status": "GATE_EXITED_OUTPUTS_EXPORTED",
             "gate_exit_code": code, "native_started": True, "fast_root_retained": str(fast),
             "accepted_inputs_unchanged": True, "export_manifest_pin": pin(output / "EXPORT_MANIFEST.json"),
             "proof_acceptance": "ONLY_ORIGINAL_GATE_RECEIPTS_AND_ROOT_ADMISSION"})
        return code
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL, 0)
        try:
            exports = export_snapshot(fast, output, inputs, exports, terminal=False)
        finally:
            save(output / "ADAPTER_ERROR.json", {"status": "PRESERVED_NO_AUTOMATIC_RETRY",
                 "error_type": type(exc).__name__, "error": str(exc), "fast_root": str(fast),
                 "gate_pid": process.pid if process else None,
                 "gate_running": process is not None and process.poll() is None,
                 "native_started": process is not None})
        raise

if __name__ == "__main__":
    raise SystemExit(main())
