"""Qualified diagnostics for exactly three changed Next8 proof targets."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

ROOT = Path("/dev/shm/p196_frontier_next8_three_repairs_494839")
LEAN = Path("/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean")
MEMORY = 6442450944
WALL = 1200

def pin(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))

def main():
    config = json.loads((ROOT / "AUTHORING.json").read_bytes())
    name = sys.argv[1]
    require(name in config["source"], "Target is outside the exact three changed sources")
    source = ROOT / "source/P196/W20ScalarT240" / (name + ".lean")
    original_raw = source.read_bytes()
    source_pin = pin(original_raw)
    require(source_pin == config["source"][name], "Source bytes differ from this attempt")
    merged = ROOT / "lib/lean"
    cache = Path(config["accepted50_cache"])
    accepted = sorted(cache.rglob("*.olean"))
    require(len(accepted) == 50, "Accepted diagnostic cache has a different module count")
    selected_import = config["prior_second_lower_bound"]
    old_object = Path(selected_import["path"])
    require(pin(old_object.read_bytes()) == selected_import["object"],
            "The existing qualified SecondLowerBound object differs")
    imports = [(old, old.relative_to(cache)) for old in accepted]
    imports.append((old_object, Path("P196/W20ScalarT240/Terminal14SecondLowerBound.olean")))
    for old, relative in imports:
        target = merged / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.is_symlink():
            require(target.resolve() == old.resolve(), "Merged import target differs")
        else:
            require(not target.exists(), "An import target is occupied by a regular file")
            target.symlink_to(old)
    output = merged / "P196/W20ScalarT240" / (name + ".olean")
    require(not output.exists() and not output.is_symlink(), "A selected output already exists")
    output.parent.mkdir(parents=True, exist_ok=True)
    run = ROOT / "diagnostics" / (name + "-" + source_pin["git_blob"])
    run.mkdir(parents=True, exist_ok=False)
    argv = ["/usr/bin/timeout", "--signal=TERM", "--kill-after=10s", str(WALL) + "s",
            str(LEAN), "-o", str(output), str(source)]
    env = dict(os.environ)
    env["LEAN_PATH"] = str(merged)
    env["LEAN_NUM_THREADS"] = "1"
    began = time.monotonic()
    with (run / "stdout.log").open("xb") as stdout, (run / "stderr.log").open("xb") as stderr:
        result = subprocess.run(argv, cwd=ROOT / "source", env=env,
                                stdout=stdout, stderr=stderr, preexec_fn=limits)
    elapsed = time.monotonic() - began
    unchanged = source.read_bytes() == original_raw
    stdout_raw = (run / "stdout.log").read_bytes()
    stderr_raw = (run / "stderr.log").read_bytes()
    record = {
        "schema": "p196-next8-three-qualified-lean-diagnostic-v1",
        "status": "DIAGNOSTIC_COMPILE_PASSED" if result.returncode == 0 and unchanged else "DIAGNOSTIC_COMPILE_FAILED",
        "source": source_pin, "source_path": str(source),
        "source_bytes_unchanged_before_after": unchanged,
        "argv": argv, "returncode": result.returncode, "elapsed_seconds": elapsed,
        "process_virtual_memory_limit_bytes": MEMORY, "command_wall_limit_seconds": WALL,
        "lean_num_threads": 1, "reported_lean_version": "4.19.0 / 6caaee842e94",
        "distribution_provenance": "QUALIFIED_UNAUTHENTICATED_LOCAL_DIAGNOSTIC_RUNTIME",
        "accepted_imports": 50, "accepted_import_access": "existing read-only symlinks",
        "qualified_existing_selected_import": selected_import,
        "old_foundation_compilations": 0, "old_object_replays": 0,
        "successful_selected_rebuilds": 0, "original_artifact_actions": 0,
        "official_native_acceptance_claimed": False,
        "stdout": pin(stdout_raw), "stderr": pin(stderr_raw),
        "output": pin(output.read_bytes()) if result.returncode == 0 and unchanged else None,
    }
    (run / "EXECUTION.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"run": str(run), **record}, sort_keys=True, indent=2))
    if result.returncode:
        print(stdout_raw.decode(errors="replace"))
        print(stderr_raw.decode(errors="replace"))
    return result.returncode if unchanged else 1

if __name__ == "__main__":
    raise SystemExit(main())
