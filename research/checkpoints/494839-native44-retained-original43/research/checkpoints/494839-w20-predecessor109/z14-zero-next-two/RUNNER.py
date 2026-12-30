import hashlib, json, os, resource, subprocess, sys, time
from pathlib import Path

ROOT = Path("/workspace/scratch/494839441414/frontier_z14_zero_next_two")
BASE_LIB = Path("/workspace/scratch/494839441414/cp99_root/lib/lean")
EXTRA_IMPORT = Path("/workspace/scratch/494839441414/frontier_phase20_ten_zero_nine/lib/lean/P196/W20ScalarT240/Terminal20TenZeroNeutralNine.olean")
EXTRA_RELATIVE = Path("P196/W20ScalarT240/Terminal20TenZeroNeutralNine.olean")
EXTRA_PIN = {"git_blob": "805fd949aa482ca055fdc44abbd0f7f6063de1c6", "bytes": 288168, "sha256": "e4cb23127d7ee2a071c7e4e52822fd73375b9190e74ae93d1c480011db3e6303"}
LEAN = Path("/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean")
ALLOWED = {"Terminal20Z14ZeroNextTwo"}
MEMORY = 6442450944
WALL = 1200

def pin(raw):
    return {"git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2)+"\n").encode()

def limit():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))

def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ALLOWED:
        raise RuntimeError("Only the new owned module may be compiled")
    name = sys.argv[1]
    module = "P196.W20ScalarT240."+name
    source = ROOT/"src/P196/W20ScalarT240"/(name+".lean")
    raw = source.read_bytes()
    before = pin(raw)
    prior = sorted(ROOT.glob(name+".attempt-*.run.json"))
    for record_path in prior:
        record = json.loads(record_path.read_bytes())
        if record.get("exit_code") == 0 and record.get("source_before") == before:
            raise RuntimeError("Exact source already passed; no repeat allowed")
    for started in ROOT.glob(name+".attempt-*.started.json"):
        expected = ROOT/(started.name.removesuffix(".started.json")+".run.json")
        if not expected.exists():
            raise RuntimeError("Unknown previous invocation; do not retry")
    stem = name+".attempt-"+str(len(prior)+1).zfill(2)
    library = ROOT/"lib/lean"
    canonical = library/"P196/W20ScalarT240"/(name+".olean")
    if canonical.exists() or canonical.is_symlink():
        raise RuntimeError("Owned successful module already exists")
    links = []
    if pin(EXTRA_IMPORT.read_bytes()) != EXTRA_PIN:
        raise RuntimeError("Exact new neutral-nine imported object differs")
    imports = [(existing, existing.relative_to(BASE_LIB))
               for existing in sorted(BASE_LIB.rglob("*.olean"))]
    if not any(relative == EXTRA_RELATIVE for _, relative in imports):
        imports.append((EXTRA_IMPORT, EXTRA_RELATIVE))
    else:
        inherited = next(existing for existing, relative in imports if relative == EXTRA_RELATIVE)
        if pin(inherited.read_bytes()) != EXTRA_PIN:
            raise RuntimeError("Retained neutral-nine import differs from the original object")
    for existing, relative in imports:
        if relative.as_posix() == "P196/W20ScalarT240/"+name+".olean":
            raise RuntimeError("Current target already appears in the retained dependency root")
        target = existing.resolve(strict=True)
        destination = library/relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists() or destination.is_symlink():
            if not destination.is_symlink() or destination.resolve(strict=True) != target:
                raise RuntimeError("Existing owned import link differs: "+str(relative))
        else:
            destination.symlink_to(target)
        links.append({"module_file": relative.as_posix(), "existing_read_only_target": str(target)})
    if not links:
        raise RuntimeError("Retained imports are missing")
    write_new(ROOT/(stem+".source.lean"), raw)
    runner_pin = pin(Path(__file__).read_bytes())
    output = ROOT/"objects"/name/(stem+".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        raise RuntimeError("Attempt output already exists")
    argv = [str(LEAN), "-j1", "-o", str(output), "P196/W20ScalarT240/"+name+".lean"]
    env = dict(os.environ)
    env["LEAN_PATH"] = str(library)
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SYSROOT", None)
    write_new(ROOT/(stem+".started.json"), json_bytes({
        "module": module, "source_before": before, "runner": runner_pin, "argv": argv,
        "limits": {"seconds": WALL, "address_space_bytes": MEMORY, "threads": 1},
        "dependency_compiles": 0, "old_foundation_replays": 0}))
    stdout_path, stderr_path = ROOT/(stem+".stdout"), ROOT/(stem+".stderr")
    began = time.monotonic()
    code = None
    with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
        try:
            result = subprocess.run(argv, cwd=ROOT/"src", env=env, stdout=stdout,
                stderr=stderr, timeout=WALL, preexec_fn=limit)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = "TIMEOUT_1200"
    elapsed = time.monotonic()-began
    after = pin(source.read_bytes())
    object_raw = output.read_bytes() if output.is_file() else None
    record = {"module": module, "exit_code": code, "elapsed_seconds": elapsed,
        "source_before": before, "source_after": after, "source_unchanged": before == after,
        "runner": runner_pin, "argv": argv, "stdout": pin(stdout_path.read_bytes()),
        "stderr": pin(stderr_path.read_bytes()), "full_capture": True, "capture_truncated": False,
        "limits": {"seconds": WALL, "address_space_bytes": MEMORY, "threads": 1},
        "inherited_cpu_limit": list(resource.getrlimit(resource.RLIMIT_CPU)),
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "single_merged_lean_path": str(library), "read_only_import_links": links,
        "dependency_compiles": 0, "old_foundation_replays": 0,
        "distribution_provenance": "Qualified local reported Lean4.19; distribution not authenticated",
        "official_acceptance": False, "ledger_adoption": False,
        "object": pin(object_raw) if object_raw is not None else None,
        "object_path": str(output) if object_raw is not None else None,
        "source_snapshot": str(ROOT/(stem+".source.lean"))}
    if code == 0 and before == after and object_raw is not None:
        write_new(canonical, object_raw)
        record["owned_successful_import_copy"] = str(canonical)
    write_new(ROOT/(stem+".run.json"), json_bytes(record))
    print(json.dumps({k:v for k,v in record.items() if k != "read_only_import_links"}, sort_keys=True), flush=True)
    print(stdout_path.read_text(), end="")
    print(stderr_path.read_text(), end="")
    return 0 if code == 0 and before == after and object_raw is not None else 1

if __name__ == "__main__":
    raise SystemExit(main())
