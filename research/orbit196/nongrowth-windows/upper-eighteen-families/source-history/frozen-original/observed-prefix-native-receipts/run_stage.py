"""Run one owned new-module verification stage; never build a dependency."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
MODULE = "P196.Direct196Nongrowth.ObservedU18Prefix"
SOURCE = ROOT / "P196/Direct196Nongrowth/ObservedU18Prefix.lean"
OBJECT = SOURCE.with_suffix(".olean")
AUDIT = ROOT / "ImportedAudit.lean"
RUNTIME = Path("/workspace/scratch/p196-manager365-native-recovery/runtime36")
LEAN = RUNTIME / "lean4/bin/lean"
CHECKER = RUNTIME / "checker/.lake/build/bin/lean4checker"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


stage, mode = sys.argv[1:]
if mode not in {"compile", "replay", "audit"}:
    raise ValueError("Only the three new-module stages are available")
logs = ROOT / "logs"
logs.mkdir(exist_ok=True)
started_path = logs / (stage + ".started.json")
result_path = logs / (stage + ".json")
if started_path.exists() or result_path.exists():
    raise RuntimeError("A stage identity cannot be reused")
preparation = json.loads((ROOT / "PREPARATION.json").read_text())
for provider in preparation["providers"]:
    for kind in ("source", "object"):
        if sha(Path(provider[kind]["path"])) != provider[kind]["sha256"]:
            raise RuntimeError("Accepted provider bytes changed: " + provider["module"])
for kind, path in (("lean", LEAN), ("checker", CHECKER)):
    if sha(path) != preparation["runtime"][kind]["sha256"]:
        raise RuntimeError("Runtime identity changed")

if mode == "compile":
    selected_source = SOURCE
    argv = [str(LEAN), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
            "-o", str(OBJECT.relative_to(ROOT)), str(SOURCE.relative_to(ROOT))]
elif mode == "replay":
    if not OBJECT.exists():
        raise RuntimeError("No new object is available for replay")
    selected_source = SOURCE
    argv = [str(CHECKER), MODULE]
else:
    if not OBJECT.exists():
        raise RuntimeError("No new object is available for the imported audit")
    selected_source = AUDIT
    argv = [str(LEAN), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
            str(AUDIT.relative_to(ROOT))]

attempt = ROOT / "attempts" / stage
attempt.mkdir(parents=True)
(attempt / "ObservedU18Prefix.lean.in").write_bytes(SOURCE.read_bytes())
(attempt / "ImportedAudit.lean.in").write_bytes(AUDIT.read_bytes())
env = dict(os.environ)
env["LEAN_PATH"] = str(ROOT)
env["LEAN_SYSROOT"] = str(RUNTIME / "lean4")
env["PATH"] = str(RUNTIME / "lean4/bin") + os.pathsep + env.get("PATH", "")
record = {
    "owner": "Serotine639 / actual196_frontier under manager599",
    "authorization_events": [16748, 16809],
    "claim_task": "p196-observed-u18-prefix-dd8919-first-native", "claim_fence": 1,
    "stage": stage, "mode": mode, "argv": argv, "cwd": str(ROOT),
    "source": str(selected_source), "source_sha256": sha(selected_source),
    "proof_source_sha256": sha(SOURCE), "audit_source_sha256": sha(AUDIT),
    "object_sha256_before": sha(OBJECT) if OBJECT.exists() else None,
    "lean_path": env["LEAN_PATH"], "lean_sysroot": env["LEAN_SYSROOT"],
    "start_unix": time.time(), "cpu_limit_seconds": 180, "wall_limit_seconds": 210,
    "address_space_limit_bytes": 8 * 1024**3, "stack_limit_bytes": 64 * 1024**2,
    "provider_compile_calls": 0, "provider_replay_calls": 0,
}
save(started_path, record)


def limits():
    resource.setrlimit(resource.RLIMIT_CPU, (180, 180))
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))


clock = time.monotonic()
with (logs / (stage + ".log")).open("w") as output:
    try:
        run = subprocess.run(argv, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT,
                             preexec_fn=limits, timeout=210, check=False)
        record["returncode"] = run.returncode
    except subprocess.TimeoutExpired:
        record["returncode"] = "TIMEOUT"
record["end_unix"] = time.time()
record["wall_seconds"] = time.monotonic() - clock
record["source_sha256_after"] = sha(selected_source)
record["object_sha256_after"] = sha(OBJECT) if OBJECT.exists() else None
record["provider_objects_unchanged"] = all(
    sha(Path(provider["object"]["path"])) == provider["object"]["sha256"]
    for provider in preparation["providers"])
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
record["child_user_seconds"] = usage.ru_utime
record["child_system_seconds"] = usage.ru_stime
record["maxrss_kib"] = usage.ru_maxrss
record["log_sha256"] = sha(logs / (stage + ".log"))
if mode == "replay":
    record["same_object_preserved"] = record["object_sha256_before"] == record["object_sha256_after"]
save(result_path, record)
print(json.dumps(record), flush=True)
sys.exit(0 if record["returncode"] == 0 and record["provider_objects_unchanged"] else 1)
