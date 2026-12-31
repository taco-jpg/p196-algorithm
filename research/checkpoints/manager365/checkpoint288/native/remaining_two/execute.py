#!/usr/bin/env python3
"""Execute only the two remaining hash-bound arithmetic cores and their full imported audits."""
import datetime, hashlib, json, os, pathlib, re, resource, subprocess, time

ROOT = pathlib.Path("/workspace/scratch/da84c8fe8002")
RUN = ROOT / "verification/raw-core-002"
RUNTIME = ROOT / "runtime/lean-4.19.0-linux"
CHECKER = ROOT / "runtime/lean4checker/.lake/build/bin/lean4checker"
LEAN = RUNTIME / "bin/lean"
PLAN = json.loads((RUN / "PLAN.json").read_text())
REPORT = RUN / "EXECUTION.json"
LOGS = RUN / "logs"
LOGS.mkdir(exist_ok=True)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENV = dict(os.environ, PATH=str(RUNTIME / "bin") + os.pathsep + os.environ["PATH"],
           LEAN_PATH=str(RUN / "lib") + os.pathsep + str(RUNTIME / "lib/lean"),
           LEAN_SYSROOT=str(RUNTIME), OMP_NUM_THREADS="1")
FLAGS = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]

def ident(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

if REPORT.exists():
    raise SystemExit("Existing execution record: explicit result recovery is required before another invocation.")
preflight = json.loads((RUN / "PREFLIGHT.json").read_text())
assert not preflight["standard_mismatch"]
build = json.loads((ROOT / "runtime/checker-build.json").read_text())
assert build["returncode"] == 0
assert ident(CHECKER)["sha256"] == build["binary"]["sha256"]
frozen = {str(LEAN): ident(LEAN), str(CHECKER): ident(CHECKER)}
for target in PLAN["targets"]:
    for field in ["source", "audit"]:
        path = RUN / target[field]
        assert ident(path) == target[field + "_identity"], path
        frozen[str(path)] = ident(path)
for path in [RUN / "sources/P196/Foundations/LychrelDigitSums.lean",
             RUN / "lib/P196/Foundations/LychrelDigitSums.olean"]:
    frozen[str(path)] = ident(path)

state = {"schema": "P196_MANAGER365_RAW_CORE_EXECUTION_V1", "task": PLAN["task"],
         "status": "RUNNING", "started_utc": now(), "source_plan": ident(RUN / "PLAN.json"),
         "inputs": frozen, "stages": [], "targets": [], "provider_compile": 0,
         "provider_replay": 0, "frozen_exact173_executions": 0, "allowed_axioms": sorted(ALLOWED),
         "stage_limit_seconds": 1200, "address_space_bytes": 8 * 1024**3,
         "stack_bytes": 64 * 1024**2, "output_limit_bytes": 8 * 1024**2,
         "scope": "Only two remaining scalar arithmetic cores; no first-hit bridge or P196 resolution."}
outer_start = time.monotonic()

def save():
    state["updated_utc"] = now()
    state["elapsed_seconds"] = time.monotonic() - outer_start
    temp = REPORT.with_suffix(".tmp")
    temp.write_text(json.dumps(state, indent=2) + "\n")
    temp.replace(REPORT)

def verify_inputs():
    for path, expected in frozen.items():
        assert ident(pathlib.Path(path)) == expected, path

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1201))
    os.umask(0o022)

def run_stage(target, kind, command):
    verify_inputs()
    order = len(state["stages"]) + 1
    logfile = LOGS / f"{order:02d}-{kind}.log"
    entry = {"order": order, "module": target["module"], "kind": kind, "command": command,
             "cwd": str(RUN / "sources"), "started_utc": now(), "status": "LAUNCH_INTENT",
             "log": str(logfile.relative_to(RUN))}
    state["stages"].append(entry)
    save()
    start = time.monotonic()
    with logfile.open("wb") as output:
        process = subprocess.Popen(command, cwd=RUN / "sources", env=ENV, stdout=output,
                                   stderr=subprocess.STDOUT, preexec_fn=limits)
        entry.update(pid=process.pid, status="RUNNING")
        save()
        stopped = None
        while process.poll() is None:
            if time.monotonic() - start > 1200:
                stopped = "TIMEOUT"
            elif logfile.stat().st_size > 8 * 1024**2:
                stopped = "OUTPUT_LIMIT"
            if stopped:
                process.kill()
                break
            time.sleep(0.1)
        code = process.wait()
    entry.update(returncode=code, elapsed_seconds=time.monotonic() - start,
                 finished_utc=now(), log_identity=ident(logfile),
                 status=stopped or ("PASSED" if code == 0 else "FAILED"))
    verify_inputs()
    save()
    print(json.dumps({k: entry[k] for k in ["order", "module", "kind", "status",
                                           "returncode", "elapsed_seconds"]}), flush=True)
    if entry["status"] != "PASSED":
        state["status"] = "STOPPED_ON_FIRST_NONPASS"
        save()
        print(logfile.read_text(errors="replace")[-7000:], flush=True)
        raise SystemExit(1)
    return logfile.read_text()

def audit_axioms(log, audit):
    requested = re.findall(r"^#print\s+axioms\s+(\S+)", audit.read_text(), re.M)
    found = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.S):
        axioms = [] if m.group(2) is None else [x.strip() for x in m.group(2).split(",") if x.strip()]
        found[m.group(1)] = axioms
    assert set(requested).issubset(found), {"requested": requested, "found": found}
    assert all(set(found[name]).issubset(ALLOWED) for name in requested), found
    return {"queries": requested, "actual_axioms": {name: found[name] for name in requested},
            "all_allowed": True}

save()
for target in PLAN["targets"]:
    source = RUN / target["source"]
    output = RUN / "lib" / (target["module"].replace(".", "/") + ".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        raise RuntimeError("Unexpected existing target object; no automatic overwrite.")
    run_stage(target, "strict_compile", [str(LEAN), *FLAGS, "-o", str(output), str(source.relative_to(RUN / "sources"))])
    frozen[str(output)] = ident(output)
    replay_log = run_stage(target, "official_kernel_replay", [str(CHECKER), "--verbose", target["module"]])
    assert ("replaying " + target["module"]) in replay_log
    audit = RUN / target["audit"]
    audit_log = run_stage(target, "full_imported_type_axiom_audit", [str(LEAN), *FLAGS, str(audit)])
    record = {"module": target["module"], "source": target["source_identity"],
              "audit": target["audit_identity"], "object": ident(output),
              "axiom_audit": audit_axioms(audit_log, audit), "status": "THREE_GATES_PASSED"}
    state["targets"].append(record)
    save()
state["status"] = "COMPLETE_THREE_GATES_PASSED"
state["finished_utc"] = now()
state["final_inputs_unchanged"] = True
verify_inputs()
save()
print(json.dumps({"status": state["status"], "targets": len(state["targets"]),
                  "stages": len(state["stages"]), "elapsed_seconds": state["elapsed_seconds"]}), flush=True)
