import hashlib
import json
import os
from pathlib import Path
import resource
import re
import signal
import stat
import subprocess
import time

HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / "CHECK_PLAN.json").read_text())
assert str(HERE) == PLAN["workdir"]
FROZEN = json.loads((HERE / "FROZEN_PUBLICATION.json").read_text())
assert FROZEN["source_pin"] == PLAN["source_pin"]
assert FROZEN["audit_pin"] == PLAN["audit_pin"]
LIMITS = PLAN["limits"]
assert LIMITS == {"memory_bytes": 8589934592, "cpu_seconds": 60,
                  "wall_seconds": 60, "cpus": 1, "stack_bytes": 67108864}

def pin(path):
    path = Path(path)
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def exact(path, expected):
    got = pin(path)
    assert all(got[k] == expected[k] for k in got), (str(path), got, expected)
    return got

def fresh_json(name, value):
    path = HERE / name
    with path.open("x", encoding="utf-8") as fh:
        fh.write(json.dumps(value, indent=2) + "\n")
        fh.flush()
        os.fsync(fh.fileno())
    return path

source = HERE / PLAN["local_source"]
audit = HERE / PLAN["local_audit"]
obj = HERE / (PLAN["module"] + ".olean")
assert not os.path.lexists(obj)
before = {
    "source": exact(source, PLAN["source_pin"]),
    "audit": exact(audit, PLAN["audit_pin"]),
    "dependencies": [{"path": row["path"], **exact(row["path"], row)}
                     for row in PLAN["dependency_files"]]
}
fresh_json("INPUTS_BEFORE.json", before)
env = dict(os.environ)
env["PATH"] = PLAN["runtime_bin"] + os.pathsep + env.get("PATH", "")
env["LEAN_PATH"] = os.pathsep.join(PLAN["lean_path"])
selected_cpu = min(os.sched_getaffinity(0))
stages = []
compile_object = None
for item in PLAN["commands"]:
    stage = item["stage"]
    if stages and stages[-1]["returncode"] != 0:
        break
    if stage != "compile":
        assert obj.is_file() and not obj.is_symlink()
        if compile_object is None:
            compile_object = pin(obj)
        assert pin(obj) == compile_object
    log_path = HERE / (stage + ".log")
    limit_path = HERE / (stage + ".limits.json")
    assert not os.path.lexists(log_path)
    assert not os.path.lexists(limit_path)
    limit_fd = os.open(limit_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    def setup_child():
        resource.setrlimit(resource.RLIMIT_AS, (LIMITS["memory_bytes"], LIMITS["memory_bytes"]))
        resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
        resource.setrlimit(resource.RLIMIT_STACK, (LIMITS["stack_bytes"], LIMITS["stack_bytes"]))
        os.sched_setaffinity(0, {selected_cpu})
        measured = {
            "schema": "p196-new-isolated-scalar-measured-limits-v1",
            "stage": stage,
            "address_space": list(resource.getrlimit(resource.RLIMIT_AS)),
            "cpu_seconds": list(resource.getrlimit(resource.RLIMIT_CPU)),
            "stack_bytes": list(resource.getrlimit(resource.RLIMIT_STACK)),
            "cpus": sorted(os.sched_getaffinity(0)),
            "parent_wall_seconds": LIMITS["wall_seconds"]
        }
        assert measured["address_space"] == [8589934592, 8589934592]
        assert measured["cpu_seconds"] == [60, 60]
        assert measured["stack_bytes"] == [67108864, 67108864]
        assert measured["cpus"] == [selected_cpu]
        raw = (json.dumps(measured, sort_keys=True) + "\n").encode()
        offset = 0
        while offset < len(raw):
            offset += os.write(limit_fd, raw[offset:])
        os.fsync(limit_fd)
        os.close(limit_fd)
    timed_out = False
    start = time.monotonic()
    with log_path.open("xb", buffering=0) as log:
        assert stat.S_ISREG(os.fstat(log.fileno()).st_mode)
        proc = subprocess.Popen(item["argv"], cwd=HERE, env=env,
                                stdin=subprocess.DEVNULL, stdout=log,
                                stderr=subprocess.STDOUT, preexec_fn=setup_child,
                                pass_fds=(limit_fd,), start_new_session=True)
        os.close(limit_fd)
        try:
            returncode = proc.wait(timeout=LIMITS["wall_seconds"])
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            returncode = proc.wait()
        seconds = time.monotonic() - start
        os.fsync(log.fileno())
    measured = json.loads(limit_path.read_text())
    record = {"stage": stage, "command": item["argv"], "cwd": str(HERE),
              "returncode": returncode, "timeout": timed_out, "seconds": seconds,
              "log": {"path": log_path.name, **pin(log_path)},
              "measured_limits": measured, "limit_receipt": {"path": limit_path.name, **pin(limit_path)}}
    stages.append(record)
    fresh_json(stage + ".stage.json", record)
    print(json.dumps({"stage": stage, "returncode": returncode, "timeout": timed_out, "seconds": seconds}), flush=True)
    if returncode == 0 and stage == "compile":
        assert obj.is_file() and not obj.is_symlink()
        compile_object = pin(obj)
    if returncode == 0:
        exact(source, PLAN["source_pin"])
        exact(audit, PLAN["audit_pin"])
        if compile_object is not None:
            assert pin(obj) == compile_object

after = {
    "source": exact(source, PLAN["source_pin"]),
    "audit": exact(audit, PLAN["audit_pin"]),
    "dependencies": [{"path": row["path"], **exact(row["path"], row)}
                     for row in PLAN["dependency_files"]]
}
assert after == before
fresh_json("INPUTS_AFTER.json", after)
all_passed = len(stages) == 3 and all(s["returncode"] == 0 and not s["timeout"] for s in stages)
payload_checks = []
if all_passed:
    endpoint = PLAN["endpoint"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    observed = []
    for stage in ["compile", "literal_imported_audit"]:
        text = (HERE / (stage + ".log")).read_text()
        normalized = " ".join(text.split())
        match = re.fullmatch(re.escape("'" + endpoint + "' depends on axioms: ") + r"\[([^\[\]]*)\]", normalized)
        names = [part.strip() for part in match.group(1).split(",") if part.strip()] if match else []
        ok = match is not None and len(names) == len(set(names)) and set(names) <= allowed
        observed.append(names)
        payload_checks.append({"stage": stage, "exact_axiom_message": ok, "axioms": names, "normalized_message": normalized})
    payload_checks.append({"stage": "source_audit_axiom_equality", "exact_axiom_message": observed[0] == observed[1]})
    replay = (HERE / "official_replay.log").read_bytes()
    payload_checks.append({"stage": "official_replay", "empty_output": replay == b""})
    all_passed = all((r.get("exact_axiom_message", r.get("empty_output"))) for r in payload_checks)

receipt = {
    "schema": 1,
    "status": "PASS_NEW_ISOLATED_SCALAR_COMPILE_REPLAY_LITERAL_AUDIT" if all_passed else "NEW_ISOLATED_SCALAR_CHECK_FAILED_OR_INCOMPLETE",
    "preexecution_publication": FROZEN,
    "module": PLAN["module"], "endpoint": PLAN["endpoint"],
    "source": before["source"], "audit": before["audit"],
    "object": pin(obj) if obj.is_file() else None,
    "stages": stages, "payload_checks": payload_checks,
    "before_after_exact": after == before,
    "execution_counts": {"compile": sum(s["stage"] == "compile" for s in stages),
                         "official_replay": sum(s["stage"] == "official_replay" for s in stages),
                         "literal_imported_audit": sum(s["stage"] == "literal_imported_audit" for s in stages),
                         "old_scalar_reruns": 0, "project_native": 0, "provider_originals": 0},
    "qualification": PLAN["qualification"]
}
fresh_json("LEAN_VERIFICATION.json", receipt)
print(json.dumps({"status": receipt["status"], "stages": len(stages), "object": receipt["object"]}), flush=True)
