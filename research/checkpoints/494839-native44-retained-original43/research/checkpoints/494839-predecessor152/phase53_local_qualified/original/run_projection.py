import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import stat
import subprocess
import time

ROOT = Path("/workspace/scratch/494839441414/frontier_phase53_saved_projection/local_qualified_01")
CONFIG = ROOT / "BOUNDARY.json"

def pin_bytes(b):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(),
            "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}

def pin_file(p):
    size = p.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with p.open("rb") as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            sha.update(b)
            git.update(b)
    return {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}

def write_json(path, value, exclusive=True):
    with path.open("x" if exclusive else "w", encoding="utf-8") as f:
        f.write(json.dumps(value, indent=2, sort_keys=True) + "\n")
        f.flush()
        os.fsync(f.fileno())

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def verify_toolchain(cfg, observation):
    started = time.monotonic()
    base = Path(cfg["toolchain_root"])
    assert base.resolve(strict=True) == base
    assert observation["root"] == str(base)
    actual = []
    for p in sorted(base.rglob("*"), key=lambda p: p.relative_to(base).as_posix()):
        assert time.monotonic() - started <= cfg["limits"]["toolchain_check_wall_seconds"]
        relative = p.relative_to(base).as_posix()
        mode = p.lstat().st_mode
        if stat.S_ISLNK(mode):
            resolved = p.resolve(strict=True)
            assert resolved.is_relative_to(base)
            actual.append({"path": relative, "kind": "symlink", "target": os.readlink(p),
                           "resolved_relative": resolved.relative_to(base).as_posix()})
        elif stat.S_ISDIR(mode):
            actual.append({"path": relative, "kind": "directory"})
        else:
            assert stat.S_ISREG(mode)
            actual.append({"path": relative, "kind": "file", **pin_file(p)})
    assert actual == observation["entries"], "Exact observed toolchain differs"
    return {"status": "ALL_OBSERVED_ENTRIES_EXACT", "entries": len(actual),
            "elapsed_seconds": time.monotonic() - started,
            "toolchain_observation": cfg["toolchain_observation"],
            "qualification": cfg["qualification"]}

def child_limits(cfg):
    lim = cfg["limits"]
    resource.setrlimit(resource.RLIMIT_AS, (lim["address_space_bytes"], lim["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (lim["cpu_soft_seconds"], lim["cpu_hard_seconds"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (lim["file_bytes"], lim["file_bytes"]))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def main():
    cfg_bytes = CONFIG.read_bytes()
    cfg = json.loads(cfg_bytes)
    assert cfg["root"] == str(ROOT)
    lease = json.loads((ROOT / "ISSUE_LEASE.json").read_bytes())
    assert lease["comment_id"] == 8098419307 and lease["full_body_readback"]
    assert lease["source"] == cfg["source"]
    original = Path(cfg["source_original_path"]).read_bytes()
    expected = {k: cfg["source"][k] for k in ("git_blob", "bytes", "sha256")}
    assert pin_bytes(original) == expected
    source = ROOT / "Terminal53SavedProjectionNoNewFour.lean"
    assert source.read_bytes() == original
    observation_path = Path(cfg["toolchain_observation"]["path"])
    assert pin_file(observation_path) == {k: cfg["toolchain_observation"][k] for k in ("git_blob", "bytes", "sha256")}
    observation = json.loads(observation_path.read_bytes())
    for name in ("tmp", "empty_library"):
        (ROOT / name).mkdir(exist_ok=True)
    assert not list((ROOT / "empty_library").iterdir())
    write_json(ROOT / "TOOLCHAIN.pre.json", verify_toolchain(cfg, observation))
    start = {"schema": "P196.phase53-projection-invocation-start.v1",
             "status": "STARTED_RESULT_UNKNOWN", "started_utc": utc(),
             "boundary": pin_bytes(cfg_bytes), "source": cfg["source"],
             "command": cfg["command"], "cwd": str(ROOT),
             "environment": cfg["environment"], "limits": cfg["limits"],
             "issue_lease": pin_file(ROOT / "ISSUE_LEASE.json"),
             "qualification": cfg["qualification"]}
    write_json(ROOT / "STARTED.json", start)
    stdout_path = ROOT / "STDOUT.txt"
    stderr_path = ROOT / "STDERR.txt"
    began = time.monotonic()
    reason = None
    usage = None
    with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
        proc = subprocess.Popen(cfg["command"], cwd=str(ROOT), env=cfg["environment"],
                                stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                start_new_session=True, preexec_fn=lambda: child_limits(cfg))
        write_json(ROOT / "PROCESS.json", {"pid": proc.pid, "started_utc": utc(), "command": cfg["command"]})
        while True:
            pid, status, ru = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                proc.returncode = os.waitstatus_to_exitcode(status)
                usage = ru
                break
            elapsed = time.monotonic() - began
            if reason is None and elapsed > cfg["limits"]["wall_seconds"]:
                reason = "WALL_LIMIT"
                os.killpg(proc.pid, signal.SIGKILL)
            if reason is None and stdout_path.stat().st_size + stderr_path.stat().st_size > cfg["limits"]["combined_log_bytes"]:
                reason = "COMBINED_LOG_LIMIT"
                os.killpg(proc.pid, signal.SIGKILL)
            time.sleep(0.05)
    elapsed = time.monotonic() - began
    obj = ROOT / "Terminal53SavedProjectionNoNewFour.olean"
    result = {"schema": "P196.phase53-projection-original-local-execution.v1",
              "status": "COMPILER_PASS_POSTCHECK_PENDING" if proc.returncode == 0 else "COMPILER_FAILED",
              "qualification": cfg["qualification"], "source": cfg["source"],
              "command": cfg["command"], "cwd": str(ROOT), "environment": cfg["environment"],
              "limits": cfg["limits"], "started": pin_file(ROOT / "STARTED.json"),
              "returncode": proc.returncode, "limit_stop": reason, "wall_seconds": elapsed,
              "finished_utc": utc(), "stdout": pin_file(stdout_path), "stderr": pin_file(stderr_path),
              "resource_usage": {"user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
                                 "maxrss_kib": usage.ru_maxrss, "minor_faults": usage.ru_minflt,
                                 "major_faults": usage.ru_majflt, "voluntary_switches": usage.ru_nvcsw,
                                 "involuntary_switches": usage.ru_nivcsw},
              "object": pin_file(obj) if obj.exists() else None,
              "invocation_count": 1, "new_model_invocations": 0}
    write_json(ROOT / "EXECUTION.original.json", result)
    post = verify_toolchain(cfg, observation)
    write_json(ROOT / "TOOLCHAIN.post.json", post)
    assert source.read_bytes() == original
    final = {**result, "status": "LOCAL_QUALIFIED_COMPILER_PASS" if proc.returncode == 0 and obj.exists() else "LOCAL_QUALIFIED_COMPILER_FAILED",
             "original_execution": pin_file(ROOT / "EXECUTION.original.json"),
             "toolchain_pre": pin_file(ROOT / "TOOLCHAIN.pre.json"),
             "toolchain_post": pin_file(ROOT / "TOOLCHAIN.post.json"),
             "source_unchanged": True, "axiom_audit": "PENDING_SEPARATE_AUDIT"}
    write_json(ROOT / "EXECUTION.json", final)
    print(json.dumps(final, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
