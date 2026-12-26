#!/usr/bin/env python3
"""Observe two isolated Std-only sources. Observation collection is not theorem acceptance."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
EXPECTED = {
  "schema": "p196-isolated-five-row-key-diagnostic-v1",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/five-row-whole-node-diagnostic",
  "runtime": "serotine90-five-row-whole-node-diagnostic",
  "workflow_path": ".github/workflows/research-serotine90-five-row-whole-node-diagnostic.yml",
  "branch": "research/serotine90-zero-gap-predecessor-20261224",
  "toolchain": "leanprover/lean4:v4.19.0",
  "compiler_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
  "limits": {
    "source_cpu_seconds": 70,
    "source_wall_seconds": 90,
    "virtual_memory_bytes": 8589934592,
    "cleanup_wall_seconds": 5,
    "version_cpu_seconds": 10,
    "version_wall_seconds": 15,
    "controller_wall_seconds": 240
  },
  "sources": [
    {
      "name": "baseline",
      "path": "Baseline.lean.txt",
      "bytes": 96931,
      "computed_git_blob": "acb0108522ebaf3535c37e67cfef29a1b4128aa7",
      "sha256": "d70218c1448f1db669b13d7fcedda762531a9aff63ed8af963dbd870b07a67a0"
    },
    {
      "name": "eager",
      "path": "EagerKey.lean.txt",
      "bytes": 97585,
      "computed_git_blob": "2cae396564280dd4db310df50b2361b55e9dfa47",
      "sha256": "bcc6a86dea52e7afafd972ac2216eb66a08cf07f3084d9a851b2c247ba2532a5"
    }
  ],
  "raw_export": {
    "chunk_bytes": 49152,
    "max_file_bytes": 8388608,
    "oversize": "ARTIFACT_ONLY",
    "files": [
      "report.json",
      "version.log",
      "baseline.log",
      "eager.log",
      "toolchain-install.log"
    ]
  },
  "project_acceptance": False,
  "parent_artifacts": [],
  "accepted_proof_replays": 0,
  "output_objects_requested": False,
  "module_relative_path": "P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.lean"
}
PACKET = Path(__file__).resolve(strict=True).parent
OUTPUT = Path(os.environ["RUNNER_TEMP"]) / (EXPECTED["runtime"] + "-evidence")
OUTPUT.mkdir(parents=True, exist_ok=True)
ACTIVE = None


def record_bytes(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def file_record(path):
    assert path.is_file() and not path.is_symlink(), str(path)
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    seen = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            seen += len(block)
            sha.update(block)
            git.update(block)
    assert seen == size and path.stat().st_size == size
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def save_report(report):
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    staging = OUTPUT / "report.json.partial"
    staging.write_bytes(raw)
    staging.replace(OUTPUT / "report.json")


def group_exists(pgid):
    try:
        os.killpg(pgid, 0)
        return True
    except ProcessLookupError:
        return False


def interrupt(signum, _frame):
    if ACTIVE is not None:
        try:
            os.killpg(ACTIVE.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    raise KeyboardInterrupt("Diagnostic interrupted by signal " + str(signum))


def observe(command, cwd, log_name, wall_seconds, cpu_seconds):
    global ACTIVE
    path = OUTPUT / log_name
    start = time.monotonic()
    process = None
    timed_out = False
    exception = None
    residual = False
    cleanup = {"process_started": False}
    env = dict(os.environ)
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    env["LEAN_NUM_THREADS"] = "1"
    env["ELAN_TOOLCHAIN"] = EXPECTED["toolchain"]
    stack_before = list(resource.getrlimit(resource.RLIMIT_STACK))

    def limits():
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
        memory = EXPECTED["limits"]["virtual_memory_bytes"]
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))

    with path.open("wb") as log:
        try:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=log,
                                       stderr=subprocess.STDOUT, start_new_session=True,
                                       preexec_fn=limits)
            ACTIVE = process
            try:
                process.wait(timeout=max(0.0, start + wall_seconds - time.monotonic()))
            except subprocess.TimeoutExpired:
                timed_out = True
        except BaseException as error:
            exception = {"type": type(error).__name__, "message": str(error)}
        finally:
            run_elapsed = time.monotonic() - start
            cleanup_start = time.monotonic()
            if process is not None:
                leader_finished = process.poll() is not None
                residual = leader_finished and group_exists(process.pid)
                kill_sent = False
                if group_exists(process.pid):
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                        kill_sent = True
                    except ProcessLookupError:
                        pass
                deadline = cleanup_start + EXPECTED["limits"]["cleanup_wall_seconds"]
                try:
                    process.wait(timeout=max(0.01, deadline - time.monotonic()))
                except subprocess.TimeoutExpired:
                    pass
                while group_exists(process.pid) and time.monotonic() < deadline:
                    time.sleep(0.02)
                cleanup = {"process_started": True, "pid": process.pid, "pgid": process.pid,
                           "kill_sent": kill_sent, "parent_reaped": process.poll() is not None,
                           "group_absent": not group_exists(process.pid),
                           "residual_group_after_leader_exit": residual,
                           "elapsed_seconds": time.monotonic() - cleanup_start}
            ACTIVE = None
            log.flush()
            os.fsync(log.fileno())
    result = {"command": command, "cwd": str(cwd), "returncode": process.returncode if process else None,
              "wall_timeout": timed_out, "run_elapsed_seconds": run_elapsed,
              "total_observation_seconds": time.monotonic() - start,
              "limits": {"cpu_seconds": cpu_seconds, "wall_seconds": wall_seconds,
                         "virtual_memory_bytes": EXPECTED["limits"]["virtual_memory_bytes"],
                         "stack_soft_hard": stack_before, "stack_changed": False,
                         "threads_argument": "-j1" if "-j1" in command else None},
              "cleanup": cleanup, "exception": exception, "log": file_record(path)}
    if result["returncode"] is not None and result["returncode"] < 0:
        result["termination_signal"] = -result["returncode"]
    return result


def export_raw_files():
    for name in EXPECTED["raw_export"]["files"]:
        path = OUTPUT / name
        if not path.is_file():
            print(json.dumps({"schema": "p196-diagnostic-raw-file-v1", "file": name,
                              "status": "UNAVAILABLE_NOT_CREATED"}), flush=True)
            continue
        identity = file_record(path)
        if identity["bytes"] > EXPECTED["raw_export"]["max_file_bytes"]:
            print(json.dumps({"schema": "p196-diagnostic-raw-file-v1", "file": name,
                              "status": "ARTIFACT_ONLY", "identity": identity,
                              "complete_artifact_retained": True}), flush=True)
            continue
        count = (identity["bytes"] + 49151) // 49152
        print(json.dumps({"schema": "p196-diagnostic-raw-file-v1", "file": name,
                          "status": "COMPLETE_BOUNDED_EXPORT", "identity": identity,
                          "chunk_count": count, "json_reserialized": False}), flush=True)
        offset = 0
        with path.open("rb") as stream:
            for ordinal in range(count):
                raw = stream.read(49152)
                encoded = base64.b64encode(raw)
                print(json.dumps({"schema": "p196-diagnostic-raw-chunk-v1", "file": name,
                                  "ordinal": ordinal, "offset": offset, "raw": record_bytes(raw),
                                  "transport": record_bytes(encoded),
                                  "base64": encoded.decode("ascii")}), flush=True)
                offset += len(raw)
            assert offset == identity["bytes"] and stream.read(1) == b""


def main():
    report = {"schema": "p196-isolated-five-row-key-observation-v1",
              "status": "INITIALIZING", "collection_complete": False,
              "theorem_acceptance": False, "global_p196_acceptance": False,
              "parent_artifact_acquisitions": 0, "accepted_proof_replays": 0,
              "source_commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "default_stack_soft_hard": list(resource.getrlimit(resource.RLIMIT_STACK)),
              "toolchain": EXPECTED["toolchain"], "cases": []}
    save_report(report)
    try:
        manifest_raw = (PACKET / "manifest.json").read_bytes()
        manifest = json.loads(manifest_raw)
        controller_pin = manifest.pop("controller_source_git_blob")
        assert manifest == EXPECTED
        assert file_record(Path(__file__).resolve(strict=True))["computed_git_blob"] == controller_pin
        activation_raw = (PACKET / "activation.json").read_bytes()
        activation = json.loads(activation_raw)
        assert set(activation) == {"schema", "enabled", "manifest_git_blob", "base_commit", "request_id"}
        assert activation["schema"] == "p196-five-row-key-diagnostic-activation-v1"
        assert activation["enabled"] is True
        assert activation["manifest_git_blob"] == record_bytes(manifest_raw)["computed_git_blob"]
        assert re.fullmatch("[0-9a-f]{40}", activation["base_commit"])
        assert activation["base_commit"] == os.environ["DIAGNOSTIC_BASE_COMMIT"]
        assert re.fullmatch("[A-Za-z0-9_-]{1,80}", activation["request_id"])
        assert os.environ["GITHUB_REF"] == "refs/heads/" + EXPECTED["branch"]
        assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
        report["request_id"] = activation["request_id"]
        report["activation"] = record_bytes(activation_raw)
        report["manifest"] = record_bytes(manifest_raw)
        report["controller"] = file_record(Path(__file__).resolve(strict=True))
        for name, raw in [("manifest.json", manifest_raw), ("activation.json", activation_raw),
                          ("diagnose.py", Path(__file__).read_bytes())]:
            (OUTPUT / name).write_bytes(raw)
        sources = []
        for row in EXPECTED["sources"]:
            raw = (PACKET / row["path"]).read_bytes()
            assert record_bytes(raw) == {key: row[key] for key in ("bytes", "sha256", "computed_git_blob")}
            assert re.findall(r"^import\s+(\S+)\s*$", raw.decode(), re.MULTILINE) == ["Std"]
            case_dir = OUTPUT / row["name"]
            assert not case_dir.exists()
            case_dir.mkdir()
            local = case_dir / EXPECTED["module_relative_path"]
            local.parent.mkdir(parents=True)
            local.write_bytes(raw)
            sources.append((row, case_dir, local))
        report["source_inputs"] = EXPECTED["sources"]
        report["status"] = "SOURCES_AUTHENTICATED"
        save_report(report)
        version = observe(["elan", "run", EXPECTED["toolchain"], "lean", "--version"],
                          OUTPUT, "version.log", EXPECTED["limits"]["version_wall_seconds"],
                          EXPECTED["limits"]["version_cpu_seconds"])
        report["version_observation"] = version
        save_report(report)
        assert version["exception"] is None and not version["wall_timeout"]
        assert version["returncode"] == 0
        assert version["cleanup"]["parent_reaped"] and version["cleanup"]["group_absent"]
        assert not version["cleanup"]["residual_group_after_leader_exit"]
        assert (OUTPUT / "version.log").read_text().strip() == EXPECTED["compiler_version"]
        for row, case_dir, local in sources:
            report["status"] = "OBSERVING_" + row["name"].upper()
            save_report(report)
            observation = observe(["elan", "run", EXPECTED["toolchain"], "lean", "-j1", "--root=" + str(case_dir), str(local)],
                                  case_dir, row["name"] + ".log",
                                  EXPECTED["limits"]["source_wall_seconds"],
                                  EXPECTED["limits"]["source_cpu_seconds"])
            observation["name"] = row["name"]
            observation["source_before"] = {key: row[key] for key in ("bytes", "sha256", "computed_git_blob")}
            observation["source_after"] = file_record(local)
            observation["unexpected_output_paths"] = sorted(
                p.relative_to(case_dir).as_posix() for p in case_dir.rglob("*")
                if p not in (local, local.parent, local.parent.parent))
            observation["lean_exit_zero"] = observation["returncode"] == 0
            observation["theorem_acceptance"] = False
            report["cases"].append(observation)
            save_report(report)
            assert observation["source_after"] == observation["source_before"]
            assert observation["unexpected_output_paths"] == [], "Unexpected output objects/files retained"
            if observation["exception"] is not None:
                raise RuntimeError("Source process failed to complete: " + str(observation["exception"]))
            assert observation["cleanup"]["process_started"]
            assert observation["cleanup"]["parent_reaped"] and observation["cleanup"]["group_absent"]
        assert len(report["cases"]) == 2
        report["status"] = "OBSERVATIONS_COLLECTED"
        report["collection_complete"] = True
        report["interpretation"] = (
            "Both source process outcomes are recorded, including nonzero exits and wall timeouts. "
            "Collection completion is not theorem acceptance, P196 acceptance, or a causal diagnosis.")
    except BaseException as error:
        report["status"] = "DIAGNOSTIC_INCOMPLETE"
        report["error"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        save_report(report)
    export_raw_files()
    print(json.dumps({"schema": "p196-isolated-diagnostic-summary-v1",
                      "collection_complete": report["collection_complete"],
                      "case_count": len(report["cases"]),
                      "theorem_acceptance": False, "global_p196_acceptance": False,
                      "report": file_record(OUTPUT / "report.json")}), flush=True)
    return 0 if report["collection_complete"] else 1


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupt)
    signal.signal(signal.SIGINT, interrupt)
    raise SystemExit(main())
