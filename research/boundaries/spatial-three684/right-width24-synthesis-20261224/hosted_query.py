#!/usr/bin/env python3
"""Invoke the reviewed first query once, preserving every actual process result."""
import hashlib, json, os, pathlib, shutil, signal, subprocess, sys, time, traceback

ROOT = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(sys.argv[1]).resolve()
assert os.environ.get("GITHUB_ACTIONS") == "true"
assert os.environ.get("GITHUB_EVENT_NAME") == "push"
assert os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "No automatic query rerun."
assert OUT.is_dir() and (OUT / "publication_receipt.json").is_file()
assert shutil.disk_usage(pathlib.Path.cwd()).free >= 64 * 1024 * 1024
assert not (OUT / "native_invocation.json").exists() and not (OUT / "query").exists()
query = json.loads((ROOT / "query.json").read_bytes())
publication = json.loads((OUT / "publication_receipt.json").read_bytes())
assert publication["status"] == "PUSH_SUCCEEDED_READBACK_MATCH" and publication["force"] is False
assert publication["readback"] == publication["commit"]

def digest(b):
    return hashlib.sha256(b).hexdigest()

def save(name, value):
    with (OUT / name).open("x") as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write("\n")

def run(label, command, timeout):
    begin = time.monotonic()
    log = OUT / (label + ".log")
    timed_out = False
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PIP_DISABLE_PIP_VERSION_CHECK="1")
    with log.open("xb") as f:
        process = subprocess.Popen(command, stdout=f, stderr=subprocess.STDOUT,
            env=env, start_new_session=True)
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait(timeout=10)
    raw = log.read_bytes()
    receipt = {"status": "ACTUAL_WALL_TIMEOUT_TERMINATED" if timed_out else "ACTUAL_PROCESS_EXIT",
        "command": command, "actual_exit_code": code, "wall_timeout": timed_out,
        "timeout_seconds": timeout, "elapsed_seconds": time.monotonic() - begin,
        "log_bytes": len(raw), "log_sha256": digest(raw)}
    save(label + "_receipt.json", receipt)
    print(json.dumps({"stage": label, **receipt}), flush=True)
    if timed_out or code != 0:
        raise RuntimeError(label + " failed; preserved actual exit " + str(code))
    return receipt

save("native_invocation.json", {"status": "PREPARING_FIRST_QUERY_NO_RESTART",
    "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "bootstrap": os.environ["GITHUB_SHA"], "source_commit": publication["commit"],
    "query_manifest_sha256": digest((ROOT / "query.json").read_bytes()),
    "complete_query_limit": 1, "old_census_rerun": False, "P196_resolved": False})
try:
    for name, pin in query["source_pins"].items():
        p = pathlib.Path.cwd() / name if name.startswith("lean/") else ROOT / name
        raw = p.read_bytes()
        assert digest(raw) == pin["sha256"] and len(raw) == pin["bytes"], name
    run("native_data_validation", ["node", str(ROOT / "validate_data.mjs"), str(ROOT),
        str(OUT / "data_validation.json")], 30)
    venv = pathlib.Path(os.environ["RUNNER_TEMP"]) / "f86-right24-solver-environment"
    assert not venv.exists()
    run("native_venv", [sys.executable, "-m", "venv", str(venv)], 60)
    python = str(venv / "bin" / "python")
    run("native_dependency_install", [python, "-m", "pip", "--disable-pip-version-check",
        "--no-input", "--no-cache-dir", "install", "--require-hashes",
        "--only-binary=:all:", "--no-deps", "--requirement", str(ROOT / "requirements.txt")], 120)
    run("native_query", [python, "-B", str(ROOT / "run_query.py"), str(OUT / "query")],
        query["limits"]["wall_seconds"])
    save("native_invocation_complete.json", {"status": "ACTUAL_QUERY_PROCESS_EXITED_ZERO",
        "solver_result": json.loads((OUT / "query" / "native_result.json").read_bytes()),
        "P196_resolved": False})
except BaseException as error:
    save("native_invocation_failure.json", {"status": "ACTUAL_WRAPPER_FAILURE",
        "error_type": type(error).__name__, "message": str(error),
        "traceback": traceback.format_exc(), "automatic_restart_authorized": False,
        "P196_resolved": False})
    raise
