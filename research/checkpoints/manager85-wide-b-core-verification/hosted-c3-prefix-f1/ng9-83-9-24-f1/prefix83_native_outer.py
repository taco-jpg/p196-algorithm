#!/usr/bin/env python3
"""prefix83 preflight: exact data guards, then Boolean-only active copy. No native call."""
import sys
sys.dont_write_bytecode = True
import argparse, hashlib, importlib.util, json, os, stat
from pathlib import Path
COMMON_SHA = "bcf97921b69eef85df8624a32d8357d34240b60cead767a18382ac05d146c9ba"
def load_common():
    path = Path(__file__).resolve().with_name("prefix83_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("prefix83_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()

import hashlib, json, os, pathlib, re, selectors, signal, subprocess, sys, time
root = pathlib.Path(os.environ["RUNNER_TEMP"]) / (
    "manager181-hosted-prefix83-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])
evidence, packet = root / "workflow", root / "execution" / "packet"
record = {"schema": "manager181-hosted-prefix83-original-outer-v1",
          "status": "PRELAUNCH_NO_NATIVE_PROCESS", "started_unix_time": time.time(),
          "controller_invocations": 0, "returncode": None, "pid": None,
          "timeout_seconds": 3000, "termination_grace_seconds": 60,
          "timeout_occurred": False, "forced_kill": False,
          "native_stage_cleanup_claimed_by_wrapper": False,
          "mathematical_acceptance": False}
proc, output, selector = None, None, None
stream_digest, stream_bytes = hashlib.sha256(), 0
exit_code = 1
def need(ok, message):
    if not ok:
        raise ValueError(message)
def write(path, value):
    with open(path, "x") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
def body(path, limit):
    with open(path, "rb") as stream:
        raw = stream.read(limit + 1)
    need(len(raw) <= limit, "Control body exceeds bound")
    return raw, hashlib.sha256(raw).hexdigest()
def send(sig):
    try:
        os.killpg(proc.pid, sig)
    except ProcessLookupError:
        pass
interrupted = False
def interrupted_handler(number, frame):
    global interrupted
    if interrupted:
        return
    interrupted = True
    raise InterruptedError("Outer received signal " + str(number))
signal.signal(signal.SIGTERM, interrupted_handler)
signal.signal(signal.SIGINT, interrupted_handler)
try:
    need(not any(os.environ.get(name) for name in (
        "GITHUB_TOKEN", "GH_TOKEN", "ACTIONS_RUNTIME_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN")),
        "Credential present in native step")
    config=c.load_config(root / "prefix83_config.json",os.environ["PREFIX83_CONFIG_SHA256"],True)
    raw, identity = body(root / "state" / "grant-bridge-result.json", 1048576)
    need(identity == os.environ["EXPECTED_GRANT_RESULT_SHA256"],
         "Validated grant result changed between steps")
    result = json.loads(raw)
    need(result["schema"] == "manager181-hosted-prefix83-grant-bridge-result-v1"
         and result["status"] == "EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED"
         and result["native_calls"] == 0, "Unexpected bridge outcome")
    need(all(result["actual_hosted_run"][key] == os.environ[key] for key in
         ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
          "GITHUB_REF", "GITHUB_JOB", "RUNNER_NAME")), "Grant result belongs to another run")
    need(time.time() <= result["census_deadline_unix_seconds"], "Actual census expired")
    label = result["attempt_id"]
    need(isinstance(label, str) and re.fullmatch(r"[A-Za-z0-9_-]{1,160}", label),
         "Invalid actual attempt label")
    attempt = root / "execution" / "attempts" / label
    auth_path = root / "state" / "authorization.json"
    auth_raw, auth_sha = body(auth_path, 1048576)
    auth = json.loads(auth_raw)
    need(auth["attempt_id"] == label and not attempt.exists(), "Fresh original attempt required")
    runtime = pathlib.Path("/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime")
    pairs = [
        ("packet", str(packet)), ("inputs", str(attempt / "inputs")),
        ("toolchain", str(runtime / "toolchain")),
        ("checker", str(runtime / "checker/.lake/build/bin/lean4checker")),
        ("runtime-receipt", str(packet / "evidence/runtime_fresh_intake.json")),
        ("output", str(attempt / "evidence")), ("authorization", str(auth_path)),
        ("expected-manifest", config["future"]["active_manifest_sha256"]),
        ("expected-runtime-receipt", "0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f"),
        ("expected-authorization", auth_sha)]
    expected = [sys.executable, "-I", "-B", str(packet / "gate.py")]
    for key, value in pairs:
        expected.extend(["--" + key, value])
    need(result["controller_argv"] == expected, "Entire validated original argv differs")
    need(body(packet / "gate.py", 20853)[1] == c.GATE_SHA
         and body(packet / "input-manifest.json", config["future"]["active_manifest_bytes"])[1] == pairs[7][1],
         "Native control bytes changed")
    record.update(controller_argv=expected, attempt_id=label, attempt_directory=str(attempt),
                  grant_result_sha256=identity, authorization_sha256=auth_sha,
                  cwd=str(root / "execution"), credentials_removed=True)
    write(evidence / "native_outer_prelaunch.json", record)
    output = open(evidence / "native.full.log", "xb", buffering=0)
    env = dict(os.environ)
    for key in ("GITHUB_TOKEN", "GH_TOKEN", "ACTIONS_RUNTIME_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
        env.pop(key, None)
    proc = subprocess.Popen(expected, cwd=str(root / "execution"), env=env,
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, start_new_session=True)
    record.update(status="ORIGINAL_CONTROLLER_RUNNING", controller_invocations=1, pid=proc.pid)
    write(evidence / "native_outer_started.json", record)
    selector = selectors.DefaultSelector()
    selector.register(proc.stdout, selectors.EVENT_READ)
    started = time.monotonic()
    deadline, term_at, ended_at = started + 3000, None, None
    pipe_complete = False
    while True:
        now = time.monotonic()
        if now >= deadline and proc.poll() is None and term_at is None:
            record["timeout_occurred"] = True
            term_at = now
            send(signal.SIGTERM)
        if term_at is not None and now - term_at >= 60 and proc.poll() is None:
            record["forced_kill"] = True
            send(signal.SIGKILL)
        for key, unused in selector.select(timeout=0.5):
            block = os.read(key.fileobj.fileno(), 65536)
            if block:
                output.write(block)
                stream_digest.update(block)
                stream_bytes += len(block)
                sys.stdout.buffer.write(block)
                sys.stdout.buffer.flush()
            else:
                selector.unregister(key.fileobj)
                pipe_complete = True
        if proc.poll() is not None:
            ended_at = ended_at or time.monotonic()
            if pipe_complete:
                break
            if time.monotonic() - ended_at > 15:
                raise RuntimeError("Controller exited but output pipe did not close")
    record["returncode"] = proc.wait(timeout=1)
    record["output_pipe_complete"] = pipe_complete
    record["status"] = "ORIGINAL_CONTROLLER_TERMINATED_TIMEOUT" if record["timeout_occurred"] else "ORIGINAL_CONTROLLER_COMPLETED"
    exit_code = 0 if record["returncode"] == 0 and not record["timeout_occurred"] else 1
except BaseException as error:
    record.update(status="OUTER_FAILED_OR_INTERRUPTED",
                  error_type=type(error).__name__, error=str(error)[:2048])
    exit_code = 1
finally:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    if proc is not None:
        if proc.poll() is None:
            send(signal.SIGTERM)
            try:
                proc.wait(timeout=60)
            except subprocess.TimeoutExpired:
                record["forced_kill"] = True
                send(signal.SIGKILL)
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    record["outer_process_reap_failed"] = True
        record["returncode"] = proc.poll()
        record["outer_process_reaped"] = proc.poll() is not None
        if proc.stdout is not None:
            proc.stdout.close()
    if selector is not None:
        selector.close()
    if output is not None:
        output.flush()
        os.fsync(output.fileno())
        output.close()
    record["stream"] = {
        "path": str(evidence / "native.full.log") if output is not None else None,
        "bytes": stream_bytes, "sha256": stream_digest.hexdigest(),
        "complete_pipe_observed": record.get("output_pipe_complete", False)}
    record["finished_unix_time"] = time.time()
    record["wrapper_exit_code"] = exit_code
    write(evidence / "native_outer_terminal.json", record)
print(json.dumps(record, sort_keys=True))
raise SystemExit(exit_code)
