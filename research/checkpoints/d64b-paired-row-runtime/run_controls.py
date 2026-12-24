"""Run only the reviewed pure support controls and retain actual evidence."""
from pathlib import Path
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import time
import traceback

ROOT = Path.cwd()
HERE = Path(__file__).resolve().parent
OUT = Path(os.environ["RUNNER_TEMP"]) / "d64b-paired-row-runtime"
OUT.mkdir(parents=True, exist_ok=True)
MANIFEST_SHA = "0452d9fe1d94799faafce99b46a0a2855d0d5836602f3f1924a3967e4f2fe7aa"
WORKFLOW = ".github/workflows/research-d64b-paired-row-runtime.yml"
SHA = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()
def bind(path):
    path = Path(path)
    return {"path": str(path.relative_to(ROOT)), "sha256": SHA(path),
            "bytes": path.stat().st_size}
record = {"status": "PREFLIGHT_NOT_COMPLETED", "original_queries": 0,
          "Lean_launches": 0, "original_model_constructors": 0}
exit_code = 1
try:
    assert not sys.flags.optimize
    manifest_path = HERE / "manifest.json"
    assert SHA(manifest_path) == MANIFEST_SHA
    m = json.loads(manifest_path.read_text())
    assert os.environ["GITHUB_REF_NAME"] == m["branch"]
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    commit = git("rev-parse", "HEAD")
    assert commit == os.environ["GITHUB_SHA"]
    assert git("rev-parse", "HEAD^") == m["base_commit"]
    expected = set(m["new_runtime_sources"]) | {
        m["control_path"] + "/manifest.json",
        m["control_path"] + "/run_controls.py", WORKFLOW}
    changed = set(git("diff", "--name-only", m["base_commit"], "HEAD").splitlines())
    assert changed == expected, sorted(changed ^ expected)
    for path, row in m["new_runtime_sources"].items():
        assert SHA(ROOT/path) == row["sha256"], path
        assert git("hash-object", path) == row["git_blob"], path
    for path, digest in m["checked_Lean_source_hashes"].items():
        assert SHA(ROOT/path) == digest, path
    copied = []
    for path in sorted(expected | set(m["checked_Lean_source_hashes"])):
        src, dest = ROOT/path, OUT/"source"/path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
        assert dest.read_bytes() == src.read_bytes()
        copied.append(bind(src))
    record.update(status="EXACT_SOURCE_PREFLIGHT_PASSED", source_commit=commit,
                  base_commit=m["base_commit"], branch=m["branch"],
                  run_id=int(os.environ["GITHUB_RUN_ID"]),
                  run_attempt=int(os.environ["GITHUB_RUN_ATTEMPT"]),
                  manifest_sha256=MANIFEST_SHA, sources=copied,
                  limits=m["limits"], checked_proof=m["checked_proof"])
    (OUT/"preflight.json").write_text(json.dumps(record, indent=2, sort_keys=True)+"\n")
    assert not (OUT/"validation_receipt.json").exists()
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (512*1024**2, 512*1024**2))
        resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
        available = os.sched_getaffinity(0)
        os.sched_setaffinity(0, {min(available)})
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONOPTIMIZE"] = "0"
    start = time.monotonic()
    try:
        result = subprocess.run(
            [sys.executable, "-B", str(HERE/"validate_support.py")],
            cwd=ROOT, env=env, preexec_fn=limits,
            capture_output=True, timeout=180)
        stdout, stderr = result.stdout, result.stderr
        record.update(process_exit_code=result.returncode,
                      elapsed_seconds=time.monotonic()-start)
    except subprocess.TimeoutExpired as err:
        stdout, stderr = err.stdout or b"", err.stderr or b""
        record.update(process_exit_code=None, elapsed_seconds=time.monotonic()-start,
                      timeout=True)
    (OUT/"validation.stdout").write_bytes(stdout)
    (OUT/"validation.stderr").write_bytes(stderr)
    record.update(stdout_sha256=SHA(OUT/"validation.stdout"),
                  stderr_sha256=SHA(OUT/"validation.stderr"),
                  all_child_process_peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if record["process_exit_code"] == 0:
        output = json.loads(stdout)
        assert output["status"] == "PASS_PURE_PAIRED_ROW_SUPPORT_CONTROLS"
        assert output["rows"] == 3040 and output["states"] == 160
        assert output["all16_fields_retained"] is True
        assert output["original_queries"] == output["Lean_launches"] == 0
        assert output["original_model_constructors"] == 0
        assert output["proof_manifest_sha256"] == m["checked_proof"]["frozen_manifest_sha256"]
        assert output["counts"]["positive"] > 0 and output["counts"]["negative"] > 0
        assert output["counts"]["single_field_controls"] == 512
        assert output["counts"]["physical_boundary_cases"] == 24
        assert output["counts"]["long_width_controls"] == 4
        record.update(status="PASS_PURE_SUPPORT_CONTROLS_NO_ORIGINAL_MODEL",
                      result=output, actual_variable_ID_integration="PENDING_SEPARATE_REVIEW")
        exit_code = 0
    else:
        record.update(status="FAILED_PURE_SUPPORT_CONTROLS")
except BaseException:
    record.update(status="FAILED_PREFLIGHT_OR_VALIDATION", error=traceback.format_exc())
finally:
    record["driver_sha256"] = SHA(Path(__file__))
    record["workflow_sha256"] = SHA(ROOT/WORKFLOW)
    record["no_new_Lean_gate_claim"] = True
    (OUT/"validation_receipt.json").write_text(json.dumps(record, indent=2, sort_keys=True)+"\n")
    (OUT/"validation_exit_code.txt").write_text(str(exit_code)+"\n")
    print(json.dumps(record, indent=2, sort_keys=True), flush=True)
sys.exit(exit_code)
