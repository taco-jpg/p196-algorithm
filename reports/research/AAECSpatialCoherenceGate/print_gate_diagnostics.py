"""Bounded exact report readback; complete proof evidence remains in the artifact."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import sys

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-spatial-target-evidence"
PREFIX = Path(os.environ["GITHUB_WORKSPACE"]) / "reports/research/AAECSpatialCoherenceGate"
CONFIG = json.loads((PREFIX / "manifest.json").read_bytes())
assert hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == CONFIG["report_exporter_sha256"]
MARKER = "AAEC_GATE_DIAGNOSTIC_JSON "
MAX_REPORT = 256 * 1024
MAX_STDOUT = 512 * 1024
MAX_ONE_LOG = 16 * 1024
MAX_TOTAL_LOGS = 32 * 1024
emitted = 0

def emit(row):
    global emitted
    line = MARKER + json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
    data = line.encode("utf-8")
    assert emitted + len(data) <= MAX_STDOUT
    sys.stdout.write(line)
    sys.stdout.flush()
    emitted += len(data)

path = OUT / "TARGET_GATE_REPORT.json"
if not path.is_file():
    emit({"record": "no_gate_report", "status": "NO_TARGET_GATE_REPORT_CREATED",
          "target_gate_success_observed": False})
    raise SystemExit(0)
assert path.stat().st_size <= MAX_REPORT
raw = path.read_bytes()
assert len(raw) <= MAX_REPORT
report = json.loads(raw)
digest = hashlib.sha256(raw).hexdigest()
chunks = (len(raw) + 3071) // 3072
emit({"record": "report_begin", "sha256": digest, "bytes": len(raw), "chunks": chunks,
      "source_commit": report.get("source_commit"), "run_id": report.get("run_id"),
      "status": report.get("status"), "input_manifest_sha256": report.get("input_manifest_sha256")})
for index in range(chunks):
    chunk = raw[index*3072:(index+1)*3072]
    emit({"record": "report_chunk", "report_sha256": digest, "index": index,
          "bytes": len(chunk), "base64": base64.b64encode(chunk).decode("ascii")})
shown = 0
logs = 0
for module in report.get("requested_modules", []):
    row = report.get("targets", {}).get(module)
    if not row or row.get("passed") is True:
        continue
    for step in row.get("steps", []):
        if step.get("step") != "compile" and step.get("exit") == 0:
            continue
        if shown >= MAX_TOTAL_LOGS:
            break
        rel = PurePosixPath(step["log"])
        assert not rel.is_absolute() and ".." not in rel.parts
        assert str(rel).startswith("verification/")
        log = OUT / rel
        assert log.is_file()
        size = log.stat().st_size
        with log.open("rb") as stream:
            visible = stream.read(min(MAX_ONE_LOG, MAX_TOTAL_LOGS - shown))
        shown += len(visible)
        log_digest = None
        if size <= 4 * 1024**2:
            h = hashlib.sha256()
            with log.open("rb") as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    h.update(block)
            log_digest = h.hexdigest()
            assert log_digest == step["log_sha256"]
        emit({"record": "failed_target_log", "module": module, "step": step["step"],
              "exit": step.get("exit"), "native_returncode": step.get("native_returncode"),
              "log_sha256_from_report": step.get("log_sha256"),
              "sha256_rechecked": log_digest, "bytes": size, "shown_bytes": len(visible),
              "truncated": size != len(visible),
              "base64": base64.b64encode(visible).decode("ascii")})
        logs += 1
emit({"record": "complete", "report_sha256": digest, "report_bytes": len(raw),
      "report_chunks": chunks, "shown_log_bytes": shown, "shown_logs": logs,
      "object_or_source_bytes_exported": False, "artifact_retains_complete_evidence": True})
