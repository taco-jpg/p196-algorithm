"""Read one exact retained GitHub artifact without rerunning any Lean command."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import resource
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
REPO = "taco-jpg/p196-algorithm"
ARTIFACT = 17768838045
ARTIFACT_BYTES = 17644974
ARTIFACT_SHA256 = "3f8e986200d898cef3f0fa9ff4862d5f36ce9a8b429781c9a7ab53521b3add88"
SOURCE_COMMIT = "e06acdfab9cdc9747b4a41d029d3d3e91381815d"
SOURCE_RUN = "51589680662"
MANIFEST_SHA256 = "82ad5bcbd1ea591e4e4d270014813411fd0f990e4f342c7b4aa07f16efa43f24"
RUNNER_SHA256 = "3388edab40c48066a9aaee1d857f3cd9343e664b2896ad8cb2089268a24724f9"
PREFIX = Path("reports/research/AAECSpatialCoherenceGate")
OUTPUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-artifact-readback"
OUTPUT.mkdir(parents=True, exist_ok=True)
MARKER = "AAEC_ARTIFACT_READBACK_JSON "
MAX_STDOUT = 512 * 1024
MAX_READ_TOTAL = 32 * 1024**2
emitted = 0
read_total = 0

def sha(data):
    return hashlib.sha256(data).hexdigest()

def emit(row):
    global emitted
    line = MARKER + json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
    encoded = line.encode("utf-8")
    assert emitted + len(encoded) <= MAX_STDOUT, "readback stdout bound"
    sys.stdout.write(line)
    sys.stdout.flush()
    emitted += len(encoded)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def bounded_response(response, expected):
    advertised = response.headers.get("Content-Length")
    if advertised is not None:
        assert int(advertised) == expected, "artifact advertised size mismatch"
    result = bytearray()
    while True:
        block = response.read(min(1024 * 1024, expected + 1 - len(result)))
        if not block:
            break
        result.extend(block)
        assert len(result) <= expected, "artifact download size bound"
    assert len(result) == expected, "artifact actual size mismatch"
    return bytes(result)

def download_artifact():
    token = os.environ["GITHUB_TOKEN"]
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT) + "/zip",
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-exact-artifact-readback"})
    opener = urllib.request.build_opener(NoRedirect())
    redirect = None
    try:
        with opener.open(request, timeout=30) as response:
            data = bounded_response(response, ARTIFACT_BYTES)
    except urllib.error.HTTPError as error:
        if error.code not in (302, 303, 307, 308):
            raise RuntimeError("artifact API rejected request: HTTP " + str(error.code)) from None
        redirect = error.headers.get("Location")
        error.close()
    except Exception as error:
        raise RuntimeError("artifact API transport failed: " + type(error).__name__) from None
    if redirect is not None:
        parsed = urllib.parse.urlparse(redirect)
        assert parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password
        # The signed URL is never printed and receives no Authorization header.
        request2 = urllib.request.Request(redirect, headers={"User-Agent": "p196-exact-artifact-readback"})
        try:
            with opener.open(request2, timeout=30) as response:
                data = bounded_response(response, ARTIFACT_BYTES)
        except Exception as error:
            raise RuntimeError("artifact storage transport failed: " + type(error).__name__) from None
    assert sha(data) == ARTIFACT_SHA256, "artifact digest mismatch"
    return data

manifest_raw = (PREFIX / "manifest.json").read_bytes()
assert sha(manifest_raw) == MANIFEST_SHA256, "frozen manifest mismatch"
config = json.loads(manifest_raw)
assert config["runner_sha256"] == RUNNER_SHA256
archive = zipfile.ZipFile(io.BytesIO(download_artifact()))
names = archive.namelist()
assert len(names) <= 4096 and len(set(names)) == len(names), "unexpected artifact directory"
report_matches = [n for n in names if n.endswith("aaec-spatial-target-evidence/TARGET_GATE_REPORT.json")]
assert len(report_matches) == 1, "ambiguous artifact gate report"
report_name = report_matches[0]
evidence_prefix = report_name[:-len("TARGET_GATE_REPORT.json")]

def read_member(name, limit):
    global read_total
    item = archive.getinfo(name)
    assert not item.is_dir() and 0 <= item.file_size <= limit
    assert read_total + item.file_size <= MAX_READ_TOTAL, "aggregate ZIP read bound"
    with archive.open(item) as stream:
        data = stream.read(limit + 1)
    assert len(data) == item.file_size and len(data) <= limit
    read_total += len(data)
    return data

report_raw = read_member(report_name, 256 * 1024)
report = json.loads(report_raw)
assert report["schema"] == "p196.standalone_target_gate.v1"
assert report["source_commit"] == SOURCE_COMMIT
assert str(report["run_id"]) == SOURCE_RUN
assert report["input_manifest_sha256"] == MANIFEST_SHA256
assert report["runner_sha256"] == RUNNER_SHA256
assert report["requested_modules"] == config["pending_modules"]
assert report["protected_baseline_dependency_rebuilds"] == 0
assert report["invented_lake_traces"] == 0
assert report["canonical_whole_closure_gate"] is False
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
accepted = []
failed = []
for module in config["pending_modules"]:
    target = report.get("targets", {}).get(module)
    if target is None:
        continue
    if target.get("passed") is not True:
        failed.append({"module": module, "steps": target.get("steps", []),
                       "error": target.get("error"), "passed": target.get("passed")})
        continue
    pin = config["modules"][module]
    assert target["module"] == module
    assert target["source_commit"] == SOURCE_COMMIT and str(target["run_id"]) == SOURCE_RUN
    assert target["source_sha256"] == pin["source_sha256"] and target["source_unchanged"] is True
    assert target["compiled_olean_sha256"] == target["post_replay_olean_sha256"]
    assert [s["step"] for s in target["steps"]] == ["compile", "kernel_replay"]
    assert all(s["exit"] == s["native_returncode"] == 0 for s in target["steps"])
    assert set(target["axioms"]) == set(pin["expected_endpoints"])
    assert all(set(v) <= allowed_axioms for v in target["axioms"].values())
    assert target["official_checker_commit"] == config["official_checker_commit"]
    assert target["official_checker_binary_sha256"] == config["expected_checker_binary_sha256"]
    relative = module.replace(".", "/")
    source = read_member(evidence_prefix + "overlay/" + relative + ".lean", 1024**2)
    obj = read_member(evidence_prefix + "overlay/" + relative + ".olean", 8 * 1024**2)
    assert sha(source) == target["source_sha256"]
    assert sha(obj) == target["compiled_olean_sha256"]
    for step in target["steps"]:
        log = read_member(evidence_prefix + step["log"], 128 * 1024)
        assert sha(log) == step["log_sha256"]
    accepted.append({"module": module, "source_sha256": sha(source),
                     "olean_sha256": sha(obj), "source_bytes": len(source),
                     "olean_bytes": len(obj), "endpoints": sorted(target["axioms"])})
if accepted:
    assert report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
    assert report["compiler_binary_sha256"] == config["expected_compiler_binary_sha256"]
    assert report["official_checker_binary_sha256"] == config["expected_checker_binary_sha256"]
    assert report["official_checker_commit"] == config["official_checker_commit"]
    assert report["validated_previous_dependency_objects"] == 94
    assert report["validated_pending_targets"] == 17

diagnostics = []
diagnostic_bytes = 0
for module in config["pending_modules"]:
    target = report.get("targets", {}).get(module, {})
    for step in target.get("steps", []):
        if step.get("native_returncode", step.get("exit")) == 0:
            continue
        log_name = evidence_prefix + step["log"]
        log = read_member(log_name, 1024**2)
        if step.get("log_sha256"):
            assert sha(log) == step["log_sha256"]
        visible = log[:min(16384, 32768 - diagnostic_bytes)]
        diagnostic_bytes += len(visible)
        diagnostics.append({"module": module, "step": step["step"],
            "exit": step.get("exit"), "native_returncode": step.get("native_returncode"),
            "log_sha256": sha(log), "log_bytes": len(log),
            "shown_bytes": len(visible), "truncated": len(visible) != len(log),
            "text": visible.decode("utf-8", errors="replace")})

record = {"schema": "p196.exact_artifact_readback.v1",
          "artifact_id": ARTIFACT, "artifact_sha256": ARTIFACT_SHA256,
          "artifact_bytes": ARTIFACT_BYTES, "source_commit": SOURCE_COMMIT,
          "source_run": SOURCE_RUN, "readback_commit": os.environ["GITHUB_SHA"],
          "readback_run": os.environ["GITHUB_RUN_ID"],
          "gate_report_sha256": sha(report_raw), "gate_report_bytes": len(report_raw),
          "manifest_sha256": MANIFEST_SHA256, "gate_status": report["status"],
          "errors": report["errors"], "accepted": accepted, "failed": failed,
          "unattempted": [m for m in config["pending_modules"] if m not in report.get("targets", {})],
          "diagnostics": diagnostics, "read_only": True, "Lean_rerun": False,
          "P196_decided": False}
(OUTPUT / "TARGET_GATE_REPORT.json").write_bytes(report_raw)
(OUTPUT / "READBACK.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
emit({"record": "summary", **record})
for index in range((len(report_raw) + 3071) // 3072):
    chunk = report_raw[index*3072:(index+1)*3072]
    emit({"record": "report_chunk", "index": index, "bytes": len(chunk),
          "base64": base64.b64encode(chunk).decode("ascii")})
emit({"record": "complete", "report_sha256": sha(report_raw),
      "report_bytes": len(report_raw), "report_chunks": (len(report_raw)+3071)//3072,
      "accepted_targets": len(accepted), "Lean_rerun": False, "read_only": True})
