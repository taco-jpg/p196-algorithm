"""Recover five accepted dependency pairs from the exact encoding artifact.

The ZIP transport origin is run51614368670. Mathematical acceptance remains the
unchanged e06 source/object receipts retained inside that artifact. The encoding
report and manifest certify that those imports stayed byte-identical.
No compiler, checker, solver or cache restore runs here. Unaccepted objects
never enter imports; old failures remain outside the overlay.
"""
from pathlib import Path, PurePosixPath
import hashlib
import io
import json
import os
import re
import resource
import urllib.error
import urllib.parse
import urllib.request
import zipfile

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
TEMP = Path(os.environ["RUNNER_TEMP"])
PREFIX = ROOT / "reports/research/AAECSpatialCoherenceGate"
OUT = TEMP / "aaec-spatial-target-evidence"
OVERLAY = OUT / "overlay"
REPO = "taco-jpg/p196-algorithm"
ARTIFACT = 17779459166
ARTIFACT_BYTES = 17631321
ARTIFACT_SHA256 = "b9f6ff5118f026bcf56976dfcafb93f5d119ec92d4e206dc2d0d743bf52f42a2"
TRANSPORT_COMMIT = "236195b41f1b2351d35ef598453ebdaae42176bc"
TRANSPORT_RUN = "51614368670"
TRANSPORT_MANIFEST_SHA256 = "ed0c8c7463c2a0836d998110098b424fba9dc938ad7cfa825172b6183d2a1709"
TRANSPORT_REPORT_SHA256 = "023bc6f973b95e96098c62181204778f94cbf3a5bbcc6b7470f5d5e1a51f1bbc"
SOURCE_COMMIT = "e06acdfab9cdc9747b4a41d029d3d3e91381815d"
SOURCE_RUN = "51589680662"
PRIOR_MANIFEST_SHA256 = "82ad5bcbd1ea591e4e4d270014813411fd0f990e4f342c7b4aa07f16efa43f24"
REPORT_SHA256 = "cf8d6c8650baf2508f6a7164fcb53331e2c1d4608fe133a78973b3d18c243ee9"
RUNNER_SHA256 = "3388edab40c48066a9aaee1d857f3cd9343e664b2896ad8cb2089268a24724f9"
MAX_READ_TOTAL = 32 * 1024**2
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def relative(path):
    p = PurePosixPath(path)
    assert path and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in path and str(p) == path
    return p

def bounded_file(path, limit):
    assert path.is_file() and path.stat().st_size <= limit
    data = path.read_bytes()
    assert len(data) <= limit
    return data

CONFIG_RAW = bounded_file(PREFIX / "manifest.json", 8 * 1024**2)
CONFIG = json.loads(CONFIG_RAW)
assert sha(Path(__file__).read_bytes()) == CONFIG["artifact_intake_sha256"]
entry = CONFIG["accepted_artifact_intake"]
assert entry["artifact_id"] == ARTIFACT
assert entry["artifact_bytes"] == ARTIFACT_BYTES
assert entry["artifact_sha256"] == ARTIFACT_SHA256
assert entry["source_commit"] == SOURCE_COMMIT
assert str(entry["run_id"]) == SOURCE_RUN
assert entry["prior_manifest_sha256"] == PRIOR_MANIFEST_SHA256
assert entry["report_sha256"] == REPORT_SHA256
assert entry["runner_sha256"] == RUNNER_SHA256 == CONFIG["runner_sha256"]
assert entry["transport_source_commit"] == TRANSPORT_COMMIT
assert str(entry["transport_run_id"]) == TRANSPORT_RUN
assert entry["transport_manifest_sha256"] == TRANSPORT_MANIFEST_SHA256
assert entry["transport_report_sha256"] == TRANSPORT_REPORT_SHA256
assert not OUT.exists(), "Intake requires a fresh target evidence directory"
prior_raw = bounded_file(ROOT / relative(entry["prior_manifest_path"]), 8 * 1024**2)
report_expected = bounded_file(ROOT / relative(entry["report_path"]), 256 * 1024)
assert sha(prior_raw) == PRIOR_MANIFEST_SHA256
assert sha(report_expected) == REPORT_SHA256
prior_manifest = json.loads(prior_raw)
transport_manifest_raw = bounded_file(ROOT / relative(entry["transport_manifest_path"]), 8 * 1024**2)
transport_report_expected = bounded_file(ROOT / relative(entry["transport_report_path"]), 256 * 1024)
assert sha(transport_manifest_raw) == TRANSPORT_MANIFEST_SHA256
assert sha(transport_report_expected) == TRANSPORT_REPORT_SHA256
transport_manifest = json.loads(transport_manifest_raw)
assert transport_manifest["runner_sha256"] == prior_manifest["runner_sha256"] == RUNNER_SHA256
assert transport_manifest["resource_limits"] == CONFIG["resource_limits"]
assert prior_manifest["resource_limits"] == CONFIG["resource_limits"] == {
    "one_cpu": True, "lean_threads": 1, "address_space_bytes": 8589934592,
    "cpu_seconds_per_command": 1200, "wall_seconds_per_command": 1200}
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


archive = zipfile.ZipFile(io.BytesIO(download_artifact()))
names = archive.namelist()
assert len(names) <= 4096 and len(set(names)) == len(names)
for name in names:
    relative(name.rstrip("/"))
matches = [name for name in names
           if name.endswith("aaec-spatial-target-evidence/TARGET_GATE_REPORT.json")]
assert len(matches) == 1, "Ambiguous prior gate report"
report_name = matches[0]
evidence_prefix = report_name[:-len("TARGET_GATE_REPORT.json")]
read_total = 0

def read_member(name, limit):
    global read_total
    relative(name)
    item = archive.getinfo(name)
    assert not item.is_dir() and 0 <= item.file_size <= limit
    assert ((item.external_attr >> 16) & 0o170000) in (0, 0o100000)
    assert read_total + item.file_size <= MAX_READ_TOTAL
    with archive.open(item) as stream:
        data = stream.read(limit + 1)
    assert len(data) == item.file_size and len(data) <= limit
    read_total += len(data)
    return data

transport_report_raw = read_member(report_name, 256 * 1024)
assert transport_report_raw == transport_report_expected
transport_report = json.loads(transport_report_raw)
assert transport_report["schema"] == "p196.standalone_target_gate.v1"
assert transport_report["status"] == "passed"
assert transport_report["source_commit"] == TRANSPORT_COMMIT
assert str(transport_report["run_id"]) == TRANSPORT_RUN
assert transport_report["input_manifest_sha256"] == TRANSPORT_MANIFEST_SHA256
assert transport_report["runner_sha256"] == RUNNER_SHA256
assert transport_report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
assert transport_report["compiler_binary_sha256"] == CONFIG["expected_compiler_binary_sha256"]
assert transport_report["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
assert transport_report["official_checker_commit"] == CONFIG["official_checker_commit"]
assert transport_report["toolchain"] == CONFIG["toolchain"]
assert transport_report["dependency_rebuilds"] == 0
assert transport_report["protected_baseline_dependency_rebuilds"] == 0
assert transport_report["invented_lake_traces"] == 0
assert transport_report["canonical_whole_closure_gate"] is False
assert transport_report["previous_dependencies_unchanged"] is True
assert transport_report["validated_previous_dependency_objects"] == 104
assert transport_report["validated_pending_targets"] == 1
assert transport_report["requested_modules"] == transport_manifest["pending_modules"]
assert set(transport_report["targets"]) == set(transport_manifest["pending_modules"])
for module, row in transport_report["targets"].items():
    spec = transport_manifest["modules"][module]
    assert row["passed"] is True and row["source_unchanged"] is True
    assert row["module"] == module and row["source_commit"] == TRANSPORT_COMMIT
    assert str(row["run_id"]) == TRANSPORT_RUN
    assert row["source_sha256"] == spec["source_sha256"]
    assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"]
    assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
    assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
    assert set(row["axioms"]) == set(spec["expected_endpoints"])
    assert all(set(v) <= ALLOWED_AXIOMS for v in row["axioms"].values())

acceptance_prefix = evidence_prefix + "accepted_artifact_history/" + SOURCE_RUN + "/"
report_raw = read_member(acceptance_prefix + "TARGET_GATE_REPORT.json", 256 * 1024)
assert report_raw == report_expected
assert read_member(acceptance_prefix + "prior_manifest.json", 8 * 1024**2) == prior_raw
report = json.loads(report_raw)
assert report["schema"] == "p196.standalone_target_gate.v1"
assert report["source_commit"] == SOURCE_COMMIT and str(report["run_id"]) == SOURCE_RUN
assert report["input_manifest_sha256"] == PRIOR_MANIFEST_SHA256
assert report["runner_sha256"] == RUNNER_SHA256
assert report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
assert report["compiler_binary_sha256"] == CONFIG["expected_compiler_binary_sha256"]
assert report["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
assert report["official_checker_commit"] == CONFIG["official_checker_commit"]
assert report["toolchain"] == CONFIG["toolchain"]
assert report["protected_baseline_dependency_rebuilds"] == 0
assert report["invented_lake_traces"] == 0
assert report["canonical_whole_closure_gate"] is False
assert report["validated_previous_dependency_objects"] == entry["prior_ready_modules"] == 94
assert report["validated_pending_targets"] == len(prior_manifest["pending_modules"]) == 17
assert report["requested_modules"] == prior_manifest["pending_modules"]

baseline = set(prior_manifest["modules"]) - set(prior_manifest["pending_modules"])
assert len(baseline) == 94
selected = entry["modules"]
assert len(selected) == len(set(selected)) == 5
assert selected == [m for m in prior_manifest["pending_modules"] if m in set(selected)]
accepted = {m for m, row in report["targets"].items() if row.get("passed") is True}
assert len(accepted) == 15 and set(selected) <= accepted
assert set(CONFIG["modules"]) - set(CONFIG["pending_modules"]) == baseline | set(selected)
assert len(CONFIG["modules"]) == 101 and len(CONFIG["pending_modules"]) == 2
for module in baseline:
    current = CONFIG["modules"][module]
    previous = prior_manifest["modules"][module]
    for field in ("source_sha256", "olean_sha256", "imports"):
        assert current[field] == previous[field], (module, field, "baseline changed")
        assert current[field] == transport_manifest["modules"][module][field], (module, field, "carrier baseline changed")
    assert current["status"] == "previously_verified"

history = {}
validated = []
added = {item["module"] for item in CONFIG["added_sources"]}
for module in selected:
    assert re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", module) or module == "InteriorEncodingReflection"
    current = CONFIG["modules"][module]
    previous = prior_manifest["modules"][module]
    row = report["targets"][module]
    assert current["status"] == "previously_verified"
    assert module not in CONFIG["pending_modules"] and module not in added
    assert row["passed"] is True and row["source_unchanged"] is True
    assert row["module"] == module
    assert row["source_commit"] == SOURCE_COMMIT and str(row["run_id"]) == SOURCE_RUN
    assert row["source_sha256"] == current["source_sha256"] == previous["source_sha256"]
    assert current["imports"] == previous["imports"]
    assert transport_manifest["modules"][module]["status"] == "previously_verified"
    assert module not in transport_manifest["pending_modules"]
    for field in ("source_sha256", "olean_sha256", "imports"):
        assert current[field] == transport_manifest["modules"][module][field], (module, field, "carrier import changed")
    assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"] == current["olean_sha256"]
    assert row["official_checker_commit"] == CONFIG["official_checker_commit"]
    assert row["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
    assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
    assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
    assert set(row["axioms"]) == set(current["expected_endpoints"]) == set(previous["expected_endpoints"])
    assert all(set(v) <= ALLOWED_AXIOMS for v in row["axioms"].values())
    direct = {m for m in current["imports"]
              if m.startswith("P196.") or m == "InteriorEncodingReflection"}
    assert set(row["dependency_source_object_hashes"]) == direct
    for dependency, pins in row["dependency_source_object_hashes"].items():
        dep = CONFIG["modules"][dependency]
        assert dependency in baseline | set(selected)
        assert pins["source_sha256"] == dep["source_sha256"]
        assert pins["olean_sha256"] == dep["olean_sha256"]

    rel = module.replace(".", "/")
    source_name = "overlay/" + rel + ".lean"
    object_name = "overlay/" + rel + ".olean"
    assert source_name not in CONFIG["archive_files"] and object_name not in CONFIG["archive_files"]
    source = read_member(evidence_prefix + source_name, 1024**2)
    obj = read_member(evidence_prefix + object_name, 8 * 1024**2)
    assert sha(source) == current["source_sha256"]
    assert sha(obj) == current["olean_sha256"]
    compile_log = None
    for step in row["steps"]:
        relative(step["log"])
        assert step["log"].startswith("verification/")
        log = read_member(acceptance_prefix + step["log"], 128 * 1024)
        assert sha(log) == step["log_sha256"]
        history[step["log"]] = log
        if step["step"] == "compile":
            compile_log = log.decode("utf-8")
    axioms = {name: [x.strip() for x in values.split(",") if x.strip()]
              for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_log)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", compile_log):
        axioms[name] = []
    assert axioms == row["axioms"]
    record_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
    record_raw = read_member(acceptance_prefix + record_name, 256 * 1024)
    assert json.loads(record_raw) == row
    history[record_name] = record_raw
    validated.append((module, source_name, source, object_name, obj))

# Preserve the observed failed source, receipt and full logs outside imports.
failed = [m for m in prior_manifest["pending_modules"]
          if m in report["targets"] and report["targets"][m].get("passed") is not True]
assert failed == ["P196.UniformCapGluing.RightSingleZeroPairEncoding"]
for module in failed:
    row = report["targets"][module]
    rel = module.replace(".", "/")
    source = read_member(acceptance_prefix + "failed_sources/" + rel + ".lean", 1024**2)
    assert sha(source) == row["source_sha256"] == prior_manifest["modules"][module]["source_sha256"]
    history["failed_sources/" + rel + ".lean"] = source
    for step in row["steps"]:
        relative(step["log"])
        assert step["log"].startswith("verification/")
        log = read_member(acceptance_prefix + step["log"], 128 * 1024)
        assert sha(log) == step["log_sha256"]
        history[step["log"]] = log
    record_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
    record_raw = read_member(acceptance_prefix + record_name, 256 * 1024)
    assert json.loads(record_raw) == row
    history[record_name] = record_raw

# All accepted pairs and their dependency/receipt bindings are validated first.
OUT.mkdir(parents=True)
history_root = OUT / "accepted_artifact_history" / SOURCE_RUN
history["TARGET_GATE_REPORT.json"] = report_raw
history["prior_manifest.json"] = prior_raw
for module, source_name, source, object_name, obj in validated:
    for name, data in ((source_name, source), (object_name, obj)):
        target = OUT / relative(name)
        assert not target.exists()
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        assert sha(target.read_bytes()) == sha(data)
for name, data in history.items():
    target = history_root / relative(name)
    assert not target.exists()
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    assert sha(target.read_bytes()) == sha(data)
transport_history_root = OUT / "transport_artifact_history" / TRANSPORT_RUN
transport_history_root.mkdir(parents=True)
for name, data in (("TARGET_GATE_REPORT.json", transport_report_raw),
                   ("prior_manifest.json", transport_manifest_raw)):
    target = transport_history_root / name
    assert not target.exists()
    target.write_bytes(data)
    assert sha(target.read_bytes()) == sha(data)
receipt = {
    "schema": "p196.exact_accepted_artifact_intake.v1",
    "passed": True,
    "artifact_id": ARTIFACT, "artifact_bytes": ARTIFACT_BYTES,
    "artifact_sha256": ARTIFACT_SHA256,
    "transport_source_commit": TRANSPORT_COMMIT, "transport_run_id": TRANSPORT_RUN,
    "transport_gate_report_sha256": TRANSPORT_REPORT_SHA256,
    "transport_manifest_sha256": TRANSPORT_MANIFEST_SHA256,
    "acceptance_origin": "original e06 native receipts; successful encoding run236 is a byte-identical carrier",
    "prior_source_commit": SOURCE_COMMIT, "prior_run_id": SOURCE_RUN,
    "prior_gate_report_sha256": REPORT_SHA256,
    "prior_manifest_sha256": PRIOR_MANIFEST_SHA256,
    "current_manifest_sha256": sha(CONFIG_RAW),
    "intake_helper_sha256": sha(Path(__file__).read_bytes()),
    "copied": [{"module": module, "source_sha256": sha(src), "object_sha256": sha(obj),
                "source_bytes": len(src), "object_bytes": len(obj)}
               for module, _, src, _, obj in validated],
    "selected_only_actual_passed_targets": True,
    "unaccepted_objects_copied": False,
    "failed_sources_retained_outside_imports": failed,
    "unattempted_prior_targets": [m for m in prior_manifest["pending_modules"] if m not in report["targets"]],
    "baseline_pairs_unchanged": len(baseline),
    "recompiled_or_replayed": [],
    "history": [{"path": name, "sha256": sha(data), "bytes": len(data)}
                for name, data in sorted(history.items())],
    "zip_members_read_bytes": read_total,
    "native_queries": 0,
}
(OUT / "ARTIFACT_INTAKE.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"passed": True, "intake_helper_sha256": receipt["intake_helper_sha256"],
                 "accepted_pairs_copied": len(validated), "baseline_pairs": len(baseline),
                 "artifact_sha256": ARTIFACT_SHA256, "report_sha256": REPORT_SHA256,
                 "recompiled_or_replayed": []}, sort_keys=True), flush=True)
