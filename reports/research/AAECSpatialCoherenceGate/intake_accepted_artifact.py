"""Recover nine e06 dependencies plus the actually accepted low9 leaf.

The first exact ZIP is the successful 3c carrier, whose retained e06 receipts
supply nine accepted source/object pairs. The second exact ZIP is the accepted
low9 run. Both complete reports, native receipts, logs and dependency bindings
are checked before any import is written. No proof, solver or cache runs here.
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
ARTIFACT = 17771988654
ARTIFACT_BYTES = 17938636
ARTIFACT_SHA256 = "a285a61c7446763ab5cfacd21c122e0ba0962902a5540e41cb99eb241c01ab31"
TRANSPORT_COMMIT = "3c089d31700e118f1e6c9b4f82f3ee6e275de054"
TRANSPORT_RUN = "51597004204"
TRANSPORT_MANIFEST_SHA256 = "b391534a58c7195a85bd522366987e3c26304d622caea18f2a18b1fc3ed31ad6"
TRANSPORT_REPORT_SHA256 = "75454da59dc0fa8feb47c06541f19e3b682f1ba7c84da40a9e4e62a91de15e8c"
SOURCE_COMMIT = "e06acdfab9cdc9747b4a41d029d3d3e91381815d"
SOURCE_RUN = "51589680662"
PRIOR_MANIFEST_SHA256 = "82ad5bcbd1ea591e4e4d270014813411fd0f990e4f342c7b4aa07f16efa43f24"
REPORT_SHA256 = "cf8d6c8650baf2508f6a7164fcb53331e2c1d4608fe133a78973b3d18c243ee9"
RUNNER_SHA256 = "3388edab40c48066a9aaee1d857f3cd9343e664b2896ad8cb2089268a24724f9"
LOW_ARTIFACT = 17779675459
LOW_ARTIFACT_BYTES = 16714318
LOW_ARTIFACT_SHA256 = "4d3ccedbe1deae1f4ed4b5106c0ba451c4fd8bc7969896cc30917f6533aac880"
LOW_COMMIT = "1f79ec8347b34e036089d829122db4ec768da1d9"
LOW_RUN = "51612924835"
LOW_MANIFEST_SHA256 = "ae7be45cc34ee03da9c7464c06c2a0e9eb73fbc8b76cc8ae60336b60a9b3400f"
LOW_REPORT_SHA256 = "dfabf1bba170c78f9e48adf6450895f666544ff045578ea520c6a2fc334eb235"
LOW_MODULE = "P196.UniformCapGluing.RightLowNineCells"
LOW_SOURCE_SHA256 = "e7acc9ce2c4876022c7cee2aa27e9f3b8f32e44d93102e516f4510279d80e15c"
LOW_OBJECT_SHA256 = "1e1f9d146c269dd6a6795d4f1fab7013ac8327adbaa9ddf2301d0f2360c126b9"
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
low_entry = CONFIG["accepted_low9_artifact_intake"]
assert low_entry["artifact_id"] == LOW_ARTIFACT
assert low_entry["artifact_bytes"] == LOW_ARTIFACT_BYTES
assert low_entry["artifact_sha256"] == LOW_ARTIFACT_SHA256
assert low_entry["source_commit"] == LOW_COMMIT
assert str(low_entry["run_id"]) == LOW_RUN
assert low_entry["manifest_sha256"] == LOW_MANIFEST_SHA256
assert low_entry["report_sha256"] == LOW_REPORT_SHA256
assert low_entry["module"] == LOW_MODULE
assert low_entry["source_sha256"] == LOW_SOURCE_SHA256
assert low_entry["object_sha256"] == LOW_OBJECT_SHA256
low_manifest_raw = bounded_file(ROOT / relative(low_entry["manifest_path"]), 8 * 1024**2)
low_report_expected = bounded_file(ROOT / relative(low_entry["report_path"]), 256 * 1024)
assert sha(low_manifest_raw) == LOW_MANIFEST_SHA256
assert sha(low_report_expected) == LOW_REPORT_SHA256
low_manifest = json.loads(low_manifest_raw)
assert low_manifest["runner_sha256"] == RUNNER_SHA256
assert low_manifest["resource_limits"] == CONFIG["resource_limits"]
assert low_manifest["pending_modules"] == [LOW_MODULE] and len(low_manifest["modules"]) == 100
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

def download_artifact(artifact_id, expected_bytes, expected_sha256):
    token = os.environ["GITHUB_TOKEN"]
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(artifact_id) + "/zip",
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-exact-artifact-readback"})
    opener = urllib.request.build_opener(NoRedirect())
    redirect = None
    try:
        with opener.open(request, timeout=30) as response:
            data = bounded_response(response, expected_bytes)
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
                data = bounded_response(response, expected_bytes)
        except Exception as error:
            raise RuntimeError("artifact storage transport failed: " + type(error).__name__) from None
    assert sha(data) == expected_sha256, "artifact digest mismatch"
    return data


archive = zipfile.ZipFile(io.BytesIO(download_artifact(ARTIFACT, ARTIFACT_BYTES, ARTIFACT_SHA256)))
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

def read_member(name, limit, selected_archive=None):
    global read_total
    relative(name)
    selected_archive = archive if selected_archive is None else selected_archive
    item = selected_archive.getinfo(name)
    assert not item.is_dir() and 0 <= item.file_size <= limit
    assert ((item.external_attr >> 16) & 0o170000) in (0, 0o100000)
    assert read_total + item.file_size <= MAX_READ_TOTAL
    with selected_archive.open(item) as stream:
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
assert transport_report["validated_previous_dependency_objects"] == 109
assert transport_report["validated_pending_targets"] == 2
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
assert len(selected) == len(set(selected)) == 9
assert selected == [m for m in prior_manifest["pending_modules"] if m in set(selected)]
accepted = {m for m, row in report["targets"].items() if row.get("passed") is True}
assert len(accepted) == 15 and set(selected) <= accepted
assert set(CONFIG["modules"]) - set(CONFIG["pending_modules"]) == baseline | set(selected) | {LOW_MODULE}
assert len(CONFIG["modules"]) == 105 and len(CONFIG["pending_modules"]) == 1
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

# Validate the accepted low9 leaf before writing any of the ten import pairs.
low_archive = zipfile.ZipFile(io.BytesIO(download_artifact(
    LOW_ARTIFACT, LOW_ARTIFACT_BYTES, LOW_ARTIFACT_SHA256)))
low_names = low_archive.namelist()
assert len(names) + len(low_names) <= 4096
assert len(set(low_names)) == len(low_names)
for name in low_names:
    relative(name.rstrip("/"))
low_matches = [name for name in low_names
               if name.endswith("aaec-spatial-target-evidence/TARGET_GATE_REPORT.json")]
assert len(low_matches) == 1
low_report_name = low_matches[0]
low_prefix = low_report_name[:-len("TARGET_GATE_REPORT.json")]
low_raw = read_member(low_report_name, 256 * 1024, low_archive)
assert low_raw == low_report_expected
low_report = json.loads(low_raw)
assert low_report["schema"] == "p196.standalone_target_gate.v1"
assert low_report["status"] == "passed"
assert low_report["source_commit"] == LOW_COMMIT and str(low_report["run_id"]) == LOW_RUN
assert low_report["input_manifest_sha256"] == LOW_MANIFEST_SHA256
assert low_report["runner_sha256"] == RUNNER_SHA256
assert low_report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
assert low_report["compiler_binary_sha256"] == CONFIG["expected_compiler_binary_sha256"]
assert low_report["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
assert low_report["official_checker_commit"] == CONFIG["official_checker_commit"]
assert low_report["toolchain"] == CONFIG["toolchain"]
assert low_report["dependency_rebuilds"] == low_report["protected_baseline_dependency_rebuilds"] == 0
assert low_report["invented_lake_traces"] == 0
assert low_report["canonical_whole_closure_gate"] is False
assert low_report["previous_dependencies_unchanged"] is True
assert low_report["validated_previous_dependency_objects"] == 99
assert low_report["validated_pending_targets"] == 1
assert low_report["requested_modules"] == [LOW_MODULE]
assert set(low_report["targets"]) == {LOW_MODULE}
for dependency, previous in low_manifest["modules"].items():
    if dependency == LOW_MODULE:
        continue
    assert dependency in baseline | set(selected)
    current = CONFIG["modules"][dependency]
    assert previous["status"] == current["status"] == "previously_verified"
    for field in ("source_sha256", "olean_sha256", "imports"):
        assert previous[field] == current[field], (dependency, field, "low9 dependency changed")

current = CONFIG["modules"][LOW_MODULE]
previous = low_manifest["modules"][LOW_MODULE]
row = low_report["targets"][LOW_MODULE]
assert current["status"] == "previously_verified"
assert LOW_MODULE not in CONFIG["pending_modules"] and LOW_MODULE not in added
assert row["passed"] is True and row["source_unchanged"] is True
assert row["module"] == LOW_MODULE and row["source_commit"] == LOW_COMMIT
assert str(row["run_id"]) == LOW_RUN
assert row["source_sha256"] == current["source_sha256"] == previous["source_sha256"] == LOW_SOURCE_SHA256
assert current["imports"] == previous["imports"]
assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"] == current["olean_sha256"] == LOW_OBJECT_SHA256
assert row["official_checker_commit"] == CONFIG["official_checker_commit"]
assert row["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
assert set(row["axioms"]) == set(current["expected_endpoints"]) == set(previous["expected_endpoints"])
assert all(set(v) <= ALLOWED_AXIOMS for v in row["axioms"].values())
direct = {m for m in current["imports"] if m.startswith("P196.") or m == "InteriorEncodingReflection"}
assert set(row["dependency_source_object_hashes"]) == direct
for dependency, pins in row["dependency_source_object_hashes"].items():
    dep = CONFIG["modules"][dependency]
    assert dependency in baseline | set(selected)
    assert pins["source_sha256"] == dep["source_sha256"]
    assert pins["olean_sha256"] == dep["olean_sha256"]

rel = LOW_MODULE.replace(".", "/")
source_name = "overlay/" + rel + ".lean"
object_name = "overlay/" + rel + ".olean"
assert source_name not in CONFIG["archive_files"] and object_name not in CONFIG["archive_files"]
source = read_member(low_prefix + source_name, 1024**2, low_archive)
obj = read_member(low_prefix + object_name, 8 * 1024**2, low_archive)
assert sha(source) == LOW_SOURCE_SHA256 and sha(obj) == LOW_OBJECT_SHA256
low_history = {"TARGET_GATE_REPORT.json": low_raw, "prior_manifest.json": low_manifest_raw}
compile_log = None
for step in row["steps"]:
    relative(step["log"])
    assert step["log"].startswith("verification/")
    log = read_member(low_prefix + step["log"], 128 * 1024, low_archive)
    assert sha(log) == step["log_sha256"]
    low_history[step["log"]] = log
    if step["step"] == "compile":
        compile_log = log.decode("utf-8")
axioms = {name: [x.strip() for x in values.split(",") if x.strip()]
          for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_log)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", compile_log):
    axioms[name] = []
assert axioms == row["axioms"]
record_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
record_raw = read_member(low_prefix + record_name, 256 * 1024, low_archive)
assert json.loads(record_raw) == row
low_history[record_name] = record_raw
validated.append((LOW_MODULE, source_name, source, object_name, obj))
assert len(validated) == len({module for module, *_ in validated}) == 10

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
low_history_root = OUT / "accepted_leaf_artifact_history" / LOW_RUN
for name, data in low_history.items():
    target = low_history_root / relative(name)
    assert not target.exists()
    target.parent.mkdir(parents=True, exist_ok=True)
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
    "acceptance_origin": "nine original e06 native receipts carried by 3c; one actual low9 native receipt from1f79",
    "accepted_low9_artifact": {"artifact_id": LOW_ARTIFACT,
        "artifact_bytes": LOW_ARTIFACT_BYTES, "artifact_sha256": LOW_ARTIFACT_SHA256,
        "source_commit": LOW_COMMIT, "run_id": LOW_RUN,
        "manifest_sha256": LOW_MANIFEST_SHA256, "report_sha256": LOW_REPORT_SHA256,
        "source_sha256": LOW_SOURCE_SHA256, "object_sha256": LOW_OBJECT_SHA256},
    "low9_history": [{"path": name, "sha256": sha(data), "bytes": len(data)}
                    for name, data in sorted(low_history.items())],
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
