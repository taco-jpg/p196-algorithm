"""Recover twelve accepted imports from two exact successful artifacts.

The encoding236 artifact carries nine original e06 native acceptances, the
accepted source-nine physical leaf and its Boolean encoding. The exact-neighbor
e897 artifact supplies restored3e with its mandatory exact-restoration postcheck.
Its accepted9e5 theorem is retained as a sibling outside the selected imports. Every acceptance is validated before import writes.
No compiler, checker, solver, model producer or cache restore runs here.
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
ENCODING_MODULE = "P196.UniformCapGluing.RightLowNineEncoding"
ENCODING_SOURCE_SHA256 = "784cc4401f7afde3ca76dda6073bd98679c0e9d95106f0dbef550688590fcacc"
ENCODING_OBJECT_SHA256 = "c37405f4b464de11b1e3f1a0975a1a6cf59e65dd8b13360609802ef34a0dc3af"
EXACT_ARTIFACT = 17783626356
EXACT_ARTIFACT_BYTES = 17029398
EXACT_ARTIFACT_SHA256 = "90f54a7a642e6662e3dc37239e7f6d7f2cea1ffaf5944dc9c5c5f2bae7af7caf"
EXACT_COMMIT = "e89786e1e969171260dab4dce83d1972cb9492e3"
EXACT_RUN = "51622752857"
EXACT_MANIFEST_SHA256 = "5564ae812bc8c90eed19f6c8a94c7bf31b4c76f60a5bda8f517903d12d3fd891"
EXACT_REPORT_SHA256 = "51520f6437c209b37780aa910934438007c2ed465e0aee28409140c89a12f7eb"
EXACT_POSTCHECK_HELPER_SHA256 = "c726ee0a270e39c65a4b1ebc4758a135ff6f27afc3ac1ec2974b8f510135c351"
EXACT_PAIRS = [
    ("P196.UniformCapGluing.RightAlignedParity",
     "3e5c3dcc391040b5b60ed8ea8269307264fc66d2c7254fc066dd013b934c66a3",
     "e9e598c6bad5ed7683b5069f72c80ab5f343877f0b5a81e9521e014919562332"),
    ("P196.UniformCapGluing.RightLowNineExact",
     "9e5f07a2f131eff5a83174ca8b7e13963fe6991ad84d7f5f6a8ca23d21dbb217",
     "3b59a41eab0762f9ab490e2db8e66d95d91a29b6c1972efad1060d6fb2a9717a")]
EXACT_MODULES = [row[0] for row in EXACT_PAIRS]
EXACT_IMPORTED_MODULES = [EXACT_MODULES[0]]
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
assert low_entry["carrier_artifact_id"] == ARTIFACT
assert low_entry["read_from_embedded_acceptance_history"] is True
exact_entry = CONFIG["accepted_exact_artifact_intake"]
assert exact_entry["artifact_id"] == EXACT_ARTIFACT
assert exact_entry["artifact_bytes"] == EXACT_ARTIFACT_BYTES
assert exact_entry["artifact_sha256"] == EXACT_ARTIFACT_SHA256
assert exact_entry["source_commit"] == EXACT_COMMIT
assert str(exact_entry["run_id"]) == EXACT_RUN
assert exact_entry["manifest_sha256"] == EXACT_MANIFEST_SHA256
assert exact_entry["report_sha256"] == EXACT_REPORT_SHA256
assert exact_entry["postcheck_helper_sha256"] == EXACT_POSTCHECK_HELPER_SHA256
assert exact_entry["modules"] == EXACT_IMPORTED_MODULES
assert exact_entry["receipt_modules"] == EXACT_MODULES
exact_manifest_raw = bounded_file(ROOT / relative(exact_entry["manifest_path"]), 8 * 1024**2)
exact_report_expected = bounded_file(ROOT / relative(exact_entry["report_path"]), 256 * 1024)
assert sha(exact_manifest_raw) == EXACT_MANIFEST_SHA256
assert sha(exact_report_expected) == EXACT_REPORT_SHA256
exact_manifest = json.loads(exact_manifest_raw)
assert exact_manifest["runner_sha256"] == RUNNER_SHA256
assert exact_manifest["resource_limits"] == CONFIG["resource_limits"]
assert exact_manifest["pending_modules"] == EXACT_MODULES and len(exact_manifest["modules"]) == 101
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
assert len(selected) == len(set(selected)) == 9
assert selected == [m for m in prior_manifest["pending_modules"] if m in set(selected)]
accepted = {m for m, row in report["targets"].items() if row.get("passed") is True}
assert len(accepted) == 15 and set(selected) <= accepted
assert set(CONFIG["modules"]) - set(CONFIG["pending_modules"]) == baseline | set(selected) | {LOW_MODULE, ENCODING_MODULE} | set(EXACT_IMPORTED_MODULES)
assert len(CONFIG["modules"]) == 109 and len(CONFIG["pending_modules"]) == 3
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

# Validate the original e7 acceptance retained in the encoding carrier.
# LOW_ARTIFACT records original provenance only; it is not downloaded here.
low_archive = archive
low_prefix = evidence_prefix + "accepted_leaf_artifact_history/" + LOW_RUN + "/"
low_raw = read_member(low_prefix + "TARGET_GATE_REPORT.json", 256 * 1024, low_archive)
assert read_member(low_prefix + "prior_manifest.json", 8 * 1024**2, low_archive) == low_manifest_raw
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
source = read_member(evidence_prefix + source_name, 1024**2, archive)
obj = read_member(evidence_prefix + object_name, 8 * 1024**2, archive)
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

# Validate the currently accepted784 encoding using its actual236 native record.
current = CONFIG["modules"][ENCODING_MODULE]
previous = transport_manifest["modules"][ENCODING_MODULE]
row = transport_report["targets"][ENCODING_MODULE]
assert current["status"] == "previously_verified"
assert ENCODING_MODULE not in CONFIG["pending_modules"] and ENCODING_MODULE not in added
assert row["passed"] is True and row["source_unchanged"] is True
assert row["module"] == ENCODING_MODULE and row["source_commit"] == TRANSPORT_COMMIT
assert str(row["run_id"]) == TRANSPORT_RUN
assert row["source_sha256"] == current["source_sha256"] == previous["source_sha256"] == ENCODING_SOURCE_SHA256
assert current["imports"] == previous["imports"]
assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"] == current["olean_sha256"] == ENCODING_OBJECT_SHA256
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
    assert dependency in baseline | set(selected) | {LOW_MODULE}
    assert pins["source_sha256"] == dep["source_sha256"]
    assert pins["olean_sha256"] == dep["olean_sha256"]

rel = ENCODING_MODULE.replace(".", "/")
source_name = "overlay/" + rel + ".lean"
object_name = "overlay/" + rel + ".olean"
assert source_name not in CONFIG["archive_files"] and object_name not in CONFIG["archive_files"]
source = read_member(evidence_prefix + source_name, 1024**2, archive)
obj = read_member(evidence_prefix + object_name, 8 * 1024**2, archive)
assert sha(source) == ENCODING_SOURCE_SHA256 and sha(obj) == ENCODING_OBJECT_SHA256
encoding_history = {"TARGET_GATE_REPORT.json": transport_report_raw, "prior_manifest.json": transport_manifest_raw}
compile_log = None
for step in row["steps"]:
    relative(step["log"])
    assert step["log"].startswith("verification/")
    log = read_member(evidence_prefix + step["log"], 128 * 1024, archive)
    assert sha(log) == step["log_sha256"]
    encoding_history[step["log"]] = log
    if step["step"] == "compile":
        compile_log = log.decode("utf-8")
axioms = {name: [x.strip() for x in values.split(",") if x.strip()]
          for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_log)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", compile_log):
    axioms[name] = []
assert axioms == row["axioms"]
record_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
record_raw = read_member(evidence_prefix + record_name, 256 * 1024, archive)
assert json.loads(record_raw) == row
encoding_history[record_name] = record_raw
validated.append((ENCODING_MODULE, source_name, source, object_name, obj))
assert len(validated) == len({module for module, *_ in validated}) == 11

# Validate the separate actual exact-neighbor gate and mandatory postcheck.
exact_archive = zipfile.ZipFile(io.BytesIO(download_artifact(
    EXACT_ARTIFACT, EXACT_ARTIFACT_BYTES, EXACT_ARTIFACT_SHA256)))
exact_names = exact_archive.namelist()
assert len(names) + len(exact_names) <= 4096
assert len(set(exact_names)) == len(exact_names)
for name in exact_names:
    relative(name.rstrip("/"))
exact_matches = [name for name in exact_names
                 if name.endswith("aaec-spatial-target-evidence/TARGET_GATE_REPORT.json")]
assert len(exact_matches) == 1
exact_report_name = exact_matches[0]
exact_prefix = exact_report_name[:-len("TARGET_GATE_REPORT.json")]
exact_raw = read_member(exact_report_name, 256 * 1024, exact_archive)
assert exact_raw == exact_report_expected
exact_report = json.loads(exact_raw)
assert exact_report["schema"] == "p196.standalone_target_gate.v1"
assert exact_report["status"] == "passed" and exact_report["errors"] == []
assert exact_report["source_commit"] == EXACT_COMMIT and str(exact_report["run_id"]) == EXACT_RUN
assert exact_report["input_manifest_sha256"] == EXACT_MANIFEST_SHA256
assert exact_report["runner_sha256"] == RUNNER_SHA256
assert exact_report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
assert exact_report["compiler_binary_sha256"] == CONFIG["expected_compiler_binary_sha256"]
assert exact_report["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
assert exact_report["official_checker_commit"] == CONFIG["official_checker_commit"]
assert exact_report["toolchain"] == CONFIG["toolchain"]
assert exact_report["dependency_rebuilds"] == 1
assert exact_report["protected_baseline_dependency_rebuilds"] == 0
assert exact_report["invented_lake_traces"] == 0
assert exact_report["canonical_whole_closure_gate"] is False
assert exact_report["previous_dependencies_unchanged"] is True
assert exact_report["validated_previous_dependency_objects"] == 99
assert exact_report["validated_pending_targets"] == 2
assert exact_report["requested_modules"] == EXACT_MODULES
assert set(exact_report["targets"]) == set(EXACT_MODULES)
assert exact_report["fresh_target_compiles"] == exact_report["fresh_target_official_replays"] == 2
assert exact_report["target_endpoints_audited"] == 5
assert exact_report["P196_decided"] is False
for dependency, previous in exact_manifest["modules"].items():
    if dependency in EXACT_MODULES:
        continue
    assert dependency in baseline | set(selected)
    current = CONFIG["modules"][dependency]
    assert previous["status"] == current["status"] == "previously_verified"
    for field in ("source_sha256", "olean_sha256", "imports"):
        assert previous[field] == current[field], (dependency, field, "exact-neighbor dependency changed")
post_raw = read_member(exact_prefix + "EXACT_RESTORATION_POSTCHECK.json", 128 * 1024, exact_archive)
post = json.loads(post_raw)
assert post["schema"] == "p196.low9_exact.restoration_postcheck.v1" and post["status"] == "passed"
assert post["helper_sha256"] == exact_manifest["exact_restoration_postcheck_sha256"] == EXACT_POSTCHECK_HELPER_SHA256
assert post["input_manifest_sha256"] == EXACT_MANIFEST_SHA256
assert post["gate_report_sha256"] == EXACT_REPORT_SHA256
assert post["source_commit"] == EXACT_COMMIT and str(post["run_id"]) == EXACT_RUN
assert post["prior_receipt_sha256"] == "fa831d26cc54357bebadff5fdb3ea2e64ae954ef6f447802a087fa30df23a583"
assert post["exact_old_object_required_and_matched"] == EXACT_PAIRS[0][2]
assert post["old_dependency_pairs_compared"] == 98
assert post["restoration_is_not_new_mathematics"] is True
assert post["new_leaf_acceptance_requires_this_pass"] is True
assert post["compiler_or_checker_calls"] == post["native_queries"] == 0
assert post["accepted"] == [
    {"module": module, "source_sha256": source_sha, "object_sha256": object_sha,
     "axioms": exact_report["targets"][module]["axioms"]}
    for module, source_sha, object_sha in EXACT_PAIRS]
restored_row = exact_report["targets"][EXACT_MODULES[0]]
assert restored_row["recovery_of_previously_verified_object"] is True
assert restored_row["prior_accepted_object_sha256"] == EXACT_PAIRS[0][2]
assert restored_row["recovered_object_matches_prior"] is True
assert restored_row["object_provenance"] == "fresh_recovery_compile_exact_prior_bytes"
exact_history = {"TARGET_GATE_REPORT.json": exact_raw, "prior_manifest.json": exact_manifest_raw,
                 "EXACT_RESTORATION_POSTCHECK.json": post_raw}
for module, source_sha, object_sha in EXACT_PAIRS:
    previous = exact_manifest["modules"][module]
    current = CONFIG["modules"].get(module)
    if module in EXACT_IMPORTED_MODULES:
        assert current is not None and current["status"] == "previously_verified"
        assert current["source_sha256"] == previous["source_sha256"] == source_sha
        assert current["imports"] == previous["imports"]
        assert current["expected_endpoints"] == previous["expected_endpoints"]
        assert current["olean_sha256"] == object_sha
    else:
        assert module == EXACT_MODULES[1] and current is None
    row = exact_report["targets"][module]
    assert module not in CONFIG["pending_modules"] and module not in added
    assert row["passed"] is True and row["source_unchanged"] is True
    assert row["module"] == module and row["source_commit"] == EXACT_COMMIT
    assert str(row["run_id"]) == EXACT_RUN
    assert row["source_sha256"] == previous["source_sha256"] == source_sha
    assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"] == object_sha
    assert row["official_checker_commit"] == CONFIG["official_checker_commit"]
    assert row["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
    assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
    assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
    assert set(row["axioms"]) == set(previous["expected_endpoints"])
    assert all(set(v) <= ALLOWED_AXIOMS for v in row["axioms"].values())
    direct = {m for m in previous["imports"] if m.startswith("P196.") or m == "InteriorEncodingReflection"}
    assert set(row["dependency_source_object_hashes"]) == direct
    for dependency, pins in row["dependency_source_object_hashes"].items():
        dep = CONFIG["modules"][dependency]
        assert dependency in baseline | set(selected) | {LOW_MODULE, ENCODING_MODULE} | set(EXACT_MODULES)
        assert pins["source_sha256"] == dep["source_sha256"]
        assert pins["olean_sha256"] == dep["olean_sha256"]
    
    rel = module.replace(".", "/")
    source_name = "overlay/" + rel + ".lean"
    object_name = "overlay/" + rel + ".olean"
    assert source_name not in CONFIG["archive_files"] and object_name not in CONFIG["archive_files"]
    source = read_member(exact_prefix + source_name, 1024**2, exact_archive)
    obj = read_member(exact_prefix + object_name, 8 * 1024**2, exact_archive)
    assert sha(source) == source_sha and sha(obj) == object_sha
    compile_log = None
    for step in row["steps"]:
        relative(step["log"])
        assert step["log"].startswith("verification/")
        log = read_member(exact_prefix + step["log"], 128 * 1024, exact_archive)
        assert sha(log) == step["log_sha256"]
        exact_history[step["log"]] = log
        if step["step"] == "compile":
            compile_log = log.decode("utf-8")
    axioms = {name: [x.strip() for x in values.split(",") if x.strip()]
              for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_log)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", compile_log):
        axioms[name] = []
    assert axioms == row["axioms"]
    record_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
    record_raw = read_member(exact_prefix + record_name, 256 * 1024, exact_archive)
    assert json.loads(record_raw) == row
    exact_history[record_name] = record_raw
    if module in EXACT_IMPORTED_MODULES:
        validated.append((module, source_name, source, object_name, obj))
    else:
        exact_history["accepted_sibling_sources/" + rel + ".lean"] = source
        exact_history["accepted_sibling_objects/" + rel + ".olean"] = obj
assert len(validated) == len({module for module, *_ in validated}) == 12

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
for run, category, records in (
        (TRANSPORT_RUN, "accepted_encoding_artifact_history", encoding_history),
        (EXACT_RUN, "accepted_exact_artifact_history", exact_history)):
    root = OUT / category / run
    for name, data in records.items():
        target = root / relative(name)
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
    "acceptance_origin": "nine original e06 acceptances plus e7/784 in236; restored3e and new9e5 in exact e897 artifact",
    "accepted_low9_artifact": {"artifact_id": LOW_ARTIFACT,
        "artifact_bytes": LOW_ARTIFACT_BYTES, "artifact_sha256": LOW_ARTIFACT_SHA256,
        "source_commit": LOW_COMMIT, "run_id": LOW_RUN,
        "manifest_sha256": LOW_MANIFEST_SHA256, "report_sha256": LOW_REPORT_SHA256,
        "source_sha256": LOW_SOURCE_SHA256, "object_sha256": LOW_OBJECT_SHA256},
    "low9_history": [{"path": name, "sha256": sha(data), "bytes": len(data)}
                    for name, data in sorted(low_history.items())],
    "accepted_encoding_artifact": {
        "module": ENCODING_MODULE, "source_sha256": ENCODING_SOURCE_SHA256,
        "object_sha256": ENCODING_OBJECT_SHA256, "artifact_id": ARTIFACT,
        "source_commit": TRANSPORT_COMMIT, "run_id": TRANSPORT_RUN,
        "manifest_sha256": TRANSPORT_MANIFEST_SHA256, "report_sha256": TRANSPORT_REPORT_SHA256},
    "accepted_exact_artifact": {
        "artifact_id": EXACT_ARTIFACT, "artifact_bytes": EXACT_ARTIFACT_BYTES,
        "artifact_sha256": EXACT_ARTIFACT_SHA256, "source_commit": EXACT_COMMIT,
        "run_id": EXACT_RUN, "manifest_sha256": EXACT_MANIFEST_SHA256,
        "report_sha256": EXACT_REPORT_SHA256, "postcheck_sha256": sha(post_raw),
        "postcheck_helper_sha256": EXACT_POSTCHECK_HELPER_SHA256,
        "modules": EXACT_MODULES, "imported_modules": EXACT_IMPORTED_MODULES,
        "retained_accepted_siblings": [EXACT_MODULES[1]]},
    "embedded_low9_acceptance_carrier": ARTIFACT,
    "encoding_history": [{"path": name, "sha256": sha(data), "bytes": len(data)}
                         for name, data in sorted(encoding_history.items())],
    "exact_history": [{"path": name, "sha256": sha(data), "bytes": len(data)}
                      for name, data in sorted(exact_history.items())],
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
