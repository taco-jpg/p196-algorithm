"""Validate accepted low-nine evidence for a standalone clause-data packet.

This reads one pinned Actions artifact, rehashes the complete 105-module
source/object closure, and verifies both retained native acceptance records.
It invokes no compiler, checker, solver, cache, model producer, or subprocess.
Only the two selected objects and their native evidence are retained.
"""
from pathlib import Path, PurePosixPath
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import os
import re
import resource
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
resource.setrlimit(resource.RLIMIT_FSIZE, (32 * 1024**2, 32 * 1024**2))
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
sys.dont_write_bytecode = True
parser = argparse.ArgumentParser()
parser.add_argument("--input-root", type=Path, required=True)
parser.add_argument("--output", type=Path, required=True)
args = parser.parse_args()
INPUT = args.input_root.resolve()
OUT = args.output.resolve()
assert INPUT.is_dir() and not OUT.exists(), "A fresh proof output is required"
assert INPUT != OUT and INPUT not in OUT.parents and OUT not in INPUT.parents
REPO = "taco-jpg/p196-algorithm"
ARTIFACT = 17779459166
ARTIFACT_BYTES = 17631321
ARTIFACT_SHA256 = "b9f6ff5118f026bcf56976dfcafb93f5d119ec92d4e206dc2d0d743bf52f42a2"
RUNNER_SHA256 = "3388edab40c48066a9aaee1d857f3cd9343e664b2896ad8cb2089268a24724f9"
COMPILER_SHA256 = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CANONICAL_SOURCE_SHA256 = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
CANONICAL_SOURCE_GIT_BLOB = "e5be91155c1263d12742047dee17bfc1a831b411"
MAX_READ_TOTAL = 48 * 1024**2
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STANDARD_IMPORTS = {"Init", "Std", "Lean.Elab.Tactic.Omega"}
PROOF_LIMITS = {
    "one_cpu": True, "lean_threads": 1, "address_space_bytes": 8589934592,
    "cpu_seconds_per_command": 1200, "wall_seconds_per_command": 1200}
PHYSICAL = {
    "module": "P196.UniformCapGluing.RightLowNineCells",
    "source_sha256": "e7acc9ce2c4876022c7cee2aa27e9f3b8f32e44d93102e516f4510279d80e15c",
    "object_sha256": "1e1f9d146c269dd6a6795d4f1fab7013ac8327adbaa9ddf2301d0f2360c126b9",
    "source_git_blob": "516dff95f7d3c9a2ebd74481fa6035c12a5e7814",
    "source_commit": "1f79ec8347b34e036089d829122db4ec768da1d9",
    "run_id": "51612924835",
    "manifest_sha256": "ae7be45cc34ee03da9c7464c06c2a0e9eb73fbc8b76cc8ae60336b60a9b3400f",
    "manifest_git_blob": "dfa0682850e14d7585a01ae459aa0c4af02eaf02",
    "report_sha256": "dfabf1bba170c78f9e48adf6450895f666544ff045578ea520c6a2fc334eb235",
    "report_git_blob": "045b3110ac609a9dd062d6c77140a917c12cd60f",
    "ready": 99, "endpoints": 2}
ENCODING = {
    "module": "P196.UniformCapGluing.RightLowNineEncoding",
    "source_sha256": "784cc4401f7afde3ca76dda6073bd98679c0e9d95106f0dbef550688590fcacc",
    "object_sha256": "c37405f4b464de11b1e3f1a0975a1a6cf59e65dd8b13360609802ef34a0dc3af",
    "source_git_blob": "152e8aa3653226b94e7622f0ef04884fbf4f6240",
    "source_commit": "236195b41f1b2351d35ef598453ebdaae42176bc",
    "run_id": "51614368670",
    "manifest_sha256": "ed0c8c7463c2a0836d998110098b424fba9dc938ad7cfa825172b6183d2a1709",
    "manifest_git_blob": "08749e19109448106ceb3d28abe059b04a74db6d",
    "report_sha256": "023bc6f973b95e96098c62181204778f94cbf3a5bbcc6b7470f5d5e1a51f1bbc",
    "report_git_blob": "97edda65d9aecb71f4567b4943d47a96e6d9364d",
    "ready": 104, "endpoints": 5}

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


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")

input_bytes = {}
for label, pins in (("encoding", ENCODING), ("physical", PHYSICAL)):
    for kind, limit in (("manifest", 1024**2), ("report", 256 * 1024)):
        name = label + "_" + kind + ".json"
        raw = bounded_file(INPUT / name, limit)
        assert sha(raw) == pins[kind + "_sha256"], name
        input_bytes[name] = raw
canonical = bounded_file(INPUT / "lean_source.py", 16 * 1024)
assert sha(canonical) == CANONICAL_SOURCE_SHA256
assert hashlib.sha1(b"blob " + str(len(canonical)).encode() + b"\0" + canonical).hexdigest() == CANONICAL_SOURCE_GIT_BLOB
input_bytes["lean_source.py"] = canonical
module_spec = importlib.util.spec_from_file_location("p196_pinned_lean_source", INPUT / "lean_source.py")
canonical_rules = importlib.util.module_from_spec(module_spec)
module_spec.loader.exec_module(canonical_rules)
manifest = json.loads(input_bytes["encoding_manifest.json"])
physical_manifest = json.loads(input_bytes["physical_manifest.json"])
report = json.loads(input_bytes["encoding_report.json"])
physical_report = json.loads(input_bytes["physical_report.json"])

def validate_report(current_manifest, current_report, pins):
    module = pins["module"]
    assert current_manifest["scope"] == "standalone_pending_target_gate"
    assert current_manifest["canonical_verifier_changed"] is False
    assert current_manifest["invented_lake_traces"] == 0
    assert current_manifest["resource_limits"] == PROOF_LIMITS
    assert current_manifest["pending_modules"] == [module]
    assert len(current_manifest["modules"]) == pins["ready"] + 1
    assert current_manifest["runner_sha256"] == RUNNER_SHA256
    assert current_manifest["expected_compiler_binary_sha256"] == COMPILER_SHA256
    assert current_manifest["expected_checker_binary_sha256"] == CHECKER_SHA256
    assert current_manifest["official_checker_commit"] == CHECKER_COMMIT
    assert current_manifest["toolchain"] == "leanprover/lean4:v4.19.0"
    assert current_manifest["protected_git_blobs"]["tools/lean_source.py"] == CANONICAL_SOURCE_GIT_BLOB
    assert current_report["schema"] == "p196.standalone_target_gate.v1"
    assert current_report["status"] == "passed" and current_report["errors"] == []
    assert current_report["source_commit"] == pins["source_commit"]
    assert str(current_report["run_id"]) == pins["run_id"]
    assert current_report["input_manifest_sha256"] == pins["manifest_sha256"]
    assert current_report["runner_sha256"] == RUNNER_SHA256
    assert current_report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
    assert current_report["compiler_binary_sha256"] == COMPILER_SHA256
    assert current_report["official_checker_binary_sha256"] == CHECKER_SHA256
    assert current_report["official_checker_commit"] == CHECKER_COMMIT
    assert current_report["toolchain"] == "leanprover/lean4:v4.19.0"
    assert "version 4.19.0," in current_report["compiler_version"]
    assert current_report["dependency_rebuilds"] == current_report["protected_baseline_dependency_rebuilds"] == 0
    assert current_report["invented_lake_traces"] == 0
    assert current_report["canonical_whole_closure_gate"] is False
    assert current_report["previous_dependencies_unchanged"] is True
    assert current_report["P196_decided"] is False
    assert current_report["validated_previous_dependency_objects"] == pins["ready"]
    assert current_report["validated_pending_targets"] == 1
    assert current_report["requested_modules"] == [module]
    assert set(current_report["targets"]) == {module}
    assert current_report["fresh_target_compiles"] == current_report["fresh_target_official_replays"] == 1
    assert current_report["target_endpoints_audited"] == pins["endpoints"]
    spec = current_manifest["modules"][module]
    row = current_report["targets"][module]
    assert row["passed"] is True and row["source_unchanged"] is True
    assert row["module"] == module and row["source_commit"] == pins["source_commit"]
    assert str(row["run_id"]) == pins["run_id"]
    assert row["source_sha256"] == spec["source_sha256"] == pins["source_sha256"]
    assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"] == pins["object_sha256"]
    assert row["official_checker_commit"] == CHECKER_COMMIT
    assert row["official_checker_binary_sha256"] == CHECKER_SHA256
    assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
    assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
    assert set(row["axioms"]) == set(spec["expected_endpoints"])
    assert len(row["axioms"]) == pins["endpoints"]
    assert all(set(values) <= ALLOWED_AXIOMS for values in row["axioms"].values())
    direct = {name for name in spec["imports"] if name not in STANDARD_IMPORTS}
    assert set(row["dependency_source_object_hashes"]) == direct
    for dependency, identity in row["dependency_source_object_hashes"].items():
        dep = current_manifest["modules"][dependency]
        assert identity["source_sha256"] == dep["source_sha256"]
        assert identity["olean_sha256"] == dep["olean_sha256"]
    return row

encoding_row = validate_report(manifest, report, ENCODING)
physical_row = validate_report(physical_manifest, physical_report, PHYSICAL)
modules = manifest["modules"]
assert len(modules) == 105
assert len(manifest["protected_baseline_modules"]) == len(set(manifest["protected_baseline_modules"])) == 94
assert set(manifest["protected_baseline_modules"]) <= set(modules)
for module, prior in physical_manifest["modules"].items():
    current = modules[module]
    assert current["source_sha256"] == prior["source_sha256"]
    assert current["imports"] == prior["imports"]
    if module == PHYSICAL["module"]:
        assert current["status"] == "previously_verified"
        assert current["olean_sha256"] == PHYSICAL["object_sha256"]
    else:
        assert current["status"] == prior["status"] == "previously_verified"
        assert current["olean_sha256"] == prior["olean_sha256"]
seen, todo = set(), [ENCODING["module"]]
while todo:
    module = todo.pop()
    if module in seen:
        continue
    assert module in modules
    seen.add(module)
    for dependency in modules[module]["imports"]:
        if dependency not in STANDARD_IMPORTS:
            assert dependency in modules
            todo.append(dependency)
assert seen == set(modules), "The manifest must be the exact target closure"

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
assert len(matches) == 1, "Ambiguous encoding report"
report_name = matches[0]
evidence_prefix = report_name[:-len("TARGET_GATE_REPORT.json")]
physical_prefix = evidence_prefix + "accepted_leaf_artifact_history/" + PHYSICAL["run_id"] + "/"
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


# Preflight the complete selected byte inventory before decompression.
requested = {
    report_name: 256 * 1024,
    physical_prefix + "TARGET_GATE_REPORT.json": 256 * 1024,
    physical_prefix + "prior_manifest.json": 1024**2}
for module in modules:
    rel = module.replace(".", "/")
    requested[evidence_prefix + "overlay/" + rel + ".lean"] = 1024**2
    requested[evidence_prefix + "overlay/" + rel + ".olean"] = 8 * 1024**2
for prefix, row in ((evidence_prefix, encoding_row), (physical_prefix, physical_row)):
    for step in row["steps"]:
        relative(step["log"])
        assert step["log"].startswith("verification/")
        requested[prefix + step["log"]] = 128 * 1024
    assert row["steps"][0]["log"].endswith(".compile.log")
    receipt_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
    requested[prefix + receipt_name] = 256 * 1024
selected_size = 0
for name, limit in requested.items():
    relative(name)
    item = archive.getinfo(name)
    assert not item.is_dir() and 0 <= item.file_size <= limit
    assert ((item.external_attr >> 16) & 0o170000) in (0, 0o100000)
    selected_size += item.file_size
print(json.dumps({"stage": "selected_member_preflight", "members": len(requested),
                  "bytes": selected_size, "limit": MAX_READ_TOTAL}), flush=True)
assert selected_size <= MAX_READ_TOTAL, "The fixed 48 MiB selected-read limit was exceeded"
assert read_member(report_name, 256 * 1024) == input_bytes["encoding_report.json"]
assert read_member(physical_prefix + "TARGET_GATE_REPORT.json", 256 * 1024) == input_bytes["physical_report.json"]
assert read_member(physical_prefix + "prior_manifest.json", 1024**2) == input_bytes["physical_manifest.json"]

selected_objects = {}
closure = []
for module, spec in sorted(modules.items()):
    assert re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", module)
    rel = module.replace(".", "/")
    source_member = evidence_prefix + "overlay/" + rel + ".lean"
    object_member = evidence_prefix + "overlay/" + rel + ".olean"
    source = read_member(source_member, 1024**2)
    obj = read_member(object_member, 8 * 1024**2)
    object_sha = ENCODING["object_sha256"] if module == ENCODING["module"] else spec["olean_sha256"]
    assert sha(source) == spec["source_sha256"], module
    assert sha(obj) == object_sha, module
    assert spec["status"] == ("pending_target" if module == ENCODING["module"] else "previously_verified")
    text = source.decode("utf-8")
    assert canonical_rules.imports(text) == spec["imports"], module
    stripped = canonical_rules.strip(text)
    assert not list(canonical_rules.banned_matches(stripped)), module
    assert not list(canonical_rules.meta_matches(stripped)), module
    for dependency in spec["imports"]:
        assert dependency in modules or dependency in STANDARD_IMPORTS
    closure.append({"module": module, "source_sha256": sha(source),
                    "object_sha256": object_sha, "source_bytes": len(source),
                    "object_bytes": len(obj), "imports": spec["imports"],
                    "source_member": source_member, "object_member": object_member})
    if module in (PHYSICAL["module"], ENCODING["module"]):
        selected_objects["objects/" + rel + ".olean"] = obj

retained = {
    "evidence/encoding_manifest.json": input_bytes["encoding_manifest.json"],
    "evidence/encoding_report.json": input_bytes["encoding_report.json"],
    "evidence/physical_manifest.json": input_bytes["physical_manifest.json"],
    "evidence/physical_report.json": input_bytes["physical_report.json"]}
native = {}
for label, prefix, row, pins in (
        ("encoding", evidence_prefix, encoding_row, ENCODING),
        ("physical", physical_prefix, physical_row, PHYSICAL)):
    compile_log = None
    evidence_files = []
    for step in row["steps"]:
        name = step["log"]
        log = read_member(prefix + name, 128 * 1024)
        assert sha(log) == step["log_sha256"]
        target = "evidence/" + label + "/" + name
        retained[target] = log
        evidence_files.append({"path": target, "bytes": len(log), "sha256": sha(log),
                               "step": step["step"], "native_returncode": 0})
        if step["step"] == "compile":
            compile_log = log.decode("utf-8")
    axioms = {name: [x.strip() for x in values.split(",") if x.strip()]
              for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_log)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", compile_log):
        axioms[name] = []
    assert axioms == row["axioms"], label
    record_name = row["steps"][0]["log"][:-len(".compile.log")] + ".json"
    raw = read_member(prefix + record_name, 256 * 1024)
    assert json.loads(raw) == row
    target = "evidence/" + label + "/" + record_name
    retained[target] = raw
    native[label] = dict(pins, receipt_path=target, receipt_sha256=sha(raw),
                         receipt_bytes=len(raw), axioms=axioms, logs=evidence_files,
                         compile_native_returncode=0, replay_native_returncode=0)
assert read_total == selected_size
assert len(selected_objects) == 2 and len(closure) == 105
retained.update(selected_objects)
# Optional small, deterministic object export. Larger data stays in the artifact.
tar_buffer = io.BytesIO()
with tarfile.open(fileobj=tar_buffer, mode="w", format=tarfile.USTAR_FORMAT) as bundle:
    for name, data in sorted(selected_objects.items()):
        item = tarfile.TarInfo(name)
        item.size, item.mode, item.mtime = len(data), 0o644, 0
        item.uid = item.gid = 0
        bundle.addfile(item, io.BytesIO(data))
gzip_buffer = io.BytesIO()
with gzip.GzipFile(filename="", fileobj=gzip_buffer, mode="wb", compresslevel=6, mtime=0) as stream:
    stream.write(tar_buffer.getvalue())
packed = gzip_buffer.getvalue()
object_export = {"enabled": len(packed) <= 512 * 1024, "limit": 512 * 1024,
                 "bytes": len(packed), "sha256": sha(packed)}
if object_export["enabled"]:
    retained["SELECTED_OBJECTS.tar.gz"] = packed
    object_export["path"] = "SELECTED_OBJECTS.tar.gz"

# No writes take place until every source/object/native binding has passed.
OUT.mkdir(parents=True)
for name, data in sorted(retained.items()):
    target = OUT / relative(name)
    assert not target.exists()
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as stream:
        stream.write(data)
    assert sha(target.read_bytes()) == sha(data)
for name, raw in input_bytes.items():
    assert bounded_file(INPUT / name, 1024**2) == raw
receipt = {
    "schema": "p196.low9_clause_packet.proof_intake.v1",
    "status": "passed", "intake_helper_sha256": sha(Path(__file__).read_bytes()),
    "helper_sha256": sha(Path(__file__).read_bytes()),
    "artifact": {"id": ARTIFACT, "bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA256,
                 "source_commit": ENCODING["source_commit"], "run_id": ENCODING["run_id"]},
    "accepted_encoding": native["encoding"], "accepted_physical": native["physical"],
    "input_pins": {name: {"bytes": len(raw), "sha256": sha(raw)}
                   for name, raw in sorted(input_bytes.items())},
    "closure": closure, "module_count": 105, "dependency_count": 104,
    "baseline_count": 94, "physical_dependency_records_unchanged": 99,
    "canonical_lean_source_sha256": CANONICAL_SOURCE_SHA256,
    "canonical_lean_source_git_blob": CANONICAL_SOURCE_GIT_BLOB,
    "source_imports_and_rules_checked": True,
    "native_proof_resource_limits": PROOF_LIMITS,
    "selected_zip_members": len(requested), "selected_zip_bytes": read_total,
    "selected_zip_limit_bytes": MAX_READ_TOTAL,
    "intake_limits": {"address_space_bytes": 512 * 1024**2, "cpu_seconds": 60,
                      "wall_seconds_external": 180, "file_bytes": 32 * 1024**2, "one_cpu": True},
    "retained_files": [{"path": name, "bytes": len(raw), "sha256": sha(raw)}
                       for name, raw in sorted(retained.items())],
    "selected_object_export": object_export,
    "compiler_invocations": 0, "checker_invocations": 0, "solver_invocations": 0,
    "query_started": False, "model_generated": False, "clauses_emitted": 0,
    "P196_decided": False}
receipt_raw = json_bytes(receipt)
with (OUT / "PROOF_INTAKE.json").open("xb") as stream:
    stream.write(receipt_raw)
assert (OUT / "PROOF_INTAKE.json").read_bytes() == receipt_raw
print(json.dumps({"status": "passed", "receipt": str(OUT / "PROOF_INTAKE.json"),
                  "receipt_sha256": sha(receipt_raw), "modules": 105,
                  "dependencies": 104, "compiler_invocations": 0,
                  "checker_invocations": 0, "query_started": False}), flush=True)
