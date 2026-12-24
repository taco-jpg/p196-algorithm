#!/usr/bin/env python3
"""Recover producing-cache identities and finish maintenance without running Lean."""
from pathlib import Path, PurePosixPath
import argparse
import datetime as dt
import hashlib
import json
import os
import shutil
import stat
import subprocess
import tarfile
import time
import traceback
import zipfile

ROOT = Path(__file__).resolve().parents[3]
PACKET = Path(__file__).resolve().parent
PROOF_COMMIT = "5b334ea028bc39250d906c2248188b7db70b8539"
COMPLETION_PARENT = "abb9eb00cfcfb8cff134ba6cbd5e84c57a7f89a6"
PROOF_BASE = "7abbbb61a2afcc33b14ced01b13dc34b64afb82a"
MODULE = "P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle"
PROJECT = "Actual196NongrowthPredecessorCycle"
SOURCE_SHA = "c448882d34e66cafbafc61a53c280fa20947e39bfa2e6e8105c95f76642d7a99"
REGISTRY_SHA = "388d0d33e9bc050ebb2604fb0a5d851861620f5a527d9f80dafc3b61eac1a7a6"
ZIP_SHA = "47cda30562c6be2f33bc4b13e08372dab5fdf57b1428e696d3e02eb292b355ec"
REPORT_SHA = "6d21bb4e406e398ef09864f43a46a156d83c8731cd3c5717554bd13391605bdf"
CACHE_KEY = "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-5b334ea028bc39250d906c2248188b7db70b8539-51659011572-1"
ENDPOINTS = [MODULE + "." + n for n in (
    "triple_paths", "actual_triple", "canonical_triple",
    "third_inverse_not_small", "same_width")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def same_bytes(left, right):
    with Path(left).open("rb") as a, Path(right).open("rb") as b:
        while True:
            x, y = a.read(1 << 20), b.read(1 << 20)
            if x != y:
                return False
            if not x:
                return True


def read(path):
    return json.loads(Path(path).read_text())


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    tmp.replace(path)


def git(*args, cwd=ROOT):
    return subprocess.check_output(["git", "-C", str(cwd), *args])


def head():
    return git("rev-parse", "HEAD").decode().strip()


def require_completion_tree():
    assert git("rev-parse", "HEAD^1").decode().strip() == COMPLETION_PARENT
    assert not git("diff", "--name-only", PROOF_COMMIT, "HEAD", "--", "lean", "tools").strip(), "proof or canonical tools changed"
    assert not git("status", "--porcelain", "--untracked-files=all", "--", "lean", "tools").strip(), "proof or tools working tree changed"


def module_path(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def replay_key(toolchain, obj, trace):
    h = hashlib.sha256(toolchain.encode())
    for path in (obj, trace):
        with Path(path).open("rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
    return h.hexdigest()


def require_phase(evidence, phase):
    receipt = read(evidence / (phase + ".json"))
    assert receipt["status"] == "passed", phase + " did not pass"
    assert receipt["completion_commit"] == head()
    return receipt


def intake(evidence):
    require_completion_tree()
    archive = PACKET / "attempt02/original_artifact.zip"
    assert archive.stat().st_size == 3585663 and sha(archive) == ZIP_SHA
    original = evidence / "original-proof"
    original.mkdir(exist_ok=True)
    with zipfile.ZipFile(archive) as z:
        members = z.infolist()
        assert len(members) == 53 and len({m.filename for m in members}) == 53
        for member in members:
            path = PurePosixPath(member.filename)
            mode = member.external_attr >> 16
            assert not member.is_dir() and not stat.S_ISLNK(mode)
            assert not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename
            dest = original / Path(*path.parts)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(member) as source, dest.open("wb") as target:
                shutil.copyfileobj(source, target)
    bindings = read(original / "artifact-bindings.json")
    assert bindings["head"] == PROOF_COMMIT and bindings["base"] == PROOF_BASE
    assert len(bindings["files"]) == 52
    assert set(bindings["files"]) == {m.filename for m in members} - {"artifact-bindings.json"}
    for name, digest in bindings["files"].items():
        assert sha(original / name) == digest, "artifact binding mismatch: " + name
    report_file = original / "r69-cycle-verification.json"
    assert sha(report_file) == REPORT_SHA
    report = read(report_file)
    assert report["status"] == "passed" and report["errors"] == []
    assert report["source_commit"] == PROOF_COMMIT and report["base"] == PROOF_BASE
    assert report["mode"] == "changed" and report["toolchain"] == "leanprover/lean4:v4.19.0"
    assert set(report["allowed_axioms"]) == ALLOWED
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        assert report["phases"][phase]["status"] == "passed"
    assert report["phases"]["build"]["returncode"] == 0
    assert report["phases"]["build"]["selected_module_count"] == 1
    assert report["requested_build_modules"] == [MODULE]
    assert report["requested_audit_projects"] == [PROJECT]
    assert report["source_modules_sha256"][MODULE] == SOURCE_SHA
    registry_rel = Path("lean/registry.d") / (PROJECT + ".json")
    assert sha(original / registry_rel) == sha(ROOT / registry_rel) == REGISTRY_SHA
    project = read(ROOT / registry_rel)[PROJECT]
    assert project["endpoints"] == ENDPOINTS
    assert project["roots"] == project["modules"] == [MODULE]
    assert project["endpoint_modules"] == dict.fromkeys(ENDPOINTS, MODULE)
    assert set(report["endpoint_audits"]) == {PROJECT}
    audit = report["endpoint_audits"][PROJECT]
    assert audit["requested"] == ENDPOINTS and set(audit["observed_axioms"]) == set(ENDPOINTS)
    assert all(set(values) <= ALLOWED for values in audit["observed_axioms"].values())
    assert report["phases"]["axioms"]["endpoint_entries_checked"] == 5
    source_rel = Path("lean") / module_path(MODULE, ".lean")
    assert sha(original / source_rel) == sha(ROOT / source_rel) == SOURCE_SHA
    assert same_bytes(original / source_rel, ROOT / source_rel)
    objects = original / "lean/.lake/build/lib/lean"
    obj, trace = objects / module_path(MODULE, ".olean"), objects / module_path(MODULE, ".trace")
    key = replay_key(report["toolchain"], obj, trace)
    kernel = report["phases"]["kernel_replay"]
    assert kernel["accepted_module_keys"] == {MODULE: key}
    assert kernel["module_count"] == kernel["requested_replay_count"] == 1
    assert kernel["accepted_unchanged_count"] == kernel["incomplete_count"] == 0
    post = read(original / "input-post.json")
    assert post["status"] == "EXACT_INPUT_PASS" and post["head"] == PROOF_COMMIT
    assert post["base"] == PROOF_BASE and post["source_sha256"] == SOURCE_SHA
    imports = read(original / "accepted_imports.json")
    assert len(imports["records"]) == 5
    assert sha(original / "accepted_imports.tar.gz") == imports["archive_sha256"]
    dependency_bindings = []
    with tarfile.open(original / "accepted_imports.tar.gz") as tar:
        old_report_bytes = tar.extractfile(imports["original_report"]).read()
        assert hashlib.sha256(old_report_bytes).hexdigest() == imports["original_report_sha256"]
        old = json.loads(old_report_bytes)
        assert old["status"] == old["phases"]["kernel_replay"]["status"] == "passed"
        assert old["source_commit"] == imports["original_report_source_commit"]
        assert old["toolchain"] == imports["toolchain"] == report["toolchain"]
        for entry in imports["records"]:
            module = entry["module"]
            old_source = tar.extractfile(entry["source_path"]).read()
            old_object = tar.extractfile(entry["object_path"]).read()
            old_trace = tar.extractfile(entry["trace_path"]).read()
            assert hashlib.sha256(old_source).hexdigest() == entry["source_sha256"] == old["source_modules_sha256"][module]
            assert sha(ROOT / "lean" / module_path(module, ".lean")) == entry["source_sha256"] == report["source_modules_sha256"][module]
            assert hashlib.sha256(old_object).hexdigest() == entry["object_sha256"] == sha(objects / module_path(module, ".olean"))
            assert hashlib.sha256(old_trace).hexdigest() == entry["trace_sha256"] == sha(objects / module_path(module, ".trace"))
            old_key = hashlib.sha256(imports["toolchain"].encode() + old_object + old_trace).hexdigest()
            assert old_key == entry["original_92af_accepted_replay_key"] == old["phases"]["kernel_replay"]["accepted_module_keys"][module]
            dependency_bindings.append({"module": module, "object_sha256": entry["object_sha256"], "original_accepted_key": old_key})
    native_records = sorted((original / "raw-native-logs").glob("*.json"))
    assert len(native_records) == 7
    for native_record in native_records:
        assert read(native_record)["returncode"] == 0
        for stream in ("stdout", "stderr"):
            assert native_record.with_suffix("." + stream + ".log").is_file()
    shutil.copyfile(archive, evidence / "original_artifact.zip")
    return {"status": "passed", "original_run_id": 51659011572, "original_job_id": 159683367599,
            "original_zip_sha256": ZIP_SHA, "original_zip_bytes": 3585663,
            "zip_members": 53, "bound_files": 52, "report_sha256": REPORT_SHA,
            "source_sha256": SOURCE_SHA, "object_sha256": sha(obj), "trace_sha256": sha(trace),
            "actual_accepted_replay_key": key, "endpoint_axioms": audit["observed_axioms"],
            "dependencies": dependency_bindings, "lean_acceptance": "reused original passed proof receipt; no new Lean execution"}


def cache_identity(evidence):
    require_completion_tree()
    require_phase(evidence, "intake")
    assert os.environ.get("P196_CACHE_HIT") == "true", "exact producing cache was not restored"
    assert os.environ.get("P196_CACHE_KEY") == CACHE_KEY
    original = evidence / "original-proof"
    report = read(original / "r69-cycle-verification.json")
    imports = read(original / "accepted_imports.json")
    pairs = []
    for module in [MODULE] + [entry["module"] for entry in imports["records"]]:
        for suffix in (".olean", ".trace"):
            rel = Path("lean/.lake/build/lib/lean") / module_path(module, suffix)
            assert same_bytes(ROOT / rel, original / rel), "producing cache differs: " + str(rel)
            pairs.append({"module": module, "suffix": suffix, "sha256": sha(ROOT / rel), "bytes": (ROOT / rel).stat().st_size})
    ledger = read(ROOT / "lean/.lake/kernel-replay-ok.json")
    assert ledger[MODULE] == report["phases"]["kernel_replay"]["accepted_module_keys"][MODULE]
    checker = ROOT / "lean/.lake/lean4checker"
    checker_head = git("rev-parse", "HEAD", cwd=checker).decode().strip()
    tracked_status = git("status", "--porcelain", "--untracked-files=no", cwd=checker).decode()
    source_hashes = {}
    for name in git("ls-files", "-z", cwd=checker).decode().split("\0"):
        if name:
            path = checker / name
            assert path.is_file() and not path.is_symlink(), "unexpected tracked checker input: " + name
            source_hashes[name] = sha(path)
    binary = checker / ".lake/build/bin/lean4checker"
    assert binary.is_file()
    facts = {"cache_key": CACHE_KEY, "source_commit": checker_head,
             "tracked_changes": tracked_status.splitlines(), "tracked_source_sha256": source_hashes,
             "binary_path_in_cache": "lean/.lake/lean4checker/.lake/build/bin/lean4checker",
             "binary_sha256": sha(binary), "binary_bytes": binary.stat().st_size,
             "identity_origin": "exact immutable cache saved by producing proof run51659011572",
             "checker_executions": 0, "local_runtime_identity_substituted": False}
    write(evidence / "producing-checker-identity.json", facts)
    assert not tracked_status.strip(), "producing checker has tracked source changes; actual identity retained"
    return {"status": "passed", "cache_key": CACHE_KEY, "six_objects_and_six_traces_identical": True,
            "pairs": pairs, "checker_identity": facts, "checker_identity_sha256": sha(evidence / "producing-checker-identity.json")}


def maintain(evidence):
    require_completion_tree()
    require_phase(evidence, "intake")
    require_phase(evidence, "cache")
    commands = [
        ["python3", "tools/research_catalog.py", "--write"],
        ["python3", "tools/research_catalog.py", "--check"],
        ["python3", "tools/check_references.py", "--check"],
        ["python3", "tools/audit_checkpoints.py", "--check"],
        ["python3", "tools/audit_preservation.py", "--check"],
    ]
    records = []
    for number, command in enumerate(commands, 1):
        log = evidence / ("maintenance-%02d.log" % number)
        record = {"command": command, "cwd": str(ROOT), "status": "running", "started_utc": dt.datetime.now(dt.timezone.utc).isoformat()}
        records.append(record)
        write(evidence / "maintenance-commands.json", records)
        started = time.monotonic()
        with log.open("wb") as out:
            try:
                result = subprocess.run(command, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT, timeout=600)
                record["returncode"] = result.returncode
                record["status"] = "passed" if result.returncode == 0 else "failed"
            except subprocess.TimeoutExpired:
                record.update(status="failed", returncode=None, wall_timeout=True)
        record.update(seconds=time.monotonic() - started, log=log.name, log_sha256=sha(log), log_bytes=log.stat().st_size)
        write(evidence / "maintenance-commands.json", records)
        print(json.dumps({"maintenance": command, "status": record["status"], "returncode": record["returncode"]}), flush=True)
    require_completion_tree()
    return {"status": "passed" if all(r["status"] == "passed" for r in records) else "failed", "commands": records}


def collect(evidence):
    phases = {}
    for phase in ("intake", "cache", "maintain"):
        path = evidence / (phase + ".json")
        phases[phase] = read(path) if path.is_file() else {"status": "not-run"}
    passed = all(record["status"] == "passed" for record in phases.values())
    summary = {"status": "passed" if passed else "incomplete_or_failed", "completion_commit": head(),
               "proof_source_commit": PROOF_COMMIT, "original_proof_base": PROOF_BASE,
               "original_proof_run": 51659011572, "original_proof_job": 159683367599,
               "lean_acceptance": "original accepted receipt reused" if phases["intake"]["status"] == "passed" else "not established by completion",
               "new_proof_compiles": 0, "new_kernel_replays": 0, "new_endpoint_audits": 0,
               "full_repository_Lean_build_claim": False, "phases": phases}
    write(evidence / "completion.json", summary)
    for source, name in ((Path(__file__), "finish_evidence.py"),
                         (ROOT / ".github/workflows/research-r69-predecessor-cycle-verify.yml", "completion-workflow.yml")):
        if source.is_file():
            shutil.copyfile(source, evidence / name)
    return {"status": "passed" if passed else "failed", "summary": "completion.json"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("phase", choices=("intake", "cache", "maintain", "collect"))
    phase = parser.parse_args().phase
    evidence = Path(os.environ["RUNNER_TEMP"]) / "r69-completion-evidence"
    evidence.mkdir(parents=True, exist_ok=True)
    record = {"phase": phase, "status": "running", "completion_commit": head(), "proof_source_commit": PROOF_COMMIT,
              "new_proof_compiles": 0, "new_kernel_replays": 0, "new_endpoint_audits": 0,
              "started_utc": dt.datetime.now(dt.timezone.utc).isoformat()}
    write(evidence / (phase + ".json"), record)
    try:
        function = {"intake": intake, "cache": cache_identity, "maintain": maintain, "collect": collect}[phase]
        record.update(function(evidence))
    except Exception as error:
        record.update(status="failed", error=str(error))
        (evidence / (phase + "-error.log")).write_text(traceback.format_exc())
    record["ended_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
    write(evidence / (phase + ".json"), record)
    if phase == "collect":
        # Hash only after the final collection receipt is written.
        inventory = {str(p.relative_to(evidence)): sha(p) for p in evidence.rglob("*")
                     if p.is_file() and p.name != "completion-artifact-bindings.json"}
        write(evidence / "completion-artifact-bindings.json", {
            "completion_commit": head(), "proof_source_commit": PROOF_COMMIT, "files": inventory})
    print(json.dumps({"phase": phase, "status": record["status"], "evidence": str(evidence)}), flush=True)
    raise SystemExit(0 if record["status"] == "passed" else 1)


if __name__ == "__main__":
    main()
