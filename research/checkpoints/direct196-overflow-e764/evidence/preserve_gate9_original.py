#!/usr/bin/env python3
"""Preserve the original Gate9 Actions archive without running Lean."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
SOURCE = "3aad2929a3fb6358349e7e51e1d5687c1161c09d"
RUN_ID = 51568949101
JOB_ID = 159382570990
ARTIFACT_ID = 17761411467
ARCHIVE_BYTES = 290036
ARCHIVE_SHA256 = "55347fba9b328fb1f508e02d1b8fe7122aa48055eb3f93a9b4ae75d93dec67a7"
REGISTRY_BLOB = "797da12ee72f82868bbc40d7a16a8d8c30047371"
VERIFIER_BLOB = "10fbd2b28ebef21370adac7f9a18f0a91632b5d3"
BASELINE = "48aaf16d3595e5cc262c6d53e906f4fd78814932"
PROJECT = "Direct196Overflow"
API = "https://api.github.com"
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
CHUNK_CHARS = 8000

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def json_hash(value):
    return sha256(json.dumps(value, sort_keys=True).encode())

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

def api_request(path, token):
    require(path.startswith("/repos/" + REPOSITORY + "/"), "API scope mismatch")
    return urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-gate9-original-evidence-preserver",
    })

def acquire_archive(token):
    opener = urllib.request.build_opener(NoRedirect())
    stem = "/repos/" + REPOSITORY + "/actions/artifacts/" + str(ARTIFACT_ID)
    with opener.open(api_request(stem, token), timeout=60) as response:
        metadata = json.load(response)
    require(metadata["id"] == ARTIFACT_ID, "artifact id mismatch")
    require(metadata["size_in_bytes"] == ARCHIVE_BYTES, "artifact size metadata mismatch")
    require(metadata["digest"] == "sha256:" + ARCHIVE_SHA256, "artifact digest metadata mismatch")
    require(not metadata["expired"], "artifact expired")
    require(metadata["workflow_run"]["id"] == RUN_ID, "artifact run mismatch")
    require(metadata["workflow_run"]["head_sha"] == SOURCE, "artifact source mismatch")
    try:
        response = opener.open(api_request(stem + "/zip", token), timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "archive redirect unavailable")
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username
                and not parsed.password, "invalid artifact redirect")
        # Deliberately omit Authorization on the signed storage request.
        request = urllib.request.Request(location, headers={
            "User-Agent": "p196-gate9-original-evidence-preserver"})
        response = urllib.request.urlopen(request, timeout=90)
    with response:
        data = response.read(ARCHIVE_BYTES + 1)
    require(len(data) == ARCHIVE_BYTES, "original archive byte count mismatch")
    require(sha256(data) == ARCHIVE_SHA256, "original archive digest mismatch")
    return data, metadata

def extract_report(data):
    candidates = []
    members = []
    seen = set()
    total = 0
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        for item in archive.infolist():
            name = item.filename
            path = PurePosixPath(name)
            require(name not in seen, "duplicate ZIP member")
            seen.add(name)
            require(name and not path.is_absolute() and ".." not in path.parts
                    and "\\" not in name and "\0" not in name, "unsafe ZIP path")
            require(not stat.S_ISLNK(item.external_attr >> 16), "ZIP symlink rejected")
            require(not (item.flag_bits & 1), "encrypted ZIP member rejected")
            total += item.file_size
            require(item.file_size <= 5_000_000 and total <= 10_000_000,
                    "unexpected archive expansion")
            if item.is_dir():
                continue
            contents = archive.read(item)
            members.append({"path": name, "bytes": len(contents), "sha256": sha256(contents)})
            if name.endswith(".json"):
                obj = json.loads(contents)
                if isinstance(obj, dict) and "phases" in obj and "source_commit" in obj:
                    candidates.append((name, contents, obj))
    require(len(candidates) == 1, "expected exactly one original verifier report")
    return candidates[0], members

def audit_source(report, root):
    actual_head = subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    require(actual_head == SOURCE, "source checkout is not the accepted commit")
    require(report["source_commit"] == SOURCE, "report source commit mismatch")
    require(report["base"] == BASELINE, "report baseline mismatch")
    require(report["mode"] == "changed", "unexpected verification mode")
    require(report["schema"] == 1, "unexpected verifier report schema")
    require(report["status"] == "passed" and report["errors"] == [], "report is not accepted")
    phases = report["phases"]
    for name in ("rules", "build", "kernel_replay", "axioms"):
        require(phases[name]["status"] == "passed", "phase did not pass: " + name)
        require(phases[name].get("errors", []) == [], "phase has errors: " + name)
    lean = root / "lean"
    manifest = {}
    for path in sorted((lean / "P196").rglob("*.lean")):
        module = path.relative_to(lean).with_suffix("").as_posix().replace("/", ".")
        manifest[module] = sha256(path.read_bytes())
    require(len(manifest) == 6534, "source inventory count mismatch")
    require(manifest == report["source_modules_sha256"], "source bytes differ from report")
    registry = json.loads((lean / "registry.json").read_bytes())
    for path in sorted((lean / "registry.d").glob("*.json")):
        fragment = json.loads(path.read_bytes())
        require(list(fragment) == [path.stem], "invalid registry fragment")
        require(path.stem not in registry["projects"], "duplicate registry project")
        registry["projects"][path.stem] = fragment[path.stem]
    project_bytes = (lean / "registry.d" / (PROJECT + ".json")).read_bytes()
    require(git_blob(project_bytes) == REGISTRY_BLOB, "project registry blob mismatch")
    require(json_hash(registry) == report["registry_sha256"], "merged registry hash mismatch")
    require(len(registry["projects"]) == report["registered_projects"], "registry project count mismatch")
    require(sum(len(p["endpoints"]) for p in registry["projects"].values()) ==
            report["registered_endpoint_entries"], "registry endpoint entry count mismatch")
    allowed = sorted(registry["allowed_axioms"])
    require(allowed == report["allowed_axioms"], "allowed axioms mismatch")
    toolchain_bytes = (lean / "lean-toolchain").read_bytes()
    toolchain = toolchain_bytes.decode().strip()
    require(toolchain == "leanprover/lean4:v4.19.0" and toolchain == report["toolchain"],
            "toolchain mismatch")
    verifier = (root / "tools" / "verify.py").read_bytes()
    support = (root / "tools" / "lean_source.py").read_bytes()
    require(git_blob(verifier) == VERIFIER_BLOB, "verifier Git blob mismatch")
    require(sha256(verifier) == report["verification_script_sha256"], "verifier hash mismatch")
    require(report["verification_support_sha256"] == {"lean_source.py": sha256(support)},
            "verification support hash mismatch")
    fingerprint = json_hash({"modules": report["source_modules_sha256"],
                             "registry": report["registry_sha256"], "toolchain": toolchain})
    require(fingerprint == report["source_tree_sha256"], "source fingerprint mismatch")
    project = registry["projects"][PROJECT]
    modules = report["requested_build_modules"]
    require(len(modules) == 67 and sorted(modules) == sorted(project["modules"]),
            "requested module set mismatch")
    require(report["requested_audit_projects"] == [PROJECT], "requested project set mismatch")
    require(phases["build"]["selected_module_count"] == 67 and
            phases["build"]["returncode"] == 0, "build receipt mismatch")
    replay = phases["kernel_replay"]
    require(replay["module_count"] == 67 and replay["requested_replay_count"] == 67 and
            replay["accepted_unchanged_count"] == 0 and replay["incomplete_count"] == 0,
            "fresh/cache replay count mismatch")
    keys = replay["accepted_module_keys"]
    require(set(keys) == set(modules), "accepted replay key module coverage mismatch")
    require(all(isinstance(v, str) and HEX64.fullmatch(v) for v in keys.values()),
            "malformed replay key")
    require(set(report["endpoint_audits"]) == {PROJECT}, "endpoint audit project mismatch")
    audit = report["endpoint_audits"][PROJECT]
    require(audit["requested"] == project["endpoints"] and len(audit["requested"]) == 97,
            "endpoint request mismatch")
    require(set(audit["observed_axioms"]) == set(audit["requested"]),
            "endpoint observation coverage mismatch")
    require(all(set(axioms) <= set(allowed) for axioms in audit["observed_axioms"].values()),
            "unallowed endpoint axiom")
    require(phases["axioms"]["endpoint_entries_checked"] == 97, "endpoint count mismatch")
    return {
        "source_files_independently_rehashed": len(manifest),
        "source_tree_sha256": fingerprint,
        "registry_git_blob": REGISTRY_BLOB,
        "registry_sha256": report["registry_sha256"],
        "verification_script_git_blob": VERIFIER_BLOB,
        "verification_script_sha256": sha256(verifier),
        "verification_support_sha256": {"lean_source.py": sha256(support)},
        "toolchain": toolchain,
        "toolchain_file_sha256": sha256(toolchain_bytes),
        "compiler_version_reported": report["compiler_version"],
        "requested_modules": 67,
        "requested_endpoints": 97,
        "official_replay_fresh_count": 67,
        "official_replay_cached_count": 0,
        "accepted_module_keys": keys,
        "reported_phase_status": {k: phases[k]["status"] for k in
                                  ("rules", "build", "kernel_replay", "axioms")},
    }

def emit(label, data):
    encoded = base64.b64encode(data).decode("ascii")
    count = (len(encoded) + CHUNK_CHARS - 1) // CHUNK_CHARS
    summary = {"label": label, "bytes": len(data), "sha256": sha256(data),
               "encoding": "base64", "chunks": count}
    print("P196_GATE9_BEGIN " + json.dumps(summary, sort_keys=True), flush=True)
    for index in range(count):
        print("P196_GATE9_DATA " + label + " " + str(index) + " " + str(count) + " " +
              encoded[index * CHUNK_CHARS:(index + 1) * CHUNK_CHARS], flush=True)
    print("P196_GATE9_END " + label, flush=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    token = os.environ.get("GITHUB_TOKEN", "")
    require(bool(token), "GITHUB_TOKEN is required")
    data, metadata = acquire_archive(token)
    (member, report_bytes, report), members = extract_report(data)
    audit = audit_source(report, args.source_root.resolve())
    args.output.mkdir(parents=True, exist_ok=False)
    archive_name = "Direct196Overflow_3aad2929_full.zip"
    report_name = "direct196-e764-verification.json"
    receipt_name = "Direct196Overflow_3aad2929.json"
    receipt = {
        "schema": "direct196-original-artifact-recovery-v2",
        "status": "ACCEPTED_ORIGINAL_REPORT_SOURCE_AUDITED",
        "repository": REPOSITORY, "source_commit": SOURCE, "baseline": BASELINE,
        "run_id": RUN_ID, "job_id": JOB_ID, "artifact_id": ARTIFACT_ID,
        "artifact_name": metadata["name"], "artifact_digest_verified": True,
        "original_archive": {"file": archive_name, "bytes": len(data), "sha256": sha256(data)},
        "original_report": {"file": report_name, "member": member,
                            "bytes": len(report_bytes), "sha256": sha256(report_bytes)},
        "original_archive_members": members,
        "source_audit": audit,
        "binary_replay_key_recomputation": False,
        "new_lean_build_or_replay": False,
        "limitations": [
            "Official replay and endpoint acceptance are read from the preserved original report.",
            "The original artifact does not supply olean/trace binaries; binary replay keys were preserved, not independently recomputed.",
            "This preservation job rehashes source bytes and registry metadata only; it does not run Lean or mathematical searches.",
        ],
    }
    receipt_bytes = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
    (args.output / archive_name).write_bytes(data)
    (args.output / report_name).write_bytes(report_bytes)
    (args.output / receipt_name).write_bytes(receipt_bytes)
    for label, contents in (("original_zip", data), ("original_report", report_bytes),
                            ("receipt", receipt_bytes)):
        emit(label, contents)
    print("P196_GATE9_AUDIT_PASS " + json.dumps({
        "source": SOURCE, "source_files": 6534, "modules": 67, "endpoints": 97,
        "fresh_replays": 67, "cached_replays": 0, "archive_sha256": sha256(data)
    }, sort_keys=True), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Do not expose signed redirect locations or authentication in errors.
        detail = str(error) if isinstance(error, RuntimeError) else type(error).__name__
        print("P196_GATE9_RECOVERY_FAILED " + detail, flush=True)
        raise SystemExit(1)
