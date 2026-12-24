#!/usr/bin/env python3
"""Authenticate and export completed failed-build evidence; execute no retained code."""
import base64, hashlib, json, os, pathlib, shutil, subprocess, sys
HERE = pathlib.Path(__file__).resolve().parent
cfg = json.loads((HERE / "target.json").read_bytes())
download = pathlib.Path(sys.argv[1]).resolve()
out = pathlib.Path(sys.argv[2]).resolve()
assert os.environ.get("GITHUB_ACTIONS") == "true"
assert shutil.disk_usage(pathlib.Path.cwd()).free >= 64 * 1024 * 1024
sha = lambda b: hashlib.sha256(b).hexdigest()
def git(*args):
    return subprocess.check_output(["git", "-c", "core.hooksPath=/dev/null", *args])
dirs = [p.parent for p in download.rglob("full_build_receipt.json")]
assert len(dirs) == 1
root = dirs[0]
def read(name):
    p = root / name
    assert not p.is_symlink() and p.resolve().is_relative_to(root)
    return p.read_bytes()
def obj(name):
    return json.loads(read(name))
source, build, bundle = [obj(n) for n in
    ("source_receipt.json", "full_build_receipt.json", "bundle_receipt.json")]
assert source["status"] == "SOURCE_PREPARED_GATE_NOT_YET_RUN"
assert source["bootstrap"] == cfg["bootstrap"] and source["base"] == cfg["base"]
assert source["commit"] == build["source_commit"] == bundle["head"] == cfg["runtime_source"]
assert bundle["prerequisite"] == cfg["base"]
assert build["status"] == "ACTUAL_BUILD_FAILED" and build["exit_code"] == 1
assert build["official_replay_performed_by_this_helper"] is False
assert build["log_sha256"] == cfg["build_log_sha256"]
assert build["log_bytes"] == cfg["build_log_bytes"]
assert sha(read("full_build.log")) == build["log_sha256"]
assert len(read("full_build.log")) == build["log_bytes"]
assert sha(read("checked_source.bundle")) == bundle["sha256"]
assert len(read("checked_source.bundle")) == bundle["bytes"]
assert not (root / "verification.json").exists()
assert not (root / "publication_receipt.json").exists()
assert not (root.parent / "publication_receipt.json").exists()
bp = root / "checked_source.bundle"
assert bp.stat().st_size <= 16777216
verify = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "bundle", "verify", str(bp)],
    check=True, capture_output=True)
heads = git("bundle", "list-heads", str(bp)).decode().splitlines()
assert heads == [cfg["runtime_source"] + " " + cfg["bundle_ref"]]
head_before = git("rev-parse", "HEAD").decode().strip()
subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "fetch", "--no-tags",
    "--no-write-fetch-head", str(bp), cfg["bundle_ref"]], check=True, capture_output=True)
assert git("rev-parse", "HEAD").decode().strip() == head_before
assert git("show", "-s", "--format=%T", cfg["runtime_source"]).decode().strip() == source["tree"]
assert git("show", "-s", "--format=%P", cfg["runtime_source"]).decode().strip().split() == source["parents"]
intake_raw = git("show", cfg["runtime_source"] + ":" + cfg["intake_path"])
assert sha(intake_raw) == cfg["intake_sha256"]
intake = json.loads(intake_raw)
assert intake["base"] == cfg["base"] and intake["source_modules"] == cfg["source_modules"]
payload = []
for item in intake["payload"]:
    path = item["path"]
    assert not pathlib.PurePosixPath(path).is_absolute() and ".." not in pathlib.PurePosixPath(path).parts
    raw = git("show", cfg["runtime_source"] + ":" + path)
    assert sha(raw) == item["sha256"] and len(raw) == item["bytes"]
    payload.append({"path": path, "sha256": sha(raw), "bytes": len(raw)})
for path, digest in cfg["source_modules"].items():
    assert sha(git("show", cfg["runtime_source"] + ":" + path)) == digest
members = []
for p in sorted(root.rglob("*")):
    assert not p.is_symlink()
    if p.is_file():
        relative = p.relative_to(root).as_posix()
        raw = read(relative)
        members.append({"path": relative, "sha256": sha(raw), "bytes": len(raw),
            "base64": base64.b64encode(raw).decode()})
assert set(x["path"] for x in members) == {
    "source_receipt.json", "full_build_receipt.json", "bundle_receipt.json",
    "full_build.log", "checked_source.bundle"}
result = {"status": "FAILED_BUILD_SOURCE_BUNDLE_AND_FIVE_MEMBERS_AUTHENTICATED",
    "original": cfg, "source_receipt": source, "build_receipt": build,
    "bundle_receipt": bundle, "bundle_heads": heads,
    "bundle_verify_stdout": verify.stdout.decode(), "bundle_verify_stderr": verify.stderr.decode(),
    "bundle_runtime_tree_and_parent_match": True, "payload_bindings": payload, "members": members,
    "downloaded_code_executed": False, "Lean_calls": 0, "solver_calls": 0,
    "remote_writes": 0, "checkout_HEAD_unchanged": True,
    "canonical_verifier_executed_in_original_run": False, "P196_resolved": False,
    "original_compressed_ZIP_hash_checked_by_this_script": False}
out.mkdir(parents=True, exist_ok=False)
raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
(out / "failed_evidence.json").write_bytes(raw)
print("P196_FAILED_CAP_EVIDENCE " + json.dumps(result, separators=(",", ":")), flush=True)
print(json.dumps({"bytes": len(raw), "sha256": sha(raw)}), flush=True)
