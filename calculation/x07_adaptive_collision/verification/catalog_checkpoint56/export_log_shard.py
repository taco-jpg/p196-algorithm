#!/usr/bin/env python3
"""Read one bounded slice of the already completed catalog-export log. No catalog execution."""
import argparse, hashlib, importlib.util, json, os, subprocess, sys, zipfile
from pathlib import Path
PINS = {
 "calculation/x07_adaptive_collision/recovery/accepted171/export_accepted171.py":"e5f4a29542d27113a99a8f18b7c44238889636f1f49ca4e3a98fea6f5550d4d3",
 "calculation/x07_finite_aggregate/download.py":"3f528a4ec2b4dd3c5d631024a45e3e72cf491d3638610df4f39e0d10f496839b",
 "calculation/x07_finite_aggregate/intake.py":"a04e622a3d44c9aea2d11145308a3775cdb496735565bbc244dca128875f5ce9",
}
def require(ok, message):
    if not ok: raise ValueError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "Cannot load pinned module")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--policy", type=Path, required=True)
    parser.add_argument("--index", type=int, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root, out = Path.cwd(), args.out.resolve()
    require(not out.exists(), "Output already exists")
    out.mkdir(parents=True)
    for path, expected in PINS.items():
        require(sha((root / path).read_bytes()) == expected, "Source pin differs: " + path)
    E = load_module("catalog_shard_exporter", root / "calculation/x07_adaptive_collision/recovery/accepted171/export_accepted171.py")
    sys.path.insert(0, str(root / "calculation/x07_finite_aggregate"))
    D = load_module("catalog_shard_downloader", root / "calculation/x07_finite_aggregate/download.py")
    p = E.parse_json(args.policy.read_bytes())
    require(p["repository"] == "taco-jpg/p196-algorithm", "Wrong repository")
    require(p["shard_count"] == 32 and 0 <= args.index < 32, "Invalid bounded shard")
    require(subprocess.check_output(["git","rev-parse","HEAD"], cwd=root).decode().strip() == p["source_commit"], "Wrong source checkout")
    require(not subprocess.check_output(["git","status","--porcelain=v1","-z"], cwd=root), "Dirty source checkout")
    api = D.GitHub(p["repository"], os.environ.get("GITHUB_TOKEN", ""))
    run = api.json("/actions/runs/" + str(p["export_run_id"]))
    require(run["status"] == "completed" and run["conclusion"] == "success" and run["head_sha"] == p["export_workflow_commit"] and run["path"] == p["export_workflow_path"] and run["run_attempt"] == p["export_run_attempt"], "Export run differs")
    art = api.json("/actions/artifacts/" + str(p["artifact_id"]))
    require(art["id"] == p["artifact_id"] and art["name"] == p["artifact_name"] and art["size_in_bytes"] == p["artifact_bytes"] and not art["expired"] and art["digest"] == "sha256:" + p["artifact_sha256"] and art["workflow_run"]["id"] == p["export_run_id"], "Export artifact differs")
    archive = out / "original_export_artifact.zip"
    api.download(p["artifact_id"], archive)
    inventory = E.archive_inventory(archive, {"sha256":p["artifact_sha256"], "bytes":p["artifact_bytes"]})
    name = "x07-catalog-artifact-export.log"
    require(name in inventory, "Missing original export log")
    with zipfile.ZipFile(archive) as zipped: data = zipped.read(name)
    require(data and data.endswith(b"\n"), "Incomplete original export log")
    lines = data.splitlines(keepends=True)
    require(all(line.startswith(b"P196_RECOVERY_EXPORT_") and line.endswith(b"\n") and all(b < 128 for b in line) for line in lines), "Unexpected original log record")
    lo, hi = len(lines) * args.index // 32, len(lines) * (args.index + 1) // 32
    part = b"".join(lines[lo:hi])
    require(len(part) <= 1536 * 1024, "Log slice exceeds cap")
    receipt = {"schema":"p196-catalog-export-log-shard-v1", "status":"PASS_EXACT_COMPLETED_EXPORT_LOG_SLICE",
        "source_commit":p["source_commit"], "export_run_id":p["export_run_id"], "original_export_artifact_sha256":p["artifact_sha256"],
        "index":args.index, "count":32, "full_log_sha256":sha(data), "full_log_bytes":len(data), "full_log_lines":len(lines),
        "start_line":lo, "end_line":hi, "slice_sha256":sha(part), "slice_bytes":len(part),
        "catalog_invocations":0, "Lean_invocations":0, "test_invocations":0, "Git_writes":0}
    (out / "receipt.json").write_bytes(E.canonical(receipt))
    require(not subprocess.check_output(["git","status","--porcelain=v1","-z"], cwd=root), "Read-only slice changed checkout")
    record = json.dumps(receipt, sort_keys=True, separators=(",", ":"))
    print("P196_CATALOG_EXPORT_SHARD_HEADER " + record, flush=True)
    sys.stdout.buffer.write(part)
    sys.stdout.buffer.flush()
    print("P196_CATALOG_EXPORT_SHARD_END " + record, flush=True)
    return 0
if __name__ == "__main__": raise SystemExit(main())
