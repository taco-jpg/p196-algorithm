#!/usr/bin/env python3
"""Archive the saved B9 guard intersection and its exact executed sources."""
import argparse
import hashlib
import json
import os
import zipfile
from pathlib import Path

def record(path, data):
    return {
        "path": path, "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def main():
    here = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directory", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--repo-root", type=Path, default=here.parents[3])
    p.add_argument("--worker-log", type=Path)
    p.add_argument("--workflow", default=".github/workflows/direct196-b9-guard-e764.yml")
    a = p.parse_args()
    if a.out.exists():
        raise SystemExit("Archive exists; do not overwrite retained evidence")
    if a.out.resolve().is_relative_to(a.directory.resolve()):
        raise SystemExit("Archive output must be outside the evidence directory")
    a.directory.mkdir(parents=True, exist_ok=True)
    guard = json.loads((here / "FwdW3_guard.json").read_text())
    paths = [here / name for name in (
        "guard_b_depth9.py", "seal_b_guard.py", "FwdW3_guard.json",
        "B9_GUARD.md", "continue_length_filtered.py",
        "longcompatible_nfa.py", "nfa_quotient.py")]
    paths += [a.repo_root / "lean/P196/Direct196Overflow" / (name + ".lean")
              for name in ("RegularInverse", "RegularQuotient",
                           "RegularLengthFilter", "RegularPrefixGuard",
                           "ForwardPrefix", "ZeroGapBSecond")]
    paths += [a.repo_root / name for name in guard["source_pins"]]
    paths.append(a.repo_root / a.workflow)
    sources = []
    for path in paths:
        data = path.read_bytes()
        relative = path.resolve().relative_to(a.repo_root.resolve())
        dest = a.directory / "SOURCE" / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        sources.append(record(relative.as_posix(), data))
    if a.worker_log is not None and a.worker_log.exists():
        (a.directory / "worker_stdout.log").write_bytes(a.worker_log.read_bytes())
    status_path = a.directory / "STATUS.json"
    status = json.loads(status_path.read_text()) if status_path.exists() else {
        "status": "NO_COMPLETED_STATUS_RECEIPT",
        "scope": "Inspect retained files and the job log; no mathematical result inferred.",
    }
    files = [
        record(path.relative_to(a.directory).as_posix(), path.read_bytes())
        for path in sorted(a.directory.rglob("*"))
        if path.is_file() and path != a.directory / "MANIFEST.json"
    ]
    manifest = {
        "status": "COMPUTATIONAL_EVIDENCE_ONLY",
        "checkout": os.environ.get("GITHUB_SHA"),
        "operation": "FwdW3 source-guard intersection of COMPLETE saved B depth9 NFA",
        "inverse_generation_permitted": False,
        "source_files": sources, "files": files, "worker_status": status,
        "original_artifact": {
            "repository_path": "research/checkpoints/direct196-overflow-e764/symbolic/length_filtered_original_artifact.zip",
            "git_blob": "b4bb649afb33fd2337be46e06757e414aa044766",
            "sha256": "45c3df9e778c931e6b509697e93add9945ae39f3caf3775b873f123657b2b954",
            "selected_inputs": "Exact B9 NFA, quotient certificate and B status are retained by the worker.",
        },
        "formal_scope": "Generic Lean guard/quotient contracts are retained as source. Numerical tables are not Lean-certified instances. A RUNNING or missing receipt remains incomplete.",
        "ordinary_scope": "The guard requires the same actual canonical source at ordinary time>=100. No short-boundary, full-B, earlier-time, or P196 conclusion is inferred.",
    }
    raw = (json.dumps(manifest, indent=2) + "\n").encode()
    (a.directory / "MANIFEST.json").write_bytes(raw)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(a.out, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for path in sorted(a.directory.rglob("*")):
            if path.is_file():
                info = zipfile.ZipInfo(
                    path.relative_to(a.directory).as_posix(), (2020, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                z.writestr(info, path.read_bytes())
    packed = a.out.read_bytes()
    print(json.dumps({
        "archive": str(a.out), "bytes": len(packed),
        "sha256": hashlib.sha256(packed).hexdigest(),
        "manifest_sha256": hashlib.sha256(raw).hexdigest(),
        "worker_status": status["status"],
        "source_commit": os.environ.get("GITHUB_SHA"),
    }))

if __name__ == "__main__":
    main()
