#!/usr/bin/env python3
"""Recover actual accepted build products omitted by hidden-file upload filtering."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import time

CHECKPOINT = "research/checkpoints/serotine68-k1-parityflip"
SOURCE_COMMIT = "a820aaed07e4bd31dfc903f1cc07e55c4c4ee275"
RUN_SHA = "22fba357cf465b788b04d26e6bacbaf126d04ad6431f1348969f7c056b7a95ba"
CANONICAL_SHA = "003c53473452f83f1baccfdb9ea926c70bc195edddb513ababccbf22bb344b88"
CANONICAL_GZ_SHA = "93d52ffe7d4b16f1965af8a932afd4fcf24d795b0956ffebea65658f4d1a4680"
CACHE_KEY = "serotine68-centre-a820aaed07e4bd31dfc903f1cc07e55c4c4ee275-51660873981-1"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
NEW = {"P196.K1Finite.ParityFlipRows", "P196.K1Finite.CentreDisplacement"}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def read(path, maximum=64 << 20):
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + str(path))
    require(path.stat().st_size <= maximum, "Oversized file: " + str(path))
    return path.read_bytes()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    require(not output.exists(), "Use a fresh recovery evidence directory")
    output.mkdir(parents=True)
    receipt = {"status": "incomplete", "original_run": 51660873981,
               "original_source_commit": SOURCE_COMMIT, "cache_key": CACHE_KEY,
               "new_lean_builds": 0, "new_kernel_replays": 0,
               "reason": "Original upload excluded .lake paths; recover exact already accepted products",
               "files": {}, "started_unix": time.time()}
    try:
        receipt["recovery_commit"] = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True, timeout=10).strip()
        prior = repo / CHECKPOINT / "attempts/ci51660873981"
        raw_run = read(prior / "run.json", 1 << 20)
        compressed = read(prior / "canonical.json.gz", 1 << 20)
        require(sha(raw_run) == RUN_SHA and sha(compressed) == CANONICAL_GZ_SHA,
                "Original actual proof evidence identity differs")
        raw_canonical = gzip.decompress(compressed)
        require(len(raw_canonical) == 804919 and sha(raw_canonical) == CANONICAL_SHA,
                "Original canonical report identity differs")
        run, canonical = json.loads(raw_run), json.loads(raw_canonical)
        require(run["status"] == "passed" and not run["errors"]
                and run["source_commit"] == SOURCE_COMMIT, "Original proof gate did not pass")
        require(canonical["status"] == "passed" and not canonical["errors"]
                and canonical["source_commit"] == SOURCE_COMMIT
                and set(canonical["requested_build_modules"]) == NEW
                and canonical["requested_audit_projects"] == ["K1CentreAlignment"],
                "Original canonical gate scope differs")
        require(canonical["phases"]["axioms"]["endpoint_entries_checked"] == 20
                and canonical["phases"]["kernel_replay"]["module_count"] == 2
                and canonical["phases"]["kernel_replay"]["incomplete_count"] == 0,
                "Original canonical gate is incomplete")
        for name, stage in run["stages"].items():
            require(stage["status"] == "passed" and stage["returncode"] == 0
                    and not stage["wall_timeout"] and not stage["interrupted"],
                    "Original stage did not pass: " + name)
            log = read(prior / stage["log"], 2 << 20)
            require(sha(log) == stage["log_sha256"] and len(log) == stage["log_bytes"],
                    "Original raw stage log differs: " + name)
            target = output / "original" / stage["log"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(log)
        require(read(repo / "lean/lean-toolchain").decode().strip() == TOOLCHAIN, "Wrong toolchain")
        keys = dict(run["dependency_acceptance"]["accepted_module_keys"])
        keys.update(canonical["phases"]["kernel_replay"]["accepted_module_keys"])
        require(len(keys) == 6 and set(keys) == set(run["source_sha256"]), "Wrong six-module scope")
        ledger = json.loads(read(repo / "lean/.lake/kernel-replay-ok.json", 1 << 20))
        for module, accepted in keys.items():
            stem = module.replace(".", "/")
            source = read(repo / "lean" / (stem + ".lean"))
            obj = read(repo / "lean/.lake/build/lib/lean" / (stem + ".olean"))
            trace = read(repo / "lean/.lake/build/lib/lean" / (stem + ".trace"))
            require(sha(source) == run["source_sha256"][module]
                    == canonical["source_modules_sha256"][module], "Accepted source differs: " + module)
            require(sha(TOOLCHAIN.encode() + obj + trace) == accepted == ledger.get(module),
                    "Accepted source/object/trace/ledger binding differs: " + module)
            for suffix, raw in ((".olean", obj), (".trace", trace)):
                pin = run["objects_at_end"][module][suffix]
                require(sha(raw) == pin["sha256"] and len(raw) == pin["bytes"],
                        "Actually replayed object differs: " + module)
        require(len(run["retained_files"]) == 55, "Unexpected original retained-file scope")
        for relative, pin in run["retained_files"].items():
            path = repo / relative
            require(path.resolve().is_relative_to(repo), "Source path escapes repository")
            raw = read(path)
            require(sha(raw) == pin["sha256"] and len(raw) == pin["bytes"],
                    "Actual retained build facet differs: " + relative)
            safe_relative = relative.replace("/.lake/", "/lake/")
            target = output / "files" / safe_relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            require(target.read_bytes() == raw, "Recovery write differs: " + relative)
            receipt["files"][relative] = {"artifact_path": str(target.relative_to(output)),
                                          "bytes": len(raw), "sha256": sha(raw)}
        (output / "original/run.json").write_bytes(raw_run)
        (output / "original/canonical.json").write_bytes(raw_canonical)
        receipt.update(status="passed", accepted_module_keys=keys,
                       original_run_sha256=RUN_SHA, original_canonical_sha256=CANONICAL_SHA)
    except BaseException as exc:
        receipt.update(status="failed", error=type(exc).__name__ + ": " + str(exc))
    receipt["finished_unix"] = time.time()
    (output / "recovery.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "files": len(receipt["files"]),
                      "error": receipt.get("error"), "native_proof_commands": 0}))
    return 0 if receipt["status"] == "passed" else 1

if __name__ == "__main__":
    raise SystemExit(main())
