#!/usr/bin/env python3
"""Copy genuine Lake auxiliary files from an already accepted owner cache."""
import argparse
import hashlib
import importlib.util
import json
import shutil
import subprocess
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = Path.cwd()
    plan = json.loads(args.plan.read_text())
    helper_path = Path(__file__).with_name("accepted_object_transfer.py")
    require(sha(helper_path) == plan["helper_sha256"], "Transfer helper pin differs")
    spec = importlib.util.spec_from_file_location("accepted_transfer", helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    require(not args.output.exists(), "Use a fresh export directory")
    args.output.mkdir(parents=True)
    record = {"schema": "p196-source-bound-lake-auxiliary-supplement-v1",
              "status": "STARTED", "lean_invocations": 0, "solver_calls": 0,
              "new_proof_acceptance": False, "cache_key": plan["required_cache_key"],
              "llvm_backend_probe_performed": False,
              "bc_retention_policy": "Copy existing .bc and .bc.hash; never generate them.",
              "accepted_source_base": plan["accepted_source_base"],
              "export_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
              "plan_sha256": sha(args.plan), "exporter_sha256": sha(Path(__file__)),
              "modules": [], "unavailable_optional": []}
    try:
        for group in plan["groups"]:
            try:
                toolchain, loaded = helper.load_groups(root, {"accepted_dependency_receipts": [group]})
            except (ValueError, OSError) as error:
                if group["required"]:
                    raise
                record["unavailable_optional"].append({"group": group["id"], "reason": str(error)})
                continue
            for expected in group["required_modules"]:
                module = expected["module"]
                try:
                    paths = helper.object_paths(root, module)
                    trace = paths[".trace"] if paths[".trace"].exists() else None
                    require(paths[".olean"].is_file(), "Missing accepted object")
                    key = helper.replay_key(toolchain, paths[".olean"], trace)
                    require(key == expected["accepted_key"], "Cached accepted fingerprint differs")
                    rel = module.replace(".", "/")
                    mandatory = [Path("lean/.lake/build/lib/lean") / (rel + ".ilean"),
                                 Path("lean/.lake/build/ir") / (rel + ".c")]
                    optional = [Path("lean/.lake/build/lib/lean") / (rel + ext)
                                for ext in (".olean.hash", ".ilean.hash")]
                    optional += [Path("lean/.lake/build/ir") / (rel + ext)
                                 for ext in (".c.hash", ".bc", ".bc.hash")]
                    require(all((root / p).is_file() for p in mandatory),
                            "Genuine .ilean or generated .c is absent")
                    row = {"module": module, "source_sha256": expected["source_sha256"],
                           "accepted_key": key, "primary_report_sha256": group["report_sha256"],
                           "primary_source_commit": group["source_commit"],
                           "olean_sha256": sha(paths[".olean"]),
                           "trace_sha256": sha(trace) if trace is not None else None,
                           "files": []}
                    for relative in mandatory + [p for p in optional if (root / p).is_file()]:
                        source = root / relative
                        payload = Path("files") / relative
                        target = args.output / payload
                        target.parent.mkdir(parents=True, exist_ok=True)
                        before = sha(source)
                        shutil.copyfile(source, target)
                        require(sha(target) == before == sha(source), "Auxiliary file changed during export")
                        row["files"].append({"cache_path": relative.as_posix(),
                                             "artifact_member": payload.as_posix(),
                                             "sha256": before, "bytes": target.stat().st_size})
                    require(helper.replay_key(toolchain, paths[".olean"], trace) == key,
                            "Accepted fingerprint changed during export")
                    source = root / "lean" / (rel + ".lean")
                    require(sha(source) == expected["source_sha256"], "Source changed during export")
                    record["modules"].append(row)
                except (ValueError, OSError) as error:
                    if group["required"]:
                        raise
                    record["unavailable_optional"].append({"module": module, "reason": str(error)})
        record["toolchain"] = (root / "lean/lean-toolchain").read_text().strip()
        record["toolchain_sha256"] = sha(root / "lean/lean-toolchain")
        record["status"] = "PASS_REQUIRED_ACCEPTED_AUXILIARIES_EXPORTED"
    except Exception as error:
        record["status"] = "FAILED_OR_INCOMPLETE"
        record["error"] = str(error)
        raise
    finally:
        (args.output / "supplement_manifest.json").write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps({"status": record["status"], "modules": len(record["modules"]),
                          "unavailable_optional": len(record["unavailable_optional"])}))

if __name__ == "__main__":
    main()
