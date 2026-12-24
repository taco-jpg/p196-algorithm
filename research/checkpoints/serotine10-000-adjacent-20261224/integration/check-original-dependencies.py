#!/usr/bin/env python3
"""Bind unchanged original imports to their real accepted object/trace keys."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, zipfile
root = Path.cwd()
manifest = json.loads((root / "research/checkpoints/serotine10-000-adjacent-20261224/integration/phase4-frozen-source-candidate.json").read_text())
out = Path(os.environ["RUNNER_TEMP"])
toolchain = (root / "lean/lean-toolchain").read_text().strip()
ledger = json.loads((root / "lean/.lake/kernel-replay-ok.json").read_text())
records = {}
failures = []
archive = out / "r17-original-dependency-products.zip"
with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as bundle:
    for module, row in sorted(manifest["original_dependencies"].items()):
        source = root / row["source_path"]
        stem = root / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        record = {"source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "original_accepted_replay_key": row["original_accepted_replay_key"]}
        try:
            obj = Path(str(stem) + ".olean").read_bytes()
            trace = Path(str(stem) + ".trace").read_bytes()
            key = hashlib.sha256(toolchain.encode() + obj + trace).hexdigest()
            record.update({"object_sha256": hashlib.sha256(obj).hexdigest(), "trace_sha256": hashlib.sha256(trace).hexdigest(), "canonical_replay_key": key, "matches_original_full_report": key == row["original_accepted_replay_key"], "matches_restored_canonical_ledger": ledger.get(module) == key})
            record["accepted"] = record["source_sha256"] == row["source_sha256"] and (record["matches_original_full_report"] or record["matches_restored_canonical_ledger"])
            bundle.write(source, str(source.relative_to(root)))
            for suffix in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"):
                artifact = Path(str(stem) + suffix)
                if artifact.is_file():
                    bundle.write(artifact, str(artifact.relative_to(root)))
        except OSError as error:
            record.update({"accepted": False, "error": str(error)})
        if not record["accepted"]:
            failures.append(module)
        records[module] = record
report = {"status": "passed" if not failures else "failed", "source_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(), "toolchain": toolchain, "prior_full_report": manifest["original_report"], "records": records, "unaccepted_modules": failures, "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(), "native_commands_performed_by_this_check": 0, "ledger_modified": False}
(out / "r17-original-dependency-bindings.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": report["status"], "original_imports": len(records), "unaccepted_modules": failures}))
sys.exit(bool(failures))

