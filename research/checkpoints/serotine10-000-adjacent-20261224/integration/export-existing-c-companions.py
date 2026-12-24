#!/usr/bin/env python3
"""Export existing accepted generated-C companions without native invocations."""
from pathlib import Path
import hashlib, json, os, zipfile
root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine10-000-adjacent-20261224/integration"
manifest = json.loads((packet / "phase4-frozen-source-candidate.json").read_text())
toolchain = (root / "lean/lean-toolchain").read_text().strip()
modules = [
 "P196.Actual196NongrowthAdjacency.FullWordPath",
 "P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary",
 "P196.Actual196NongrowthAdjacency.Incoming1000NineExclusion",
 "P196.Actual196NongrowthAdjacency.Incoming1000Prefix",
 "P196.Actual196NongrowthAdjacency.IncomingNineParity",
 "P196.Actual196NongrowthAdjacency.NineRuns",
 "P196.Agent315Orbit196Residues.Orbit196Mod3",
 "P196.Drafts.D20261014CollisionMassCarryResponseMass.CarryResponseMass",
 "P196.Foundations.IncomingCarry",
]
def digest(data): return hashlib.sha256(data).hexdigest()
records = {}
archive = out / "r17-existing-c-companions.zip"
with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as bundle:
    for module in modules:
        wanted = manifest["modules"].get(module) or manifest["original_dependencies"][module]
        expected_key = wanted.get("canonical_replay_key") or wanted["original_accepted_replay_key"]
        stem = module.replace(".", "/")
        record = {"expected_source_sha256": wanted["source_sha256"], "expected_accepted_replay_key": expected_key}
        try:
            source = (root / wanted["source_path"]).read_bytes()
            obj = (root / ("lean/.lake/build/lib/lean/" + stem + ".olean")).read_bytes()
            trace = (root / ("lean/.lake/build/lib/lean/" + stem + ".trace")).read_bytes()
            key = digest(toolchain.encode() + obj + trace)
            record.update(source_sha256=digest(source), object_sha256=digest(obj), trace_sha256=digest(trace), canonical_replay_key=key)
            record["accepted_source_object_reused"] = digest(source) == wanted["source_sha256"] and key == expected_key
            record["files"] = {}
            for suffix in (".c", ".c.hash"):
                rel = "lean/.lake/build/ir/" + stem + suffix
                path = root / rel
                data = path.read_bytes()
                record["files"][rel] = {"sha256": digest(data), "bytes": len(data)}
                if record["accepted_source_object_reused"]:
                    bundle.writestr(rel, data)
            record["complete"] = record["accepted_source_object_reused"] and len(record["files"]) == 2
        except OSError as error:
            record.update(complete=False, error=str(error))
        records[module] = record
result = {"status": "complete" if all(x["complete"] for x in records.values()) else "partial",
          "purpose": "Original accepted generated-C companions requested by researcher74; no proof or target expansion",
          "native_commands": 0, "records": records, "archive_sha256": digest(archive.read_bytes())}
(out / "r17-existing-c-companions.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": result["status"], "requested_modules": len(modules),
                  "complete_modules": sum(x["complete"] for x in records.values()), "native_commands": 0}))
