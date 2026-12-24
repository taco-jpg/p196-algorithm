"""Validate published lift bytes and existing receipts; never invoke Lean."""
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
PUB = ROOT / "publication"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_record(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data), "sha256": sha(data)}


def read(path):
    return json.loads(path.read_text())


def audit_map(text, expected):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)
    matches = list(pattern.finditer(text))
    names = [m.group(1) for m in matches]
    need(len(names) == len(set(names)) and set(names) == set(expected), "Audit endpoint identity mismatch")
    cursor = 0
    result = {}
    for match in matches:
        need(not text[cursor:match.start()].strip(), "Unexpected audit output")
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        need(set(axioms) <= ALLOW, "Disallowed recorded axiom")
        result[match.group(1)] = axioms
        cursor = match.end()
    need(not text[cursor:].strip(), "Unexpected trailing audit output")
    return result


def recorded_target(folder, index, item, audit_source_present=True):
    path = folder / ("target-%d.json" % index)
    target = read(path)
    need(target["status"] == "passed" and target["stage"] == "complete", "Incomplete recorded target")
    need(target["module"] == item["module"] and target["source_sha256"] == item["source_sha256"] and
         target["object_sha256"] == item["object_sha256"], "Recorded target binding mismatch")
    for key in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay", "strict_object_and_replayed_object_identical"):
        need(target[key] is True, "Same-object evidence missing: " + key)
    stages = {}
    for key, label in (("build", "strict-build"), ("replay", "official-same-object-replay"),
                       ("endpoint_audit", "audit-imported-endpoints")):
        stage = target[key]
        log = folder / (label + "-%d.log" % index)
        need(stage["exit_code"] == 0 and not stage["wall_timeout"] and stage["status"] == "passed", "Recorded stage failed")
        need(sha(log.read_bytes()) == stage["log_sha256"], "Recorded stage log changed")
        command = stage["command"]
        if key == "replay":
            need(Path(command[0]).name == "lean4checker" and command[-1] == item["module"], "Replay command mismatch")
        else:
            need(Path(command[0]).name == "lean" and "-DwarningAsError=true" in command, "Non-strict recorded Lean command")
        standalone = folder / (label + "-%d.json" % index)
        if standalone.exists():
            need(read(standalone) == stage, "Standalone/nested stage receipts disagree")
        stages[key] = {"recorded_exit_code": 0, "log": file_record(log),
                       "seconds": stage["seconds"], "receipt_field": key}
    audit_log = folder / ("audit-imported-endpoints-%d.log" % index)
    parsed = audit_map(audit_log.read_text(), target["endpoints"])
    need(parsed == target["axioms"] == target["build_axioms"], "Recorded axiom maps disagree")
    if audit_source_present:
        source = folder / ("AuditTarget%d.lean.txt" % index)
        need(sha(source.read_bytes()) == target["audit_source_sha256"], "Imported audit source hash mismatch")
        need(re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M) == target["endpoints"], "Imported audit source endpoints differ")
    return {"receipt": file_record(path), "stages": stages, "endpoints": target["endpoints"], "axioms": parsed,
            "same_object_replay_recorded": True, "historical_audit_source_present": audit_source_present}, target


def main():
    provenance = read(ROOT / "PROVENANCE.json")
    files = []
    same_blob = 0
    for entry in provenance["entries"]:
        path = ROOT / entry["path"]
        data = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        need(len(data) == entry["bytes"] and blob == entry["blob"], "Published blob mismatch: " + entry["path"])
        same_blob += entry["original_commit_blob"] == blob
        files.append({**file_record(path), "git_blob": blob})
    manifest = read(PUB / "objects/manifest.json")
    original = read(ROOT / "ORIGINAL_OBJECT_MANIFEST.json")
    normalized = json.loads(json.dumps(manifest))
    for item in normalized.values():
        need(item["source_path"].endswith(".lean.txt"), "Unexpected snapshot source suffix")
        item["source_path"] = item["source_path"][:-4]
    need(normalized == original, "Object metadata changed beyond source snapshot suffix")
    modules = []
    for short, item in manifest.items():
        source = PUB / item["source_path"]
        encoded = PUB / item["object_path"]
        need(sha(source.read_bytes()) == item["source_sha256"], "Source hash mismatch")
        data = encoded.read_bytes()
        need(len(data) == item["encoding_bytes"] and sha(data) == item["encoding_sha256"], "Encoded object mismatch")
        compressed = base64.b64decode(data.strip(), validate=True)
        with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
            obj = stream.read(item["object_bytes"] + 1)
        need(len(obj) == item["object_bytes"] and sha(obj) == item["object_sha256"], "Decoded object mismatch")
        out = ROOT / "verified_objects" / (short + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        if out.exists():
            need(out.read_bytes() == obj, "Existing intake object differs")
        else:
            out.write_bytes(obj)
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", source.read_text(), re.M)
        modules.append({"module": item["module"], "source": file_record(source), "object": file_record(out), "imports": imports})
    projection = manifest["StationaryTripleProjection"]
    need(projection["source_sha256"] == provenance["expected_projection_source_sha256"] and
         projection["object_sha256"] == provenance["expected_projection_object_sha256"], "Pinned Projection differs")
    for short in ("StationaryTripleCycle", "StationaryTripleProjection"):
        existing = ROOT.parent / "P196/UniformSixRelaxationProbe" / short
        need(sha(existing.with_suffix(".lean").read_bytes()) == manifest[short]["source_sha256"], "Existing source closure differs")
        need(sha(existing.with_suffix(".olean").read_bytes()) == manifest[short]["object_sha256"], "Existing object closure differs")
    receipts = {}
    receipts["StationaryTripleCycle"], cycle = recorded_target(PUB / "evidence/prior", 0, manifest["StationaryTripleCycle"], False)
    for index, short in enumerate(("StationaryTriplePathLift", "StationaryTripleFiniteLift")):
        receipts[short], target = recorded_target(PUB / "evidence/attempt01", index, manifest[short])
        if index == 1:
            need(target["predecessor_objects"] == {manifest["StationaryTriplePathLift"]["module"]: manifest["StationaryTriplePathLift"]["object_sha256"]}, "Finite lift predecessor binding differs")
    projection_path = PUB / "evidence/projection_dependency/ACCEPTED.json"
    pr = read(projection_path)
    need(pr["status"] == "STRICT_BUILD_OFFICIAL_REPLAY_IMPORTED_AUDIT_PASS" and
         pr["source_sha256"] == projection["source_sha256"] and pr["object_sha256"] == projection["object_sha256"] and
         pr["object_unchanged_after_replay"] is True, "Projection acceptance binding differs")
    projection_stages = {}
    for key, relative in (("strict_build", "attempt03/strict-build.log"), ("replay", "official-replay.log"),
                          ("imported_audit", "imported-audit.log")):
        log = projection_path.parent / relative
        need(pr[key]["exit_code"] == 0 and sha(log.read_bytes()) == pr[key]["log_sha256"], "Projection stage evidence differs")
        projection_stages[key] = {"recorded_exit_code": 0, "log": file_record(log)}
    projection_endpoints = ["UniformSixRelaxationProbe.StationaryTripleProjection." + x for x in pr["endpoints"]]
    receipts["StationaryTripleProjection"] = {"receipt": file_record(projection_path), "stages": projection_stages,
        "endpoints": projection_endpoints, "axioms": audit_map((projection_path.parent / "imported-audit.log").read_text(), projection_endpoints),
        "same_object_replay_recorded": True}
    combined = read(PUB / "evidence/attempt01/strict-object-verification.json")
    need(combined["status"] == "passed" and combined["strict_objects_and_replayed_objects_identical"] is True, "Combined verification status differs")
    need(combined["compiler_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and
         combined["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f", "Recorded runtime identity differs")
    for item in modules:
        bound = combined["dependencies"].get(item["module"], combined["targets_bound"].get(item["module"]))
        need(bound["source_sha256"] == item["source"]["sha256"] and bound["imports"] == item["imports"], "Recorded import/source closure differs")
        if "object_sha256" in bound:
            need(bound["object_sha256"] == item["object"]["sha256"], "Recorded dependency object differs")
    first_path = ROOT.parent / "hosted/graph_gate_manifest.json"
    need(sha(first_path.read_bytes()) == "9b789751671281e5c9251a60e695eb45e823090aeb1ee40ed9683c4ffcd3c85d", "Frozen first-run manifest changed")
    first = read(first_path)
    need(not any("StationaryTriplePathLift" in x["module"] or "StationaryTripleFiniteLift" in x["module"]
                 for x in first["targets"] + first["accepted_dependencies"]), "Later lifts leaked into first-run plan")
    report = {"schema": "p196-researcher4-lift-intake-v1", "status": "RECOVERED_EXISTING_ACCEPTANCE_BYTES_AND_RECEIPTS_VALIDATED",
        "attribution": provenance["attribution"], "original_publication_commit": provenance["original_publication_commit"],
        "snapshot_commit": provenance["snapshot_commit"], "source_commit": provenance["source_commit"],
        "provenance": file_record(ROOT / "PROVENANCE.json"), "validated_published_files": len(files),
        "byte_identical_original_publication_blobs": same_blob,
        "metadata_changes": ["Object-manifest source paths gain .txt; all other object metadata identical.", "SOURCE_LOCATORS.json records unchanged source bytes."],
        "modules": modules, "recorded_acceptance": receipts, "recorded_audited_endpoint_count": sum(len(x["endpoints"]) for x in receipts.values()),
        "original_combined_verification": file_record(PUB / "evidence/attempt01/strict-object-verification.json"),
        "original_independent_review": file_record(PUB / "evidence/independent_review.json"),
        "runtime": {k: combined[k] for k in ("compiler_sha256", "checker_sha256", "checker_source_commit")},
        "first_run_manifest_sha256": sha(first_path.read_bytes()), "first_run_modules": len(first["targets"] + first["accepted_dependencies"]),
        "new_compilations": 0, "new_replays": 0, "new_imported_audits": 0, "graph_queries": 0,
        "branch_or_ref_changes": 0, "source_snapshots_activated": False,
        "historical_evidence_note": "The published prior Cycle packet includes its target receipt and all three raw logs, but omits its historical AuditTarget0 source file. Its already accepted source/object pair also matches the frozen first-run dependency exactly. No missing historical file was reconstructed.",
        "validation_script": file_record(Path(__file__)), "reproduction_command": "python -B hosted_later_finite_lift/validate_intake.py"}
    inventory = ROOT / "FILE_HASHES.json"
    inventory.write_text(json.dumps(files, indent=2) + "\n")
    report["published_file_inventory"] = file_record(inventory)
    out = ROOT / "INTAKE.json"
    out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "manifest": str(out), "manifest_sha256": sha(out.read_bytes()),
                      "modules": len(modules), "recorded_endpoints": report["recorded_audited_endpoint_count"], "new_native_gates": 0}))


if __name__ == "__main__":
    main()
