"""Bind actual completed-gate metadata into the excluded proposal; no network or gate execution."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise SystemExit(message)


def load(path):
    return json.loads(Path(path).read_text())


def main():
    root = Path(__file__).parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--template", type=Path, default=root / "INPUTS.template.json")
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--run-json", type=Path, required=True, help="Actual GitHub run metadata, not a hand-written summary")
    parser.add_argument("--fresh-main-base", required=True)
    parser.add_argument("--receipt-commit", required=True)
    parser.add_argument("--output", type=Path, default=root / "INPUTS.json")
    args = parser.parse_args()
    cfg = load(args.template)
    old = cfg["accepted21"]
    run = load(args.run_json)
    require(re.fullmatch(r"[0-9a-f]{40}", args.fresh_main_base) and re.fullmatch(r"[0-9a-f]{40}", args.receipt_commit), "Use full immutable commit identities.")
    require(run["id"] == old["run_id"] and run["head_sha"] == old["source_commit"], "Run identity differs.")
    require(run["status"] == "completed" and run["conclusion"] == "success", "The complete accepted21 workflow must have succeeded first.")
    require(run["event"] == "push" and run["head_branch"] == "research/494839-w20-window-profile"
            and run["path"].split("@", 1)[0] == ".github/workflows/research-w20-window-profile.yml", "Run provenance differs.")
    names = ("verification.json", "source_manifest.json", "cache-binding.json", "cohorts.json", "artifact.json", "artifact-source.json")
    files, values = {}, {}
    for name in names:
        raw = (args.evidence_dir / name).read_bytes()
        files[name] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                       "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
        values[name] = json.loads(raw)
    receipt, manifest, binding, record, artifact = (values[n] for n in
        ("verification.json", "source_manifest.json", "cache-binding.json", "artifact.json", "artifact-source.json"))
    require(receipt["status"] == "passed" and receipt["mode"] == "changed" and not receipt["errors"], "Canonical accepted21 receipt did not pass.")
    require(receipt["source_commit"] == old["source_commit"] == record["source_commit"] == artifact["source_commit"] == manifest["source_commit"], "Source identities differ.")
    require(record["run_id"] == run["id"] and record["run_attempt"] == run["run_attempt"], "Artifact attempt differs.")
    require(artifact["run_id"] == run["id"] and artifact["run_attempt"] == run["run_attempt"], "Bundle attempt differs.")
    expected_modules = {m for n in cfg["accepted_projects"] for m in cfg["projects"][n]["modules"]}
    require(set(receipt["requested_build_modules"]) == expected_modules and set(receipt["requested_audit_projects"]) == set(cfg["accepted_projects"]), "Accepted21 selection differs.")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(receipt["phases"][phase]["status"] == "passed" and not receipt["phases"][phase].get("errors", []), "Accepted21 phase failed: " + phase)
    require(receipt["phases"]["build"]["selected_module_count"] == 21 and receipt["phases"]["axioms"]["endpoint_entries_checked"] == 78,
            "Accepted21 canonical counts differ.")
    replay = receipt["phases"]["kernel_replay"]
    require(replay["module_count"] == 21 and replay["incomplete_count"] == 0 and set(replay["accepted_module_keys"]) == expected_modules,
            "Accepted21 official-replay coverage differs.")
    require(replay["accepted_unchanged_count"] + replay["requested_replay_count"] == 21, "Accepted21 replay totals differ.")
    for name in cfg["accepted_projects"]:
        require(binding["projects"][name] == cfg["projects"][name], "Accepted selected registry differs: " + name)
        audit = receipt["endpoint_audits"][name]
        require(set(audit["requested"]) == set(audit["observed_axioms"]) == set(cfg["projects"][name]["endpoints"]), "Accepted endpoint mapping differs.")
        require(all(set(xs) <= set(cfg["allowed_axioms"]) for xs in audit["observed_axioms"].values()), "Unapproved accepted21 axiom.")
    for path, pin in manifest["source_files"].items():
        require(cfg["source_files"][path]["sha256"] == pin["sha256"] and cfg["source_files"][path]["bytes"] == pin["bytes"], "Accepted selected source differs: " + path)
    require(set(artifact["objects"]) == expected_modules and {m: p["accepted_key"] for m, p in artifact["objects"].items()} == replay["accepted_module_keys"], "Artifact module keys differ.")
    for name, value in artifact["evidence_sha256"].items():
        require(files[name]["sha256"] == value, "Bundle evidence differs: " + name)
    require(artifact["artifact_name"] == record["artifact_name"] and artifact["archive_sha256"] == record["archive_sha256"], "Archive identity differs.")
    require(isinstance(record["artifact_id"], int) and record["artifact_id"] > 0
            and re.fullmatch(r"(?:sha256:)?[0-9a-f]{64}", record["artifact_digest"]), "Artifact ID/digest is missing.")
    old.update({key: record[key] for key in ("run_attempt", "artifact_id", "artifact_name", "artifact_digest", "archive_sha256")})
    old.update(receipt_commit=args.receipt_commit, files=files)
    cfg.update(fresh_main_base=args.fresh_main_base, ready=True,
               status="SOURCE BINDINGS FILLED; THIS IS NOT A NEW CANONICAL VERIFICATION RECEIPT")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(cfg, indent=2, sort_keys=True) + "\n")
    print(str(args.output))
    print("INPUTS_SHA256=" + hashlib.sha256(args.output.read_bytes()).hexdigest())
    print("No workflow, cache intake, compiler, checker, branch mutation or publication was executed.")


if __name__ == "__main__":
    main()
