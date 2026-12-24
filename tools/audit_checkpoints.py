#!/usr/bin/env python3
"""Validate retained checkpoint manifest files and resolve frozen-source provenance.

Checks byte counts, file digests and declared result paths without rerunning
scientific searches. Historical absolute paths are mapped only to a retained
same-name file whose digest matches. --verify-generated also runs the existing,
small deterministic three-cell witness checker (it writes no generated files).
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "docs/audit"
GENERATED_MANIFEST = "calculation/decimal_frontier/lattice_kinks/agent3_threecell_boolean/manifest.json"


def run(verify_generated=False):
    raw = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT).decode().split("\0")
    deleted = set(subprocess.check_output(["git", "ls-files", "--deleted", "-z"], cwd=ROOT).decode().split("\0"))
    # The generated audit is an output, not another research manifest. Excluding
    # it explicitly keeps this gate valid after the audit itself is committed.
    own_output = "docs/audit/checkpoint_audit.json"
    inventory = sorted({p for p in raw if p and p not in deleted and p != own_output})
    paths = [p for p in inventory if p.endswith(".json") and "manifest" in Path(p).name]
    rows = []
    manifests = []
    generated = []
    previous_path = DATA / "checkpoint_audit.json"
    previous = json.loads(previous_path.read_text()) if previous_path.exists() else {}

    # JSONL fixtures must remain machine-readable; a plain human summary on the
    # last line previously made two otherwise valid N21 traces fail parsing.
    structured_counts = Counter()
    structured_errors = []
    for name in inventory:
        extension = Path(name).suffix.lower()
        if extension not in {".json", ".jsonl"}:
            continue
        line_number = None
        try:
            with (ROOT / name).open(encoding="utf-8") as handle:
                if extension == ".json":
                    json.load(handle)
                else:
                    for line_number, line in enumerate(handle, 1):
                        if line.strip():
                            json.loads(line)
            structured_counts[extension] += 1
        except (ValueError, UnicodeError, OSError) as error:
            structured_errors.append({"path": name, "line": line_number, "error": str(error)})

    def check(manifest, target, expected=None, expected_bytes=None, historical=None, role="file", snapshot=None):
        source = ROOT / manifest
        candidate = source.parent / target
        if target.startswith(("calculation/", "lean/", "reports/", "results/", "docs/", "tools/")):
            candidate = ROOT / target
        row = {"manifest": manifest, "declared_path": historical or target, "role": role}
        if not candidate.is_file():
            row.update(status="missing", resolved_path=str(candidate.relative_to(ROOT)) if candidate.is_relative_to(ROOT) else "", detail="Declared result or retained source is absent.")
        else:
            raw = candidate.read_bytes()
            row.update(resolved_path=candidate.relative_to(ROOT).as_posix(), bytes=len(raw))
            if expected:
                digest = hashlib.sha256(raw).hexdigest()
                row.update(expected_sha256=expected, actual_sha256=digest)
            if expected_bytes is not None:
                row["expected_bytes"] = expected_bytes
            if expected and row["actual_sha256"] != expected:
                row.update(status="digest-mismatch", detail="Original manifest preserved; current bytes differ.")
            elif expected_bytes is not None and len(raw) != expected_bytes:
                row.update(status="size-mismatch", detail="Original manifest preserved; current byte count differs.")
            else:
                row["status"] = "verified-historical-map" if historical else ("verified" if expected else "present")
            # A source-bound manifest records its verified revision. Later
            # helper additions must not rewrite that historical fingerprint
            # or silently turn it into a current-source receipt.
            if (row["status"] in {"digest-mismatch", "size-mismatch"}
                    and expected and isinstance(snapshot, str)
                    and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                snapshot_path = candidate.relative_to(ROOT).as_posix()
                saved = subprocess.run(["git", "show", snapshot + ":" + snapshot_path],
                                       cwd=ROOT, capture_output=True)
                if saved.returncode == 0:
                    saved_digest = hashlib.sha256(saved.stdout).hexdigest()
                    if (saved_digest == expected
                            and (expected_bytes is None or len(saved.stdout) == expected_bytes)):
                        blob = hashlib.sha1(b"blob " + str(len(saved.stdout)).encode() + b"\0" + saved.stdout).hexdigest()
                        row.update(status="verified-historical-git", snapshot_commit=snapshot,
                                   snapshot_path=snapshot_path, snapshot_bytes=len(saved.stdout),
                                   snapshot_sha256=saved_digest, snapshot_git_blob_sha1=blob,
                                   detail="The pinned verified Git source matches the original manifest; the separately recorded current bytes differ. This validates historical identity, not current compilation.")
                else:
                    row["detail"] = ("Current bytes differ and the manifest's pinned verified Git source is unavailable. "
                                     "Fetch that exact source revision before checking this historical snapshot.")
        rows.append(row)

    for name in paths:
        value = json.loads((ROOT / name).read_text())
        if name == "lean/lake-manifest.json":
            manifests.append({"path": name, "schema": "Lake dependency configuration", "status": "parsed", "note": "No research-file hashes; Lean build audit owns dependency validation."})
            continue
        if name == "docs/audit/lean_input_manifest.json":
            identities = value.get("input_git_blob_sha1", {})
            valid = (isinstance(identities, dict) and value.get("input_count") == len(identities)
                     and all(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{40}", digest)
                             for digest in identities.values())
                     and (ROOT / "tools/check_lean_evidence.py").is_file())
            manifests.append({"path": name, "schema": "historical Lean input Git-blob identities",
                              "status": "parsed-delegated" if valid else "needs-schema-review",
                              "input_count": len(identities), "validator": "tools/check_lean_evidence.py",
                              "note": "Exact mathematical input identity is checked by the maintained Lean evidence gate; this checkpoint gate validates the schema without duplicating that whole-tree check or claiming a new build."})
            continue
        if name == GENERATED_MANIFEST:
            entry = {"manifest": name, "status": "generated-not-rerun", "keys": sorted(value), "command": "python3 calculation/decimal_frontier/lattice_kinks/agent3_threecell_boolean/verify.py", "note": "These are hashes of deterministic generated JSON objects, not missing committed files."}
            inputs = {str((Path(name).parent / f).as_posix()): hashlib.sha256((ROOT / Path(name).parent / f).read_bytes()).hexdigest() for f in ("verify.py", "model.py", "lat2.txt", "counterexample.json", "manifest.json")}
            entry["input_sha256"] = inputs
            if verify_generated:
                proc = subprocess.run(["python3", str(ROOT / "calculation/decimal_frontier/lattice_kinks/agent3_threecell_boolean/verify.py")], cwd=ROOT, capture_output=True, text=True, timeout=180)
                entry.update(status="verified" if proc.returncode == 0 else "failed", exit_code=proc.returncode, output=proc.stdout + proc.stderr)
            else:
                old = next((x for x in previous.get("generated_objects", []) if x.get("manifest") == name), {})
                if old.get("status") in {"verified", "verified-cached"} and old.get("input_sha256") == inputs:
                    entry.update(status="verified-cached", exit_code=old["exit_code"], output=old["output"], note="Earlier successful deterministic check reused only because every source/data/manifest SHA-256 still matches; this is not a fresh rerun.")
            generated.append(entry)
            manifests.append({"path": name, "schema": "generated witness hashes", "status": entry["status"]})
            continue
        if isinstance(value, list) and all(isinstance(row, dict) and "sha256" in row for row in value):
            for row in value:
                old = row.get("frozen", row.get("source", ""))
                check(name, Path(old).name, row["sha256"], row.get("bytes"), old)
            schema = "historical absolute frozen paths"
        elif isinstance(value, dict) and isinstance(value.get("files"), dict):
            for target, row in value["files"].items():
                check(name, target, row.get("sha256"), row.get("bytes"))
            schema = "relative file hash map"
        elif isinstance(value, dict) and isinstance(value.get("files"), list):
            for row in value["files"]:
                check(name, row["path"], row.get("sha256"), row.get("bytes"))
            schema = "repository file hash list"
        elif (isinstance(value, dict) and isinstance(value.get("source_files"), dict)
              and value["source_files"]
              and all(isinstance(row, dict) and isinstance(row.get("sha256"), str)
                      and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                      for row in value["source_files"].values())):
            for target, row in value["source_files"].items():
                check(name, target, row["sha256"], row.get("bytes"), role="source",
                      snapshot=value.get("source_commit"))
            schema = "source file identity map"
        elif (isinstance(value, dict) and isinstance(value.get("sources"), dict)
              and value["sources"]
              and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                      and isinstance(row.get("sha256"), str)
                      and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                      for row in value["sources"].values())):
            for label, row in value["sources"].items():
                check(name, row["path"], row["sha256"], row.get("bytes"), role="named-source:" + label,
                      snapshot=value.get("verified_source_commit"))
            schema = "named source identity map"
        elif name == "reports/research/W20Joint44/precompile-manifest.json":
            # The original generator used scratch names. Retain that manifest
            # and validate the exact emitted source and frozen input now kept
            # in the published package; no generation or compilation occurs.
            check(name, "lean/P196/W20ScalarT240/Row239JointCertificate.lean",
                  value["source_sha256"], historical=value["source"], role="generated-source")
            check(name, "input-row239.json", value["input_sha256"],
                  historical="row239-certificate.json", role="frozen-input")
            schema = "historical precompile source and frozen input"
        elif name == "research/checkpoints/494839-w20-reset-reuse/manifest.json":
            targets = {
                "P196/EvenPeriodAffineReset/Core.lean": "Core.lean.txt",
                "P196/W20ScalarT240/PhaseCharge.lean": "PhaseCharge.lean.txt",
                "PhaseCharge.original.lean": "../494839-w20-charge/PhaseCharge.lean.txt",
            }
            declared = {key for key, digest in value.items()
                        if isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)}
            if declared == set(targets):
                for target, retained in targets.items():
                    check(name, retained, value[target], historical=target, role="retained-draft-source")
                schema = "historical reset replacement and original source identities"
            else:
                schema = "unsupported"
        elif name == "research/checkpoints/494839-w20-support/manifest.json":
            check(name, "ChargeSupport.lean.txt", value["source_sha256"], role="retained-draft-source")
            check(name, "Paths.lean.txt", value["paths_source_sha256"], role="retained-established-dependency")
            check(name, value["phase_charge_source"], role="current-dependency-path")
            schema = "historical row-support source and established dependency"
        elif name == "reports/research/W20ScalarT240PhaseMass/isolated-manifest.json":
            # Original names are ZIP members; the final key is a fingerprint
            # of a separate dependency archive. Preserve the source manifest.
            review = json.loads((ROOT / Path(name).parent / "source-review.json").read_text())
            snapshot = review.get("original_commit", "")
            if (not re.fullmatch(r"[0-9a-f]{40}", snapshot)
                    or not all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
                               for v in value.values())):
                schema = "unsupported"
            else:
                prefix = "research/checkpoints/4363-w20-t240/receipts/"
                archive_path = prefix + "phase-mass-verified.zip"
                saved = subprocess.run(["git", "show", snapshot + ":" + archive_path], cwd=ROOT, capture_output=True)
                archive = None
                if saved.returncode == 0:
                    try:
                        archive = zipfile.ZipFile(io.BytesIO(saved.stdout))
                    except zipfile.BadZipFile:
                        pass
                declared = {k: v for k, v in value.items() if k != "base_closure_archive_sha256"}
                declared["phase-mass-manifest.json"] = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                for target, expected in declared.items():
                    row = {"manifest": name, "declared_path": target, "role": "historical-archive-member",
                           "snapshot_commit": snapshot, "snapshot_path": archive_path, "archive_member": target,
                           "expected_sha256": expected, "resolved_path": ""}
                    if archive is None or target not in archive.namelist():
                        row.update(status="missing", detail="Fetch the pinned original commit; its declared historical ZIP member must be present.")
                    else:
                        payload = archive.read(target)
                        digest = hashlib.sha256(payload).hexdigest()
                        row.update(bytes=len(payload), actual_sha256=digest,
                                   archive_sha256=hashlib.sha256(saved.stdout).hexdigest(),
                                   status="verified-historical-archive" if digest == expected else "digest-mismatch",
                                   detail="Exact member read from a pinned Git archive; historical byte identity is not a current build receipt.")
                    rows.append(row)
                if archive is not None:
                    archive.close()
                dependency_path = prefix + "mass-verified-closure.zip"
                dependency = subprocess.run(["git", "show", snapshot + ":" + dependency_path], cwd=ROOT, capture_output=True)
                expected = value["base_closure_archive_sha256"]
                digest = hashlib.sha256(dependency.stdout).hexdigest()
                rows.append({"manifest": name, "declared_path": "base_closure_archive_sha256",
                             "role": "historical-dependency-archive", "snapshot_commit": snapshot,
                             "snapshot_path": dependency_path, "resolved_path": "",
                             "expected_sha256": expected, "actual_sha256": digest,
                             "bytes": len(dependency.stdout),
                             "status": "missing" if dependency.returncode else ("verified-historical-git" if digest == expected else "digest-mismatch"),
                             "detail": "Dependency fingerprint checked against its exact pinned Git archive; no code is executed."})
                for original, retained in {"PhaseMass.lean": "OriginalPhaseMass.lean.txt",
                                           "phase-mass-verification.json": "isolated-verification.json",
                                           "phase-mass-export.json": "phase-mass-export.json"}.items():
                    check(name, retained, value[original], role="retained-isolated-copy")
                schema = "pinned historical archive members and dependency fingerprint"
        elif isinstance(value, dict) and value and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v) for v in value.values()):
            for target, digest in value.items():
                check(name, target, digest)
            schema = "relative digest map"
        elif isinstance(value, dict) and isinstance(value.get("runs"), list):
            for row in value["runs"]:
                if "source" in row:
                    check(name, row["source"], row.get("source_sha256"), role="source")
                for key in ("file", "results"):
                    if key in row:
                        check(name, row[key], role="recorded-result")
                        if key == "results" and "results_key" in row and rows[-1]["status"] == "present":
                            retained = json.loads((ROOT / rows[-1]["resolved_path"]).read_text())
                            rows[-1]["json_key"] = row["results_key"]
                            rows[-1]["role"] = "recorded-result-member"
                            if row["results_key"] not in retained:
                                rows[-1].update(status="missing", detail="Consolidated result file exists, but the declared member is absent.")
            for target in value.get("prior_art", []):
                check(name, target, role="prior-art")
            schema = "run provenance and result paths"
        else:
            schema = "unsupported"
        manifests.append({"path": name, "schema": schema, "status": "inspected" if schema != "unsupported" else "needs-schema-review"})

    # Cross-check the recent checkpoint's stated model totals against its lane
    # summaries. These arithmetic checks preserve the distinct search predicates.
    checkpoint = ROOT / "calculation/new_structures/X07RenewalSearch20261221/checkpoint.json"
    summary_checks = []
    if checkpoint.exists():
        value = json.loads(checkpoint.read_text())
        a = value["lane_summaries"]["research_synthesis"]
        b = value["lane_summaries"]["research_ancestry"]
        total = value["overall_synthesis_summary"]
        tests = {
            "models": (a["decimal_cases"] + b["constructive_cases"], total["models"]),
            "scoped_unsat": (a["unsat_scoped_cases"] + b["outcomes"]["UNSAT"], total["narrow_unsat"]),
            "unknown_timeouts": (a["unknown_timeout_cases"] + b["outcomes"]["UNKNOWN"], total["unknown_timeouts"]),
        }
        for key, (actual, recorded) in tests.items():
            summary_checks.append({"checkpoint": checkpoint.relative_to(ROOT).as_posix(), "field": key, "sum_of_lanes": actual, "recorded": recorded, "status": "consistent" if actual == recorded else "inconsistent"})

    failures = sum(row["status"] in {"missing", "digest-mismatch", "size-mismatch"} for row in rows)
    # A stale or absent generated-object receipt is not a passing manifest.
    # Require its existing deterministic checker to be run explicitly instead
    # of allowing changed inputs to inherit a green checkpoint gate.
    failures += sum(row["status"] in {"needs-schema-review", "failed", "generated-not-rerun"} for row in manifests)
    failures += sum(row["status"] == "inconsistent" for row in summary_checks)
    failures += len(structured_errors)
    return {"schema_version": 1, "scope": "All tracked and nonignored JSON research manifests, retained source/result paths and declared file hashes; generated-object hashes separately identified. All JSON and JSONL data also receive a syntax check, excluding this generated audit itself.", "manifest_count": len(manifests), "file_record_count": len(rows), "status_counts": dict(sorted(Counter(row["status"] for row in rows).items())), "failure_count": failures, "manifests": manifests, "records": rows, "generated_objects": generated, "summary_checks": summary_checks, "structured_data": {"parsed_file_counts": dict(sorted(structured_counts.items())), "errors": structured_errors}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verify-generated", action="store_true")
    args = parser.parse_args()
    result = run(args.verify_generated)
    if args.write:
        DATA.mkdir(parents=True, exist_ok=True)
        (DATA / "checkpoint_audit.json").write_text(json.dumps(result, indent=2) + "\n")
        buffer = io.StringIO()
        writer = csv.DictWriter(buffer, ["manifest", "declared_path", "resolved_path", "sha256", "status"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in result["records"]:
            if row["status"] == "verified-historical-map":
                writer.writerow({"manifest": row["manifest"], "declared_path": row["declared_path"], "resolved_path": row["resolved_path"], "sha256": row["actual_sha256"], "status": row["status"]})
        (DATA / "frozen_source_map.tsv").write_text(buffer.getvalue())
    print(f"Manifests: {result['manifest_count']}; file records: {result['file_record_count']}; failures: {result['failure_count']}")
    print(json.dumps(result["status_counts"], sort_keys=True))
    print("Structured data: " + json.dumps(result["structured_data"]["parsed_file_counts"], sort_keys=True))
    for row in result["structured_data"]["errors"]:
        print(f"{row['path']}:{row['line'] or ''}: structured-data parse error: {row['error']}")
    for row in result["manifests"]:
        if row["status"] == "generated-not-rerun":
            print(f"{row['path']}: generated-object receipt is absent or stale; rerun with --write --verify-generated")
    for row in result["records"]:
        if row["status"] in {"missing", "digest-mismatch", "size-mismatch"}:
            print(f"{row['manifest']}: {row['status']}: {row['declared_path']}")
    return 1 if result["failure_count"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
