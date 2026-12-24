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
# Exact pre-repair source retained in Git; this is not a compilation receipt.
COMPACT21_RECOVERY_SOURCE = "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"
STRICT_PACKET_SCHEMAS = {
    "p196-labelled21-query-source-manifest-v1",
    "p196-labelled21-query-assignments-publication-v1",
    "p196-canonical-positive-sample-provenance-publication-v1",
}


def run(verify_generated=False):
    raw = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT).decode().split("\0")
    deleted = set(subprocess.check_output(["git", "ls-files", "--deleted", "-z"], cwd=ROOT).decode().split("\0"))
    # The generated audit is an output, not another research manifest. Excluding
    # it explicitly keeps this gate valid after the audit itself is committed.
    own_output = "docs/audit/checkpoint_audit.json"
    inventory = sorted({p for p in raw if p and p not in deleted and p != own_output})
    paths = [p for p in inventory if p.lower().endswith(".json") and "manifest" in Path(p).name.lower()]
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

    def check(manifest, target, expected=None, expected_bytes=None, historical=None, role="file", snapshot=None,
              expected_git_blob=None):
        source = ROOT / manifest
        candidate = source.parent / target
        if target.startswith(("calculation/", "lean/", "reports/", "results/", "docs/", "tools/", "reproduction/")):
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
            if expected_git_blob:
                row["expected_git_blob_sha1"] = expected_git_blob
                row["actual_git_blob_sha1"] = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if ((expected and row["actual_sha256"] != expected)
                    or (expected_git_blob and row["actual_git_blob_sha1"] != expected_git_blob)):
                row.update(status="digest-mismatch", detail="Original manifest preserved; current bytes differ.")
            elif expected_bytes is not None and len(raw) != expected_bytes:
                row.update(status="size-mismatch", detail="Original manifest preserved; current byte count differs.")
            else:
                row["status"] = "verified-historical-map" if historical else ("verified" if expected or expected_git_blob else "present")
            # A source-bound manifest records its verified revision. Later
            # helper additions must not rewrite that historical fingerprint
            # or silently turn it into a current-source receipt.
            if (row["status"] in {"digest-mismatch", "size-mismatch"}
                    and (expected or expected_git_blob) and isinstance(snapshot, str)
                    and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                snapshot_path = candidate.relative_to(ROOT).as_posix()
                saved = subprocess.run(["git", "show", snapshot + ":" + snapshot_path],
                                       cwd=ROOT, capture_output=True)
                if saved.returncode == 0:
                    saved_digest = hashlib.sha256(saved.stdout).hexdigest()
                    blob = hashlib.sha1(b"blob " + str(len(saved.stdout)).encode() + b"\0" + saved.stdout).hexdigest()
                    if ((not expected or saved_digest == expected)
                            and (not expected_git_blob or blob == expected_git_blob)
                            and (expected_bytes is None or len(saved.stdout) == expected_bytes)):
                        row.update(status="verified-historical-git", snapshot_commit=snapshot,
                                   snapshot_path=snapshot_path, snapshot_bytes=len(saved.stdout),
                                   snapshot_sha256=saved_digest, snapshot_git_blob_sha1=blob,
                                   detail="The pinned Git source matches the original manifest; the separately recorded current bytes differ. This validates historical identity, not current compilation.")
                else:
                    row["detail"] = ("Current bytes differ and the manifest's pinned Git source is unavailable. "
                                     "Fetch that exact source revision before checking this historical snapshot.")
        rows.append(row)

    for name in paths:
        value = json.loads((ROOT / name).read_text())
        strict_packet = isinstance(value, dict) and value.get("schema") in STRICT_PACKET_SCHEMAS
        if strict_packet and "files" in value:
            # Additive compatibility maps supplement the source/endpoint/history
            # contract below; they must never replace its named-schema checks.
            mapping = value["files"]
            valid_map = (isinstance(mapping, dict) and bool(mapping)
                         and all(isinstance(target, str) and isinstance(row, dict)
                                 and isinstance(row.get("sha256"), str)
                                 and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                                 and type(row.get("bytes")) is int and row["bytes"] >= 0
                                 for target, row in mapping.items()))
            if not valid_map:
                manifests.append({"path": name, "schema": "malformed additive compatibility map",
                                  "status": "needs-schema-review"})
                continue
            for target, row in mapping.items():
                check(name, target, row["sha256"], row["bytes"], role="additive-compatibility-map")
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
        elif isinstance(value, dict) and isinstance(value.get("files"), dict) and not strict_packet:
            for target, row in value["files"].items():
                check(name, target, row.get("sha256"), row.get("bytes"))
            schema = "relative file hash map"
        elif name == "research/checkpoints/494839-w20-paired-ends/MANIFEST.json":
            # Preserve the pre-verification manifest. The frozen Lean text was
            # published with .txt to avoid creating a second active module;
            # the README may acquire a current-status banner after that snapshot.
            source_manifest = ROOT / "reports/research/W20PairedEndSupport/source_manifest.json"
            source_record = json.loads(source_manifest.read_text()) if source_manifest.is_file() else {}
            snapshot = source_record.get("source_commit", "")
            expected_names = {"INDEPENDENT_SOURCE_REVIEW.json", "P196/W20ScalarT240/PairedEndSupport.lean",
                              "README.md", "cost_from_existing_tables.json"}
            declared = value.get("files", [])
            if (isinstance(declared, list) and len(declared) == len(expected_names)
                    and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                            and isinstance(row.get("sha256"), str)
                            and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                            and isinstance(row.get("bytes"), int) for row in declared)
                    and {row["path"] for row in declared} == expected_names
                    and isinstance(snapshot, str) and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                for row in declared:
                    original = row["path"]
                    retained = original + ".txt" if original.endswith(".lean") else original
                    check(name, retained, row["sha256"], row["bytes"],
                          historical=original if retained != original else None,
                          snapshot=snapshot if original == "README.md" else None)
                schema = "frozen paired-end source and historical document identities"
            else:
                schema = "unsupported"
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
        elif isinstance(value, dict) and value.get("schema") == "p196-publication16-packet-v1":
            # This intake packet records Git blob IDs rather than SHA-256 file
            # identities. Cross-check both against the named canonical receipt;
            # neither the packet nor this integrity check is a new Lean build.
            modules = value.get("modules")
            gate_name = value.get("canonical_gate_report", "")
            if not isinstance(gate_name, str):
                gate_name = ""
            gate_path = ROOT / Path(name).parent / gate_name
            gate = (json.loads(gate_path.read_text())
                    if isinstance(gate_name, str) and Path(gate_name).name == gate_name
                    and gate_path.is_file() else {})
            if not isinstance(gate, dict):
                gate = {}
            valid_modules = (isinstance(modules, list) and bool(modules)
                             and all(isinstance(m, dict)
                                     and isinstance(m.get("module"), str)
                                     and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", m["module"])
                                     and isinstance(m.get("git_blob"), str)
                                     and re.fullmatch(r"[0-9a-f]{40}", m["git_blob"])
                                     and isinstance(m.get("endpoints"), list) and m["endpoints"]
                                     and all(isinstance(e, str) and e for e in m["endpoints"])
                                     for m in modules))
            endpoints = [e for m in modules for e in m["endpoints"]] if valid_modules else []
            hashes = gate.get("source_modules_sha256", {})
            if not isinstance(hashes, dict):
                hashes = {}
            audits = gate.get("endpoint_audits", {})
            observed = {e for project in (audits.values() if isinstance(audits, dict) else [])
                        if isinstance(project, dict) and isinstance(project.get("observed_axioms"), dict)
                        for e in project["observed_axioms"]}
            groups = value.get("groups", {})
            valid_groups = (isinstance(groups, dict) and bool(groups)
                            and all(isinstance(g, dict)
                                    and isinstance(g.get("modules"), int)
                                    and isinstance(g.get("endpoints"), int)
                                    for g in groups.values()))
            valid = (valid_modules and valid_groups
                     and value.get("source_count") == len(modules) == len({m["module"] for m in modules})
                     and value.get("audited_endpoint_count") == len(endpoints) == len(set(endpoints))
                     and sum(g["modules"] for g in groups.values()) == len(modules)
                     and sum(g["endpoints"] for g in groups.values()) == len(endpoints)
                     and set(endpoints) <= observed
                     and isinstance(gate.get("source_commit"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", gate["source_commit"])
                     and all(isinstance(hashes.get(m["module"]), str)
                             and re.fullmatch(r"[0-9a-f]{64}", hashes[m["module"]]) for m in modules))
            if valid:
                for module in modules:
                    check(name, "lean/" + module["module"].replace(".", "/") + ".lean",
                          hashes[module["module"]], role="intake-source",
                          snapshot=gate["source_commit"], expected_git_blob=module["git_blob"])
                check(name, gate_name, role="canonical-gate-record")
                schema = "intake Git blobs, source hashes and endpoint correspondence"
            else:
                schema = "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-labelled21-query-source-manifest-v1",
                "p196-labelled21-query-assignments-publication-v1"}:
            parent = ROOT / Path(name).parent
            historical = parent.name == "source_history"
            folder = parent.parent if historical else parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            publication, intake, gate = (packet("publication_manifest.json"),
                                        packet("source_manifest.json"), packet("verification.json"))
            old_publication = packet("source_history/attempt_0001_publication_manifest.json")
            old_intake = packet("source_history/attempt_0001_source_manifest.json")
            failure = packet("source_history/attempt_0001_failure.json")
            recovery = packet("source_recovery.json")
            entries, old_entries = publication.get("modules", []), old_publication.get("modules", [])
            dependencies = publication.get("canonical_dependencies", [])
            project = "Actual196TwentyOneQueryAssignments"
            def identity(entry, path_required=False):
                return (isinstance(entry, dict) and isinstance(entry.get("module"), str)
                        and (not path_required or entry.get("path")
                             == "lean/" + entry["module"].replace(".", "/") + ".lean")
                        and isinstance(entry.get("source_sha256"), str)
                        and re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"])
                        and isinstance(entry.get("git_blob"), str)
                        and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"]))
            valid = (publication.get("schema") == old_publication.get("schema")
                     == "p196-labelled21-query-assignments-publication-v1"
                     and intake.get("schema") == old_intake.get("schema") == "p196-labelled21-query-source-manifest-v1"
                     and publication.get("project") == old_publication.get("project") == project
                     and isinstance(entries, list) and bool(entries)
                     and intake.get("modules") == entries and old_intake.get("modules") == old_entries
                     and isinstance(old_entries, list) and len(old_entries) == len(entries)
                     and all(identity(e, True) and isinstance(e.get("endpoints"), list)
                             and all(isinstance(p, str) for p in e["endpoints"]) for e in entries + old_entries)
                     and isinstance(dependencies, list) and bool(dependencies)
                     and all(identity(e) for e in dependencies)
                     and old_publication.get("canonical_dependencies") == dependencies
                     and publication.get("source_count") == old_publication.get("source_count") == len(entries)
                     and publication.get("registry_path") == old_publication.get("registry_path")
                     == "lean/registry.d/" + project + ".json"
                     and isinstance(publication.get("registry_sha256"), str)
                     and re.fullmatch(r"[0-9a-f]{64}", publication["registry_sha256"])
                     and old_publication.get("registry_sha256") == publication["registry_sha256"]
                     and gate.get("status") == "passed"
                     and all(gate.get("phases", {}).get(p, {}).get("status") == "passed"
                             for p in ("rules", "build", "kernel_replay", "axioms"))
                     and (not historical or Path(name).name in {
                         "attempt_0001_publication_manifest.json", "attempt_0001_source_manifest.json"}))
            if valid:
                owned = {e["module"] for e in entries}
                old = {e["module"]: e for e in old_entries}
                endpoints = {p: e["module"] for e in entries for p in e["endpoints"]}
                pins = {e["module"]: e["source_sha256"] for e in dependencies}
                registry_path = ROOT / publication["registry_path"]
                registry = json.loads(registry_path.read_text()).get(project, {}) if registry_path.is_file() else {}
                audit = gate.get("endpoint_audits", {}).get(project, {})
                observed = audit.get("observed_axioms", {})
                repair = publication.get("proof_repair", {})
                repaired = "P196.FoldedDFAMonitor.TwentyOneStateLowerBound.QueryAssignments"
                recovered = recovery.get("sources", [])
                valid = (len(owned) == len(entries) == len(old) and set(old) == owned
                         and repaired in owned and len(pins) == len(dependencies)
                         and intake.get("direct_dependency_source_pin") == old_intake.get("direct_dependency_source_pin") == pins
                         and not owned & set(pins)
                         and len(endpoints) == sum(len(e["endpoints"]) for e in entries)
                         and publication.get("audited_endpoint_count") == old_publication.get("audited_endpoint_count") == len(endpoints)
                         and set(observed) == set(endpoints) == set(audit.get("requested", []))
                         and all(isinstance(a, list) and set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                                 for a in observed.values())
                         and registry.get("endpoint_modules") == endpoints
                         and set(registry.get("modules", [])) == owned
                         and len(registry.get("endpoints", [])) == len(endpoints)
                         and set(registry.get("endpoints", [])) == set(endpoints)
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"]
                                 for e in entries + dependencies)
                         and all(old[e["module"]]["endpoints"] == e["endpoints"] for e in entries)
                         and repair == intake.get("proof_repair")
                         and repair.get("statement_change") is False
                         and repair.get("failed_run") == failure.get("run_id")
                         and failure.get("failure_module") == repaired and failure.get("full_gate") == "FAIL"
                         and failure.get("main_published") is False
                         and isinstance(recovered, list) and len(recovered) == len(old)
                         and all(isinstance(e, dict) for e in recovered)
                         and {e.get("module") for e in recovered} == owned
                         and all(isinstance(e, dict) and e.get("module") in old
                                 and e.get("sha256") == old[e["module"]]["source_sha256"]
                                 and e.get("git_blob") == old[e["module"]]["git_blob"] for e in recovered))
                for entry in entries:
                    prior = old[entry["module"]]
                    if entry["module"] == repaired:
                        valid = (valid and repair.get("before_sha256") == prior["source_sha256"]
                                 and repair.get("after_sha256") == entry["source_sha256"])
                    else:
                        valid = valid and entry == prior
            if valid:
                selected = old_entries if historical else entries
                for entry in selected:
                    target, original_path, role = entry["path"], None, "canonical-query-source"
                    if historical and entry["module"] == repaired:
                        target = (folder / "source_history/QueryAssignments_a538_oom.lean.txt").relative_to(ROOT).as_posix()
                        original_path, role = entry["path"], "retained-failed-source"
                    check(name, target, entry["source_sha256"], expected_git_blob=entry["git_blob"],
                          historical=original_path, role=role)
                for dependency in dependencies:
                    check(name, "lean/" + dependency["module"].replace(".", "/") + ".lean",
                          dependency["source_sha256"], expected_git_blob=dependency["git_blob"],
                          role="canonical-dependency-comparison")
                check(name, publication["registry_path"], publication["registry_sha256"], role="recorded-registry")
                namespace = recovery.get("namespace_repair", {})
                digest = namespace.get("old_sha256")
                valid = (isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest))
                         and namespace.get("new_sha256") == old[repaired]["source_sha256"])
                if valid:
                    check(name, (folder / "source_history/QueryAssignments_before_namespace_fix.lean.txt").relative_to(ROOT).as_posix(),
                          digest, historical="pre-namespace-fix QueryAssignments.lean", role="retained-pre-repair-source")
            schema = (("historical failed query intake and retained source identities" if historical else
                       "canonical query assignments, dependency pins and endpoint correspondence")
                      if valid else "unsupported")
        elif (isinstance(value, dict) and value.get("schema")
              == "p196-canonical-positive-sample-provenance-publication-v1"):
            folder = ROOT / Path(name).parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            project = "Actual196PositiveSampleProvenance"
            entries = value.get("modules", [])
            dependencies = value.get("canonical_dependencies", [])
            gate = packet("verification.json")
            recovery = packet("recovery/source_recovery.json")
            originals = recovery.get("recovered_sources", [])
            repairs = value.get("proof_repairs", [])
            def identity(entry):
                return (isinstance(entry, dict) and isinstance(entry.get("module"), str)
                        and entry.get("path") == "lean/" + entry["module"].replace(".", "/") + ".lean"
                        and isinstance(entry.get("source_sha256"), str)
                        and re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"])
                        and isinstance(entry.get("git_blob"), str)
                        and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"])
                        and isinstance(entry.get("bytes"), int) and entry["bytes"] >= 0)
            valid = (value.get("project") == project
                     and isinstance(entries, list) and bool(entries)
                     and isinstance(dependencies, list) and bool(dependencies)
                     and value.get("source_count") == len(entries)
                     and value.get("canonical_dependency_count") == len(dependencies)
                     and all(identity(e) and isinstance(e.get("imports"), list)
                             and all(isinstance(m, str) for m in e["imports"])
                             and isinstance(e.get("printed_endpoints"), list)
                             and all(isinstance(p, str) for p in e["printed_endpoints"]) for e in entries)
                     and all(identity(e) for e in dependencies)
                     and value.get("registry_path") == "lean/registry.d/" + project + ".json"
                     and isinstance(value.get("registry_sha256"), str)
                     and re.fullmatch(r"[0-9a-f]{64}", value["registry_sha256"])
                     and isinstance(value.get("registry_git_blob"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", value["registry_git_blob"])
                     and isinstance(value.get("canonical_base"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", value["canonical_base"])
                     and gate.get("status") == "passed"
                     and all(gate.get("phases", {}).get(p, {}).get("status") == "passed"
                             for p in ("rules", "build", "kernel_replay", "axioms"))
                     and isinstance(gate.get("source_commit"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", gate["source_commit"])
                     and recovery.get("schema") == "p196-positive-five-offline-recovery-v1"
                     and isinstance(originals, list) and len(originals) == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                             and isinstance(e.get("source_sha256"), str)
                             and re.fullmatch(r"[0-9a-f]{64}", e["source_sha256"])
                             and isinstance(e.get("git_blob"), str)
                             and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"])
                             and isinstance(e.get("bytes"), int) and e["bytes"] >= 0 for e in originals)
                     and isinstance(repairs, list)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str) for e in repairs))
            if valid:
                owned = {e["module"] for e in entries}
                pinned = {e["module"] for e in dependencies}
                endpoints = {p: e["module"] for e in entries for p in e["printed_endpoints"]}
                registry_path = ROOT / value["registry_path"]
                registry = json.loads(registry_path.read_text()).get(project, {}) if registry_path.is_file() else {}
                audit = gate.get("endpoint_audits", {}).get(project, {})
                observed = audit.get("observed_axioms", {})
                historical = {e["module"]: e for e in originals}
                by_repair = {e["module"]: e for e in repairs}
                valid = (len(owned) == len(entries) and len(pinned) == len(dependencies)
                         and not owned & pinned
                         and pinned == {m for e in entries for m in e["imports"]} - owned
                         and len(endpoints) == sum(len(e["printed_endpoints"]) for e in entries)
                         and value.get("audited_endpoint_count") == len(endpoints)
                         and set(observed) == set(endpoints) == set(audit.get("requested", []))
                         and all(isinstance(a, list) and set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                                 for a in observed.values())
                         and set(gate.get("requested_build_modules", [])) >= owned
                         and set(registry.get("modules", [])) == owned
                         and registry.get("endpoint_modules") == endpoints
                         and len(registry.get("endpoints", [])) == len(endpoints)
                         and set(registry.get("endpoints", [])) == set(endpoints)
                         and set(historical) == owned and len(by_repair) == len(repairs)
                         and set(by_repair) <= owned
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"]
                                 for e in entries + dependencies))
                for entry in entries:
                    old = historical[entry["module"]]
                    repair = by_repair.get(entry["module"])
                    if repair:
                        valid = (valid and repair.get("before_sha256") == old.get("source_sha256")
                                 and repair.get("before_git_blob") == old.get("git_blob")
                                 and repair.get("after_sha256") == entry["source_sha256"]
                                 and repair.get("after_git_blob") == entry["git_blob"]
                                 and all(repair.get(k) is True for k in ("public_statements_unchanged",
                                     "imports_unchanged", "literal_data_unchanged", "endpoint_names_unchanged")))
                    else:
                        valid = (valid and all(old.get(k) == entry[k]
                                              for k in ("source_sha256", "git_blob", "bytes")))
            if valid:
                for entry in entries + dependencies:
                    check(name, entry["path"], entry["source_sha256"], entry["bytes"],
                          snapshot=gate["source_commit"], expected_git_blob=entry["git_blob"],
                          role="canonical-positive-source" if entry["module"] in owned else "canonical-dependency-comparison")
                check(name, value["registry_path"], value.get("registry_sha256"),
                      expected_git_blob=value.get("registry_git_blob"), role="recorded-registry")
                retained = {
                    "P196.FoldedDFAMonitor.ActualPositiveSamples.Soundness":
                        "attempts/run51569160592/Soundness.original.txt",
                    "P196.FoldedDFAMonitor.ActualPositiveSamples.Collection":
                        "attempts/attempt_0003/Collection.before.lean.txt",
                }
                for module, repair in by_repair.items():
                    old = historical[module]
                    target = retained.get(module)
                    if target is None:
                        valid = False
                        continue
                    check(name, target, old.get("source_sha256"), old.get("bytes"),
                          historical="lean/" + module.replace(".", "/") + ".lean",
                          expected_git_blob=old.get("git_blob"), role="retained-pre-repair-source")
                generator = recovery.get("original_generator", {})
                digest = generator.get("sha256")
                valid = (valid and isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest))
                         and value.get("recovery", {}).get("original_generator_sha256") == digest
                         and recovery.get("canonical_base") == value.get("canonical_base")
                         and all(e.get("verified_at_commit") == value.get("canonical_base") for e in dependencies))
                if valid:
                    check(name, "recovery/build_checkpoint_sources.py", digest, generator.get("bytes"),
                          role="retained-original-generator")
            schema = "positive-sample canonical sources, endpoint ownership, direct dependencies and pre-repair identities" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-universal-state-canonical-intake-v1",
                "p196-universal-state-constraint-publication-v1"}:
            folder = ROOT / Path(name).parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            intake, publication, gate = (packet("source_manifest.json"),
                                        packet("publication_manifest.json"), packet("verification.json"))
            entries = publication.get("modules", [])
            sources = intake.get("sources", [])
            dependencies = intake.get("direct_dependency_source_pin", {})
            valid = (intake.get("schema") == "p196-universal-state-canonical-intake-v1"
                     and publication.get("schema") == "p196-universal-state-constraint-publication-v1"
                     and publication.get("project") == "Actual196UniversalStateConstraint"
                     and gate.get("status") == "passed"
                     and isinstance(entries, list) and bool(entries)
                     and isinstance(sources, list) and len(sources) == len(entries)
                     and publication.get("source_count") == intake.get("source_count") == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                         and isinstance(e.get("source_sha256"), str)
                         and re.fullmatch(r"[0-9a-f]{64}", e["source_sha256"])
                         and isinstance(e.get("git_blob"), str) and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"])
                         and isinstance(e.get("endpoints"), list)
                         and all(isinstance(endpoint, str) for endpoint in e["endpoints"]) for e in entries)
                     and all(isinstance(e, dict) and isinstance(e.get("path"), str)
                         and isinstance(e.get("sha256"), str)
                         and isinstance(e.get("imports"), list)
                         and all(isinstance(module, str) for module in e["imports"]) for e in sources)
                     and isinstance(dependencies, dict) and bool(dependencies)
                     and all(isinstance(module, str) and isinstance(digest, str)
                         and re.fullmatch(r"[0-9a-f]{64}", digest) for module, digest in dependencies.items()))
            if valid:
                paths = {"lean/" + e["module"].replace(".", "/") + ".lean": e["source_sha256"] for e in entries}
                endpoints = [endpoint for e in entries for endpoint in e["endpoints"]]
                observed = gate.get("endpoint_audits", {}).get("Actual196UniversalStateConstraint", {}).get("observed_axioms", {})
                valid = (len(paths) == len(entries)
                         and paths == {e["path"]: e["sha256"] for e in sources}
                         and len(endpoints) == len(set(endpoints))
                         and publication.get("audited_endpoint_count") == intake.get("endpoint_count") == len(endpoints)
                         and set(endpoints) == set(observed)
                         and set(dependencies) == {module for e in sources for module in e["imports"]}
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"] for e in entries)
                         and all(gate.get("source_modules_sha256", {}).get(module) == digest for module, digest in dependencies.items())
                         and intake.get("registry_path") == "lean/registry.d/Actual196UniversalStateConstraint.json")
            if valid:
                for entry in entries:
                    check(name, "lean/" + entry["module"].replace(".", "/") + ".lean", entry["source_sha256"],
                          snapshot=gate.get("source_commit"), expected_git_blob=entry["git_blob"], role="canonical-intake-source")
                for module, digest in dependencies.items():
                    check(name, "lean/" + module.replace(".", "/") + ".lean", digest,
                          snapshot=gate.get("source_commit"), role="canonical-dependency-comparison")
                check(name, intake["registry_path"], role="recorded-registry")
            schema = "universal-state source, publication, dependency and endpoint correspondence" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") == "p196-compact21-negative-sources-v1":
            entries = value.get("sources", [])
            source_path = ROOT / Path(name).parent / "source_manifest.json"
            intake = json.loads(source_path.read_text()) if source_path.is_file() else {}
            current = {entry["path"]: entry for entry in intake.get("sources", [])}
            mapping = value.get("endpoint_modules", {})
            valid = (isinstance(entries, list) and bool(entries)
                     and isinstance(mapping, dict)
                     and all(isinstance(e, dict) and isinstance(e.get("path"), str)
                         and e["path"].startswith("research/lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/")
                         and isinstance(e.get("sha256"), str) and re.fullmatch(r"[0-9a-f]{64}", e["sha256"])
                         and isinstance(e.get("bytes"), int) and e["bytes"] >= 0 for e in entries)
                     and len({e["path"] for e in entries}) == len(entries))
            if valid:
                for entry in entries:
                    target = entry["path"].removeprefix("research/")
                    canonical = current.get(target, {})
                    module = target.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
                    endpoints = mapping.get(module)
                    valid = (valid and canonical.get("module") == module
                             and entry["sha256"] in {canonical.get("source_sha256"), canonical.get("recovered_source_sha256")}
                             and isinstance(endpoints, list) and bool(endpoints)
                             and set(endpoints) <= set(canonical.get("endpoints", [])))
                    check(name, target, entry["sha256"], entry["bytes"], historical=entry["path"],
                          snapshot=COMPACT21_RECOVERY_SOURCE, role="original-negative-source")
                check(name, "certificate.json", value["certificate_sha256"], role="frozen-input")
                check(name, "reproduction/actual196_twenty_one_recovery_41ada/generate_negative_sources.py",
                      value["generator_sha256"], snapshot=COMPACT21_RECOVERY_SOURCE,
                      role="original-negative-generator")
            schema = "historical generated negatives and exact pre-repair source identities" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-generic20-canonical-publication-v1", "p196-canonical-generic20-intake-v1",
                "p196-canonical-boolean-certificate-publication-v1",
                "p196-canonical-boolean-certificate-intake-v1",
                "p196-native-samples-canonical-source-manifest-v1",
                "p196-compact21-recovered-sources-v1",
                "p196-source-publication-manifest-v1"}:
            boolean = value["schema"].startswith("p196-canonical-boolean-certificate-")
            native = value["schema"] in {"p196-native-samples-canonical-source-manifest-v1",
                                         "p196-source-publication-manifest-v1"}
            compact21 = (value["schema"] == "p196-compact21-recovered-sources-v1"
                         or value.get("project") == "Actual196TwentyOneStateLowerBound")
            repaired = boolean or native or compact21
            publication = (value["schema"].endswith("-publication-v1")
                           or value["schema"] == "p196-source-publication-manifest-v1")
            entries = value.get("modules" if publication else "sources", [])
            count = value.get("source_count" if publication else "module_count")
            sha_key = "source_sha256" if publication or repaired else "staged_source_sha256"
            gate_path = ROOT / Path(name).parent / "verification.json"
            gate = json.loads(gate_path.read_text()) if gate_path.is_file() else {}
            valid = (isinstance(entries, list) and bool(entries) and count == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                             and e.get("path") == "lean/" + e["module"].replace(".", "/") + ".lean"
                             and isinstance(e.get(sha_key), str)
                             and re.fullmatch(r"[0-9a-f]{64}", e[sha_key]) for e in entries)
                     and len({e["module"] for e in entries}) == count
                     and (not (publication or repaired) or all(isinstance(e.get("git_blob"), str)
                          and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"]) for e in entries)))
            if repaired and valid:
                valid = (gate.get("status") == "passed"
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e[sha_key]
                                 for e in entries)
                         and (publication or all(isinstance(e.get("endpoints"), list)
                              and all(isinstance(endpoint, str) for endpoint in e["endpoints"])
                              for e in entries)))
            if not valid:
                schema = "unsupported"
            else:
                for entry in entries:
                    check(name, entry["path"], entry[sha_key], entry.get("source_bytes"), role="canonical-intake-source",
                          snapshot=gate.get("source_commit"), expected_git_blob=entry.get("git_blob"))
                    if repaired and not publication:
                        if entry.get("local_verification_receipt"):
                            check(name, entry["local_verification_receipt"], entry["local_verification_receipt_sha256"],
                                  role="retained-local-receipt")
                    elif not publication:
                        check(name, entry["staged_receipt"], entry["local_receipt_sha256"],
                              historical=entry["local_receipt"], role="historical-local-receipt")
                        receipt_path = ROOT / entry["staged_receipt"]
                        receipt = json.loads(receipt_path.read_text()) if receipt_path.is_file() else {}
                        source_path = ROOT / entry["path"]
                        raw = source_path.read_bytes() if source_path.is_file() else b""
                        delta = value.get("only_source_delta", {})
                        changed = entry["module"] == delta.get("module")
                        if changed:
                            old, new = delta["old_import"].encode(), delta["new_import"].encode()
                            lines = raw.splitlines(keepends=True)
                            occurrences = sum(line.rstrip(b"\r\n") == new for line in lines)
                            original = b"".join(old + line[len(new):] if line.rstrip(b"\r\n") == new else line
                                                for line in lines)
                        else:
                            occurrences, original = 1, raw
                        original_digest = hashlib.sha256(original).hexdigest()
                        consistent = (occurrences == 1 and bool(raw)
                                      and original_digest == entry["original_verified_source_sha256"]
                                      and receipt.get("module") == entry["module"]
                                      and receipt.get("source_sha256") == entry["original_verified_source_sha256"]
                                      and receipt.get("compiled_olean_sha256") == entry["original_verified_object_sha256"]
                                      and entry.get("source_changed") is changed
                                      and entry.get("proof_bytes_changed") is False)
                        rows.append({"manifest": name, "declared_path": entry["path"],
                                     "resolved_path": entry["path"], "role": "original-import-identity",
                                     "status": "verified-import-port" if consistent else "digest-mismatch",
                                     "expected_original_sha256": entry["original_verified_source_sha256"],
                                     "recovered_original_sha256": original_digest,
                                     "detail": "Checks the original receipt identity and the declared import-only port in memory. No missing source/object is written or new build claimed."})
                if publication:
                    check(name, "source_manifest.json", value["source_manifest_sha256"] if repaired
                          else value["original_staging_manifest_sha256"], role="original-intake-manifest")
                    intake_path = ROOT / Path(name).parent / "source_manifest.json"
                    intake = json.loads(intake_path.read_text()) if intake_path.is_file() else {}
                    same_sources = (not repaired or {(e["module"], e[sha_key], e.get("git_blob")) for e in entries}
                                    == {(e["module"], e["source_sha256"], e.get("git_blob"))
                                        for e in intake.get("sources", [])})
                    publication_valid = (same_sources and value.get("audited_endpoint_count") == intake.get("endpoint_count"))
                    if native or compact21:
                        pins_digest = value.get("existing_dependency_pins_sha256")
                        publication_valid = (publication_valid and value.get("project") == (
                                                 "Actual196TwentyOneStateLowerBound" if compact21 else "Actual196NativeSamples")
                                             and isinstance(pins_digest, str)
                                             and bool(re.fullmatch(r"[0-9a-f]{64}", pins_digest)))
                        if publication_valid:
                            check(name, "canonical_dependency_pins.json", pins_digest,
                                  role="canonical-dependency-manifest")
                    schema = ("canonical module hashes and original intake manifest"
                              if publication_valid else "unsupported")
                else:
                    expected_endpoints = {endpoint: e["module"] for e in entries
                                          for endpoint in e["endpoints" if repaired else "audited_endpoints"]}
                    observed = {e for project in gate.get("endpoint_audits", {}).values()
                                for e in project.get("observed_axioms", {})}
                    scope_valid = ((compact21 or expected_endpoints == value.get("endpoint_modules"))
                                   and value.get("endpoint_count") == len(expected_endpoints)
                                   and set(expected_endpoints) <= observed)
                    comparison_path = ROOT / Path(name).parent / "canonical_source_comparison.json"
                    comparison = json.loads(comparison_path.read_text()) if comparison_path.is_file() else {}
                    for dependency in comparison.get("sources", []):
                        check(name, dependency["canonical_path"], dependency["source_sha256"], dependency["bytes"],
                              snapshot=comparison.get("main_commit"), expected_git_blob=dependency["canonical_blob"],
                              role="canonical-dependency-comparison")
                    if native or compact21:
                        if compact21:
                            check(name, "certificate.json", value["certificate_sha256"], role="frozen-input")
                        pins_path = ROOT / Path(name).parent / "canonical_dependency_pins.json"
                        pins = json.loads(pins_path.read_text()) if pins_path.is_file() else {}
                        dependencies = pins.get("existing_certificate_closure", [])
                        direct = pins.get("direct_imports", [])
                        pins_valid = ((compact21 or pins.get("schema") == "p196-native-samples-existing-canonical-dependencies-v1")
                                      and isinstance(dependencies, list) and bool(dependencies)
                                      and all(isinstance(d, dict) and isinstance(d.get("module"), str)
                                          and d.get("path") == "lean/" + d["module"].replace(".", "/") + ".lean"
                                          and isinstance(d.get("source_sha256"), str)
                                          and re.fullmatch(r"[0-9a-f]{64}", d["source_sha256"])
                                          and isinstance(d.get("git_blob"), str)
                                          and re.fullmatch(r"[0-9a-f]{40}", d["git_blob"]) for d in dependencies)
                                      and isinstance(direct, list) and (compact21 or bool(direct))
                                      and all(isinstance(module, str) for module in direct))
                        if pins_valid:
                            names = {d["module"] for d in dependencies}
                            pins_valid = len(names) == len(dependencies) and set(direct) <= names
                            for dependency in dependencies:
                                check(name, dependency["path"], dependency["source_sha256"],
                                      snapshot=pins.get("known_verified_source_commit"),
                                      expected_git_blob=dependency["git_blob"], role="canonical-dependency-comparison")
                        scope_valid = (scope_valid and pins_valid
                                       and len(expected_endpoints) == sum(len(e["endpoints"]) for e in entries))
                        schema = ("canonical compact21 sources, endpoints and pinned dependencies" if compact21 else
                                  "canonical native-sample sources, endpoints and pinned dependencies") if scope_valid else "unsupported"
                    elif boolean:
                        comparison_path = ROOT / Path(name).parent / "canonical_dependency_equivalence.json"
                        comparison = json.loads(comparison_path.read_text()) if comparison_path.is_file() else {}
                        dependencies = value.get("canonical_dependencies", [])
                        scope_valid = (scope_valid and dependencies == comparison.get("dependencies")
                                       and len(expected_endpoints) == sum(len(e["endpoints"]) for e in entries))
                        for dependency in dependencies:
                            check(name, dependency["canonical_path"], dependency["canonical_source_sha256"],
                                  snapshot=dependency.get("canonical_ref"),
                                  expected_git_blob=dependency["canonical_git_blob"], role="canonical-dependency-comparison")
                        schema = "canonical repaired sources, endpoints and dependency identities" if scope_valid else "unsupported"
                    else:
                        schema = "canonical import port and retained original receipts" if scope_valid else "unsupported"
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
        elif row["status"] == "needs-schema-review":
            print(f"{row['path']}: manifest schema or declared source/endpoint correspondence requires review")
    for row in result["records"]:
        if row["status"] in {"missing", "digest-mismatch", "size-mismatch"}:
            print(f"{row['manifest']}: {row['status']}: {row['declared_path']}")
    return 1 if result["failure_count"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
