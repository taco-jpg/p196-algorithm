#!/usr/bin/env python3
"""Freeze the two-source continuation packet; no proof execution or publication."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
GAUGE = HERE.parents[1]
REPO = GAUGE.parent / "p196"
BASE = "aac9239b7408b7cf26e9f2349c2da48ac94bc526"
PACKET = "research/ci/serotine57_t5_canonical"
WORKFLOW = ".github/workflows/serotine57-t5-gauge-verify.yml"
OLD = ["P196.X07FiveReturnFullGauge." + n for n in ("Source", "Width", "Residue", "Main")]
NEW = ["P196.X07FiveReturnFullGauge." + n for n in ("Ancestry", "Exit")]
NEW_HASHES = {"Ancestry": "ada048b445fc0c0050dd04f45cc97a810eb7c8f387364667c3da1d70c41ade36",
              "Exit": "9c470cbd82a50c8603385a8ede2db05292527bf8b129f00db73b4f68e8b4a066"}

def sha(raw): return hashlib.sha256(raw).hexdigest()
def record(path, raw, kind): return {"path": path, "bytes": len(raw), "sha256": sha(raw), "kind": kind}
def base_bytes(path): return subprocess.check_output(["git", "-C", str(REPO), "show", BASE + ":" + path])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication-parent", required=True)
    args = parser.parse_args()
    if len(args.publication_parent) != 40 or any(c not in "0123456789abcdef" for c in args.publication_parent):
        raise SystemExit("Exact publication parent required")
    donor = json.loads((HERE / "accepted-four-donor.json").read_text())
    payload, files, selected_paths = {}, [], []
    for module in OLD + NEW:
        name = module.rsplit(".", 1)[1]
        root = GAUGE / ("canonical" if module in OLD else "extensions_simple") / "lean/P196/X07FiveReturnFullGauge"
        raw = (root / (name + ".lean")).read_bytes()
        expected = donor["source_sha256"][module] if module in OLD else NEW_HASHES[name]
        if sha(raw) != expected: raise SystemExit("Frozen source changed: " + module)
        path = "lean/" + module.replace(".", "/") + ".lean"
        payload[path] = raw
        files.append(record(path, raw, "accepted_four_source" if module in OLD else "new_source_candidate"))
        selected_paths.append(path)
    metadata = [
        ("lean/registry.d/X07FiveReturnFullGauge.json", GAUGE / "canonical/X07FiveReturnFullGauge.json", "e7c4e2ba691bc9db53ffcd44b6182575447884d40eba31bcc3ba92fda4806859"),
        ("lean/registry.d/X07FiveReturnFullGaugeExit.json", GAUGE / "extensions_simple/lean/registry.d/X07FiveReturnFullGaugeExit.json", "7f8bd36d5cba72c25270b80fcae22773299ed1c5d40e5897c4abeb00f4f1abde"),
        ("reports/research/X07FiveReturnFullGauge/RESULTS.md", GAUGE / "canonical/reports/research/X07FiveReturnFullGauge/RESULTS.md", "8ee94c07e9f656adf899567589eff650d8877f4e5c6b7a2002ec44af11442870"),
        ("reports/research/X07FiveReturnFullGauge/SOURCE_ONLY.md", GAUGE / "canonical/reports/research/X07FiveReturnFullGauge/SOURCE_ONLY.md", "0b986621bf837ca369accac50f66a8c6f32e8452482cfb4fc428d4c1a1710804"),
    ]
    for path, local, expected in metadata:
        raw = local.read_bytes()
        if sha(raw) != expected: raise SystemExit("Frozen metadata changed: " + path)
        payload[path] = raw
        files.append(record(path, raw, "registry_or_research_report"))
    old_registry = json.loads(payload[metadata[0][0]])["X07FiveReturnFullGauge"]
    new_registry = json.loads(payload[metadata[1][0]])["X07FiveReturnFullGaugeExit"]
    if old_registry["modules"] != OLD or len(old_registry["endpoints"]) != 30 or old_registry["draft"]:
        raise SystemExit("Accepted registry scope mismatch")
    if new_registry["modules"] != NEW or len(new_registry["endpoints"]) != 6 or not new_registry["draft"]:
        raise SystemExit("Continuation registry scope mismatch")
    imported_raw = (GAUGE / "cache_export/input-manifest.json").read_bytes()
    if sha(imported_raw) != "7e42a94b8a299317ff307aeec9f2d32894503649f1904a2801342e56aa22c2bd":
        raise SystemExit("Accepted import source manifest changed")
    imported = json.loads(imported_raw)
    for module in imported["import_order"]:
        row = imported["modules"][module]
        raw = base_bytes(row["source_path"])
        if sha(raw) != row["source_sha256"] or len(raw) != row["source_bytes"]:
            raise SystemExit("Accepted dependency source changed: " + module)
        files.append(record(row["source_path"], raw, "unchanged_import_source"))
    for path in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json", "lean/registry.json"):
        files.append(record(path, base_bytes(path), "unchanged_canonical_input"))
    for name in ("reuse_imports.py", "import-donor.json", "reuse_four.py", "accepted-four-donor.json"):
        raw = (HERE / name).read_bytes()
        if name.endswith(".py"): ast.parse(raw)
        if name == "reuse_imports.py" and sha(raw) != "079f2ac45d168db76f82938ea0860e5bb9bb3a253849873bf7797a7bc20fcc88":
            raise SystemExit("The accepted old38 helper changed")
        payload[PACKET + "/" + name] = raw
        files.append(record(PACKET + "/" + name, raw, "immutable_artifact_reuse_control"))
    template = (HERE / "workflow.template.yml.txt").read_bytes()
    if template.count(b"__P196_MANIFEST_SHA256__") != 2: raise SystemExit("Unexpected template binding count")
    manifest = {
        "schema": "p196-t5-gauge-two-extension-reuse-v1", "mode": "REUSE_IMMUTABLE_ACCEPTED_IMPORTS",
        "status": "SOURCE_ONLY_PREPARED_NOT_EXECUTED", "repository": "taco-jpg/p196-algorithm",
        "branch": "ci/serotine57-t5-gauge", "publication_parent": args.publication_parent, "base_commit": BASE,
        "donor_artifact_id": 17795473441, "donor_run_id": 51653028348,
        "accepted_four_artifact_id": 17796852190, "accepted_four_run_id": 51656466944,
        "new_module_order": NEW, "new_source_paths": selected_paths[4:], "selected_module_order": OLD + NEW,
        "selected_source_paths": selected_paths, "accepted_four_module_order": OLD,
        "endpoint_count": 36, "new_endpoint_count": 6, "selected_module_count": 6,
        "accepted_unchanged_count": 4, "requested_fresh_replay_count": 2,
        "unchanged_import_count": 38, "previously_accepted_module_count": 42,
        "unchanged_import_order": imported["import_order"], "unchanged_import_roots": imported["roots"],
        "files": sorted(files, key=lambda r: r["path"]), "workflow_path": WORKFLOW,
        "workflow_template_sha256": sha(template),
        "canonical_verifier": "python3 -B tools/verify.py --changed " + BASE + " --report-json $P196_EVIDENCE/verification.json",
        "resource_limits": {"cpu_count": 1, "address_space_bytes": 8589934592, "cpu_seconds": 1200,
            "whole_batch_term_seconds": 1190, "whole_batch_kill_grace_seconds": 10,
            "lean_jobs": 1, "kernel_replay_jobs": 1, "kernel_replay_batch_size": 1},
        "native_executions_during_preparation": 0, "old_dependency_builds": 0,
        "old_dependency_replays": 0, "cache_save": False, "main_writes": False,
    }
    raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    digest = sha(raw)
    payload[PACKET + "/input-manifest.json"] = raw
    workflow = template.replace(b"P196_EXPECTED_MANIFEST_SHA256: __P196_MANIFEST_SHA256__", ("P196_EXPECTED_MANIFEST_SHA256: " + digest).encode())
    if workflow.count(digest.encode()) != 1: raise SystemExit("Workflow pin substitution failed")
    payload[WORKFLOW] = workflow
    for name, data in payload.items():
        path = HERE / "payload" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    (HERE / "input-manifest.json").write_bytes(raw)
    summary = {"status": "PREPARED_NOT_EXECUTED", "manifest_sha256": digest, "workflow_sha256": sha(workflow),
        "workflow_template_sha256": sha(template), "reuse_four_sha256": sha((HERE / "reuse_four.py").read_bytes()),
        "payload_files": [record(n, b, "publication_payload") for n, b in sorted(payload.items())],
        "selected_modules": 6, "new_modules": 2, "new_endpoints": 6, "audited_endpoints": 36,
        "accepted_imports": 42, "native_executions": 0, "external_mutations": 0}
    (HERE / "preparation.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "payload_files"}, indent=2))

if __name__ == "__main__":
    main()
