#!/usr/bin/env python3
"""Freeze the one-source CommonExitWord packet; no proof execution or publication."""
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
OLD = ["P196.X07FiveReturnFullGauge." + n for n in ("Source", "Width", "Residue", "Main", "Ancestry", "Exit", "FastAbsorption")]
NEW = ["P196.X07FiveReturnFullGauge.CommonExitWord"]
NEW_HASHES = {"CommonExitWord": "75d896e792603d0b803ee1ba04dc5795c4d8f1bfa81b98bad1f96f905741ea0f"}

def sha(raw): return hashlib.sha256(raw).hexdigest()
def record(path, raw, kind): return {"path": path, "bytes": len(raw), "sha256": sha(raw), "kind": kind}
def base_bytes(path): return subprocess.check_output(["git", "-C", str(REPO), "show", BASE + ":" + path])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication-parent", required=True)
    args = parser.parse_args()
    if len(args.publication_parent) != 40 or any(c not in "0123456789abcdef" for c in args.publication_parent):
        raise SystemExit("Exact publication parent required")
    donor = json.loads((HERE / "accepted-seven-donor.json").read_text())
    payload, files, selected_paths = {}, [], []
    for module in OLD + NEW:
        name = module.rsplit(".", 1)[1]
        root = (HERE.parent / "fast2/execution/artifact/p196-algorithm/p196-algorithm/lean/P196/X07FiveReturnFullGauge") if module in OLD else (GAUGE / "common/lean/P196/X07FiveReturnFullGauge")
        raw = (root / (name + ".lean")).read_bytes()
        expected = donor["source_sha256"][module] if module in OLD else NEW_HASHES[name]
        if sha(raw) != expected: raise SystemExit("Frozen source changed: " + module)
        path = "lean/" + module.replace(".", "/") + ".lean"
        payload[path] = raw
        files.append(record(path, raw, "accepted_seven_source" if module in OLD else "new_source_candidate"))
        selected_paths.append(path)
    metadata = [
        ("lean/registry.d/X07FiveReturnFullGauge.json", GAUGE / "canonical/X07FiveReturnFullGauge.json", "8ac1f7fc31e837223471965cacffc08fad05d5c2a9794c580997ad1a194b36e7"),
        ("lean/registry.d/X07FiveReturnFullGaugeExit.json", GAUGE / "extensions_simple/lean/registry.d/X07FiveReturnFullGaugeExit.json", "53c63f4ed4d11b432b0b6e6dd083438b34869ba4b86e8c08130a9f76df70add3"),
        ("lean/registry.d/X07FiveReturnFullGaugeFastAbsorption.json", GAUGE / "fast/lean/registry.d/X07FiveReturnFullGaugeFastAbsorption.json", "107bf5ed2917e176abedd4bdf1b345adf355926299e874072b9dad17a98bdae8"),
        ("lean/registry.d/X07FiveReturnFullGaugeCommonExitWord.json", GAUGE / "common/lean/registry.d/X07FiveReturnFullGaugeCommonExitWord.json", "08c36bb91f42d725b2018738a06abddc10854e3aa55ed1e108c2002fd5337603"),
        ("reports/research/X07FiveReturnFullGauge/RESULTS.md", GAUGE / "canonical/reports/research/X07FiveReturnFullGauge/RESULTS.md", "7a44744b2f07adcb16ea0570708f879672a01358a42e17125772e9059a0c0eb5"),
        ("reports/research/X07FiveReturnFullGauge/SOURCE_ONLY.md", GAUGE / "canonical/reports/research/X07FiveReturnFullGauge/SOURCE_ONLY.md", "0b986621bf837ca369accac50f66a8c6f32e8452482cfb4fc428d4c1a1710804"),
    ]
    for path, local, expected in metadata:
        raw = local.read_bytes()
        if sha(raw) != expected: raise SystemExit("Frozen metadata changed: " + path)
        payload[path] = raw
        files.append(record(path, raw, "registry_or_research_report"))
    for index, project, modules, count, draft in (
        (0, "X07FiveReturnFullGauge", OLD[:4], 30, False),
        (1, "X07FiveReturnFullGaugeExit", OLD[4:6], 6, False),
        (2, "X07FiveReturnFullGaugeFastAbsorption", OLD[6:], 7, False),
        (3, "X07FiveReturnFullGaugeCommonExitWord", NEW, 4, True),
    ):
        registry = json.loads(payload[metadata[index][0]])[project]
        if registry["modules"] != modules or len(registry["endpoints"]) != count or registry["draft"] != draft:
            raise SystemExit("Registry scope mismatch: " + project)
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
    for name in ("reuse_imports.py", "import-donor.json", "reuse_seven.py", "accepted-seven-donor.json"):
        raw = (HERE / name).read_bytes()
        if name.endswith(".py"): ast.parse(raw)
        if name == "reuse_imports.py" and sha(raw) != "079f2ac45d168db76f82938ea0860e5bb9bb3a253849873bf7797a7bc20fcc88":
            raise SystemExit("The accepted old38 helper changed")
        payload[PACKET + "/" + name] = raw
        files.append(record(PACKET + "/" + name, raw, "immutable_artifact_reuse_control"))
    template = (HERE / "workflow.template.yml.txt").read_bytes()
    if template.count(b"__P196_MANIFEST_SHA256__") != 2: raise SystemExit("Unexpected template binding count")
    manifest = {
        "schema": "p196-t5-gauge-common-exit-word-reuse-v1", "mode": "REUSE_IMMUTABLE_ACCEPTED_IMPORTS",
        "status": "SOURCE_ONLY_PREPARED_NOT_EXECUTED", "repository": "taco-jpg/p196-algorithm",
        "branch": "ci/serotine57-t5-gauge", "publication_parent": args.publication_parent, "base_commit": BASE,
        "donor_artifact_id": 17795473441, "donor_run_id": 51653028348,
        "accepted_seven_artifact_id": 17798464034, "accepted_seven_run_id": 51662496770,
        "new_module_order": NEW, "new_source_paths": selected_paths[7:], "selected_module_order": OLD + NEW,
        "selected_source_paths": selected_paths, "accepted_seven_module_order": OLD,
        "endpoint_count": 47, "new_endpoint_count": 4, "selected_module_count": 8,
        "accepted_unchanged_count": 7, "requested_fresh_replay_count": 1,
        "unchanged_import_count": 38, "previously_accepted_module_count": 45,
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
        "workflow_template_sha256": sha(template), "reuse_seven_sha256": sha((HERE / "reuse_seven.py").read_bytes()),
        "payload_files": [record(n, b, "publication_payload") for n, b in sorted(payload.items())],
        "selected_modules": 8, "new_modules": 1, "new_endpoints": 4, "audited_endpoints": 47,
        "accepted_imports": 45, "native_executions": 0, "external_mutations": 0}
    (HERE / "preparation.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "payload_files"}, indent=2))

if __name__ == "__main__":
    main()
