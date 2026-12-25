"""Bind the fixed source selection to completed original35 metadata.

This program reads text metadata and source bytes only. It never imports an
intake/controller module, opens the original ZIP, or invokes a proof tool.
It creates a separate frozen directory and preserves the reviewed draft.
"""
from pathlib import Path
import argparse
import hashlib
import json
import shutil

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent.parent
DRAFT = BASE / "draft"
OUT = BASE / "frozen"
CORE_SHA = "794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77"
REPORT_SHA = "1089cade973a166f34fc3792154e6768ccce382be47d98c2053c5e8ed5a3a491"
DRAFT_MANIFEST_SHA = "1ddd8e8b1db9b6e509a9270f0d3b8f22f28b84e01cb41ea805c981d4c8684819"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def load(path):
    return json.loads(path.read_text())

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--original-bindings", required=True, type=Path)
    ap.add_argument("--original-bindings-sha256", required=True)
    args = ap.parse_args()
    checks = []

    def check(name, ok):
        checks.append({"name": name, "passed": bool(ok)})
        if not ok:
            raise AssertionError(name)

    check("Fresh final source directory", not OUT.exists())
    draft_binding = load(BASE / "draft_file_bindings.json")
    for row in draft_binding["files"]:
        data = (DRAFT / row["path"]).read_bytes()
        check("Reviewed draft byte " + row["path"],
              sha(data) == row["sha256"] and len(data) == row["utf8_bytes"])
    old_manifest = load(DRAFT / "manifest.json")
    check("Reviewed draft manifest pin", sha((DRAFT / "manifest.json").read_bytes()) == DRAFT_MANIFEST_SHA)
    core = load(DRAFT / "lineage/original35/accepted501_core.json")
    check("Exact501 core", sha((DRAFT / "lineage/original35/accepted501_core.json").read_bytes()) == CORE_SHA)
    accepted = {r["module"]: r for r in core["pairs"]}
    check("Exact501 count", len(accepted) == 501)
    report_bytes = (BASE / "final_context_inputs/original35_metadata_report.json").read_bytes()
    check("Actual metadata report pin", sha(report_bytes) == REPORT_SHA)
    report = json.loads(report_bytes)
    binding_bytes = args.original_bindings.read_bytes()
    check("Exact final Env original35 binding", sha(binding_bytes) == args.original_bindings_sha256)
    binding = json.loads(binding_bytes)
    check("Final binding core", binding["accepted501_core_sha256"] == CORE_SHA)
    check("Final binding original identity", (binding["run"], binding["job"], binding["run_attempt"]) == (51802970569, 160150227511, 1))
    check("Final binding gate", binding["gate_sha256"] == report["original_gate"]["sha256"])
    check("Final binding metadata report", binding["metadata_report_sha256"] == REPORT_SHA)
    check("Final binding metadata context", binding["metadata_execution_context"] == "LOCAL_STDLIB_METADATA_ONLY")
    check("Final binding artifact", all(binding[k] == report["original_artifact"][v]
          for k, v in [("artifact_id", "id"), ("artifact_bytes", "bytes"), ("artifact_sha256", "sha256")]))
    check("Final binding original outcomes", binding["individual_passes"] == 13 and binding["individual_endpoint_audits"] == 24
          and len(binding["failed_modules"]) == 3 and len(binding["blocked_modules"]) == 13)

    # All required inputs have been checked before creating the output tree.
    shutil.copytree(DRAFT, OUT)
    history = OUT / "history/selection_draft_before_final_context"
    for name in ["manifest.json", "source_interface_review.json", "data_validation.json", "inventory.json", "README.md"]:
        dest = history / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((DRAFT / name).read_bytes())
    meta = OUT / "lineage/original35_metadata"
    meta.mkdir(parents=True, exist_ok=True)
    (meta / "original_completion35_bindings.json").write_bytes(binding_bytes)
    for name in ["original35_metadata_report.json", "original35_metadata_reader_authorization.json", "adoption.json"]:
        target_name = "history_reader_report_adoption_before_final_binding.json" if name == "adoption.json" else name
        (meta / target_name).write_bytes((BASE / "final_context_inputs" / name).read_bytes())
    updates_bytes = (BASE / "final_source_provenance_updates.json").read_bytes()
    updates = json.loads(updates_bytes)
    (meta / "history_source_publication_updates_plan.json").write_bytes(updates_bytes)
    authoring = OUT / "authoring"
    authoring.mkdir(parents=True, exist_ok=True)
    for name in ["build_selection.js", "collect_support.py", "assemble_draft_interface.py", "freeze_final_source.py"]:
        (authoring / name).write_bytes((BASE / name).read_bytes())
    (authoring / "scan_complete_headers.js").write_bytes((ROOT / "provenance/completion35_assembly/scan_complete_headers.js").read_bytes())

    manifest = load(OUT / "manifest.json")
    manifest["status"] = "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
    manifest["source_revision"] = 2
    context = manifest["accepted_context"]
    context.update({
        "original_completion35_bindings_sha256": sha(binding_bytes),
        "original_completion35_bindings_status": "EXACT_ORIGINAL35_CUSTODY_AND_LOCAL_METADATA_BOUND",
        "original_completion35_bindings_path": "lineage/original35_metadata/original_completion35_bindings.json",
        "metadata_execution_context": "LOCAL_STDLIB_METADATA_ONLY",
        "source_assembly_execution_context": "LOCAL_NODE_AND_PYTHON_TEXT_HASH_METADATA_ONLY",
        "metadata_report_sha256": REPORT_SHA,
        "metadata_reader_sha256": report["script_sha256"],
        "original_artifact_id": report["original_artifact"]["id"],
        "original_artifact_bytes": report["original_artifact"]["bytes"],
        "original_artifact_sha256": report["original_artifact"]["sha256"],
        "original_terminal_commit": updates["original35_terminal_commit"],
        "original_archive_reopened_by_source_assembler": False,
        "all_selected_proof_checks": "PENDING",
    })
    targets = {r["module"]: r for r in manifest["targets"]}
    for update in updates["updates"]:
        row = targets[update["module"]]
        check("Immutable publication unchanged source " + row["module"],
              row["source_sha256"] == update["source_sha256"] and row["source_utf8_bytes"] == update["source_utf8_bytes"])
        row["provenance"]["source_origin"] = update["source_origin"]
    for row in manifest["targets"]:
        data = (OUT / row["source_path"]).read_bytes()
        check("Selected source unchanged " + row["module"], sha(data) == row["source_sha256"] and len(data) == row["source_utf8_bytes"])
        check("Accepted source excluded " + row["module"], row["module"] not in accepted)
    check("Fixed24/61 selection", len(targets) == 24 and sum(len(r["endpoints"]) for r in targets.values()) == 61)
    check("Fixed268053 Lean bytes", sum(r["source_utf8_bytes"] for r in targets.values()) == 268053)
    check("Exact thirteen accepted tuples", len(manifest["accepted_direct_dependencies"]) == 13
          and all(accepted[r["module"]] == r for r in manifest["accepted_direct_dependencies"]))
    for name in ["registry.json", "endpoint_statements.json", "selected_sources.json"]:
        check("Unchanged selected interface " + name, (OUT / name).read_bytes() == (DRAFT / name).read_bytes())
    write(OUT / "manifest.json", manifest)
    validation = load(OUT / "data_validation.json")
    validation.update({
        "status": "PASS_LOCAL_FROZEN_SOURCE_DATA_AND_ACTUAL_ORIGINAL_CONTEXT",
        "manifest_sha256": sha((OUT / "manifest.json").read_bytes()),
        "registry_sha256": sha((OUT / "registry.json").read_bytes()),
        "final_context_checks": checks,
        "final_context_checks_passed": len(checks),
        "original35_metadata_report_sha256": REPORT_SHA,
        "original35_bindings_sha256": sha(binding_bytes),
        "accepted_core_exact501": True,
    })
    write(OUT / "data_validation.json", validation)
    aggregate = load(OUT / "source_interface_review.json")
    aggregate.update({
        "status": "PASS_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING",
        "source_revision": 2,
        "accepted_context": context,
        "manifest_sha256": sha((OUT / "manifest.json").read_bytes()),
        "validation_sha256": sha((OUT / "data_validation.json").read_bytes()),
        "source_commit_binding": {"status": "PENDING_FINAL_REVIEWED501_PARENT_AND_IMMUTABLE_SOURCE_ATTACHMENT", "actual_tree_readbacks_required": True},
        "limitations": "All selected native proof checks remain pending. Original35 custody and metadata are bound from Env's exact completed records. The assembler did not reopen the original archive, execute a proof/intake/checker, read accepted objects, or mutate a remote ref. Final immutable source attachment and controller adoption remain separate.",
    })
    aggregate["independent_root_selection_adoption"]["reviewed_draft_manifest_path"] = "history/selection_draft_before_final_context/manifest.json"
    aggregate["independent_root_selection_adoption"]["final_metadata_delta"] = "Only the actual original35 context and three Root-verified immutable source origins were added; selected Lean, registry, complete endpoint headers and all prior reviews remain exact."
    write(OUT / "source_interface_review.json", aggregate)
    (OUT / "README.md").write_text(
        "# Completion36 frozen source selection\n\n"
        "24 modules and61 endpoint audits: three reviewed original35 failure repairs,13 unchanged original35 blocked sources, and eight reviewed new sources. All501 accepted modules are excluded. The selected DAG has13 direct accepted imports and five terminal roots.\n\n"
        "The complete frozen35 history, all original failure lineages, current mathematical reviews and the reviewed pending-context draft are retained. Source assembly used local Node/Python text/hash metadata only. Env's completed original35 metadata report and exact original binding are included with their own local execution context; no recovery GitHub proof run is invented.\n\n"
        "All selected native proof gates remain pending. Immutable source attachment, reviewed501 intake/controller binding and Root's activation remain separate. The optional runtime exporter and evidence compression6 change belong to the controller output transport, not this mathematical selection.\n")
    files = [{"path": p.relative_to(OUT).as_posix(), "sha256": sha(p.read_bytes()), "utf8_bytes": p.stat().st_size}
             for p in sorted(OUT.rglob("*")) if p.is_file() and p != OUT / "inventory.json"]
    write(OUT / "inventory.json", {"schema": "p196-completion36-source-frozen-inventory/v1", "status": "FROZEN_SOURCE_CONTEXT_NATIVE_GATES_PENDING", "file_count_excluding_inventory": len(files), "files": files})
    final = [{"path": p.relative_to(OUT).as_posix(), "sha256": sha(p.read_bytes()), "utf8_bytes": p.stat().st_size}
             for p in sorted(OUT.rglob("*")) if p.is_file()]
    write(BASE / "source36_file_bindings.json", final)
    print(json.dumps({"status": "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING", "checks": len(checks), "files": len(final), "utf8_bytes": sum(r["utf8_bytes"] for r in final), "manifest_sha256": sha((OUT / "manifest.json").read_bytes()), "aggregate_sha256": sha((OUT / "source_interface_review.json").read_bytes()), "registry_sha256": sha((OUT / "registry.json").read_bytes())}, indent=2))

if __name__ == "__main__":
    main()
