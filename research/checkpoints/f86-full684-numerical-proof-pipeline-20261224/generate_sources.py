#!/usr/bin/env python3
"""Render inactive proof SOURCE text from locked emitted metadata only.

This program does not parse/evaluate sparse entries, call any numerical
predicate, invoke Lean/Lake, run a solver, traverse a graph, or emit data arrays.
It creates no active canonical source, registry, workflow, or acceptance record.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
from pathlib import Path, PurePosixPath
from string import Template

ROOT = Path(__file__).resolve().parent
PREFIX = "P196.PeriodicCapReturn.Full684QuadCertificate"
NS = "PeriodicCapReturn.Full684QuadCertificate"
CUTS = (0, 1, 2)
PHASES = 228
PILOT = (2, 129)
STATUS = "UNCOMPILED_NUMERICAL_PROOF_SOURCE_ONLY"

def fail(message):
    raise RuntimeError(message)

def require(condition, message):
    if not condition:
        fail(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()

def checked_bytes(path, expected):
    data = path.read_bytes()
    require(len(data) == expected["bytes"], f"Size mismatch: {path}")
    require(sha(data) == expected["sha256"], f"SHA256 mismatch: {path}")
    return data

def safe_relative(value):
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts, f"Unsafe path: {value}")
    return path

def source_path(module):
    return "sources/" + module.replace(".", "/") + ".lean.txt"

def read_original_metadata(recovered_root, lock):
    originals = {}
    receipts = []
    for cut in CUTS:
        record = lock["cuts"][str(cut)]
        directory = recovered_root / f"cut{cut}" / "emitted"
        manifest_raw = checked_bytes(directory / "source_manifest.json", record["manifest"])
        inventory_raw = checked_bytes(directory / "SOURCE_INVENTORY.json", record["inventory"])
        manifest = json.loads(manifest_raw)
        inventory = json.loads(inventory_raw)
        require(isinstance(manifest.get("files"), dict), "Original manifest shape mismatch")
        sources = inventory.get("sources")
        require(isinstance(sources, list), "Original inventory shape mismatch")
        expected = {f"{PREFIX}.Cut{cut}.Periods", f"{PREFIX}.Cut{cut}.Global"}
        expected.update(f"{PREFIX}.Cut{cut}.Phase{t:03}" for t in range(PHASES))
        if cut == 2:
            expected.update(f"{PREFIX}.Cut2.{name}"
                            for name in ("Lookup", "Pilot129", "PilotTransport129"))
        observed = set()
        for item in sources:
            module = item["module"]
            relative = item["path"]
            safe_relative(relative)
            require(module in expected, f"Unexpected original module: {module}")
            require(module not in observed, f"Duplicate original module: {module}")
            require(relative == source_path(module), f"Module/path mismatch: {module}")
            observed.add(module)
            require(relative in manifest["files"], f"Original source lacks manifest: {relative}")
            binding = manifest["files"][relative]
            require(item["sha256"] == binding["sha256"], f"Metadata SHA mismatch: {module}")
            require(item["bytes"] == binding["bytes"], f"Metadata size mismatch: {module}")
            require(re.fullmatch("[0-9a-f]{64}", binding["sha256"]) is not None,
                    f"Malformed source pin: {module}")
            require(isinstance(binding["bytes"], int) and binding["bytes"] > 0,
                    f"Malformed source size: {module}")
            originals[module] = {
                "module": module,
                "recovered_relative_path": f"cut{cut}/emitted/{relative}",
                "original_manifest_relative_path": relative,
                "sha256": binding["sha256"],
                "bytes": binding["bytes"],
                "mode": item.get("mode"),
                "original_emission_cut": cut,
                "status": "EXACT_ORIGINAL_SOURCE_UNCOMPILED",
                "copy_or_regeneration_performed": False,
            }
        require(observed == expected, f"Missing original source for cut {cut}")
        receipts.append({
            "cut": cut,
            "manifest": record["manifest"],
            "inventory": record["inventory"],
            "original_sources": len(observed),
        })
    require(len(originals) == 693, "Expected exactly 693 original emitted source modules")
    for module, binding in lock["critical_original_sources"].items():
        require(module in originals, f"Missing critical original source: {module}")
        for key in ("sha256", "bytes"):
            require(originals[module][key] == binding[key],
                    f"Critical original {key} changed: {module}")
    return originals, receipts

def templates(lock):
    result = {}
    for relative, binding in lock["templates"].items():
        raw = checked_bytes(ROOT / safe_relative(relative), binding)
        result[Path(relative).name] = Template(raw.decode())
    return result

def rendered_source(module, endpoint, kind, cut, phase, text, original_imports):
    require(text.endswith("\n"), "Source must have a final newline")
    require(re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", text) is None,
            f"Prohibited proof escape in {module}")
    require(text.count("#print axioms ") == 1, f"Endpoint audit missing: {module}")
    imports = [line[7:] for line in text.splitlines() if line.startswith("import ")]
    require(len(imports) == len(set(imports)), f"Duplicate imports in {module}")
    if kind in ("sparse_row", "original_root"):
        require(len(re.findall(r"\bdecide\b", text)) == 1, f"Numerical site mismatch: {module}")
    else:
        require(re.search(r"\bdecide\b", text) is None, f"Unexpected numeric assembly: {module}")
    return {
        "module": module,
        "path": source_path(module),
        "endpoint": endpoint,
        "kind": kind,
        "cut": cut,
        "phase": phase,
        "imports": imports,
        "original_imports": original_imports,
        "sha256": sha(text.encode()),
        "bytes": len(text.encode()),
        "ordinary_decide_sites": int(kind in ("sparse_row", "original_root")),
        "status": STATUS,
        "accepted_source_sha256": None,
        "accepted_object_sha256": None,
        "accepted_replay_key": None,
    }

def transport(cut, phase):
    global_cert = f"{NS}.Cut{cut}.certificate"
    row_ns = f"{NS}.Cut{cut}.SparseChecks.Phase{phase:03}"
    return f"""private theorem row{phase:03}_global_checked :
    rowB {global_cert} {cut} {phase}=true := by
  calc
    rowB {global_cert} {cut} {phase} =
        rowB {row_ns}.localCertificate {cut} {phase} :=
      rowB_congr_at {global_cert} {row_ns}.localCertificate
        {cut} {phase} (by intro A; rfl) (by intro B; rfl) (by intro r; rfl)
    _ = true := {row_ns}.checked

"""

def fin_cases(names):
    require(len(names) == PHASES, "Missing phase equation")
    result = "(fun i : Fin 0 => Fin.elim0 i)"
    for phase in reversed(range(PHASES)):
        n = PHASES - phase - 1
        result = f"(Fin.cases (n := {n}) {names[phase]}\n      {result})"
    return "    " + result

def render_all(originals, template_map):
    files = {}
    modules = []
    phase_coverage = []
    for cut in CUTS:
        cut_modules = []
        base = f"{PREFIX}.Cut{cut}"
        public_ns = f"{NS}.Cut{cut}.SparseChecks"
        globals_for_dispatch = []
        assembly_imports = []
        transports = []
        for phase in range(PHASES):
            nxt = (phase + 1) % PHASES
            original_source = originals[f"{base}.Phase{phase:03}"]
            original_target = originals[f"{base}.Phase{nxt:03}"]
            original_periods = originals[f"{base}.Periods"]
            if (cut, phase) == PILOT:
                assembly_imports.append(f"import {PREFIX}.Cut2.PilotTransport129")
                globals_for_dispatch.append(f"{NS}.Cut2.row129_global_checked")
                coverage = {
                    "cut": cut, "phase": phase, "next_phase": nxt,
                    "kind": "REUSE_ORIGINAL_PILOT_NO_NEW_NUMERICAL_PROOF",
                    "global_endpoint": f"{NS}.Cut2.row129_global_checked",
                    "original_numeric_endpoint": f"{NS}.Cut2.row129_checked",
                    "original_pilot": originals[f"{PREFIX}.Cut2.Pilot129"],
                    "original_transport": originals[f"{PREFIX}.Cut2.PilotTransport129"],
                    "new_numeric_source": None,
                    "requires_genuine_original_pilot_acceptance": True,
                    "actual_pilot_acceptance": None,
                }
            else:
                module = f"{base}.SparseChecks.Phase{phase:03}"
                endpoint = f"{public_ns}.Phase{phase:03}.checked"
                text = template_map["RowSparseCheck.lean.template.txt"].substitute(
                    cut=cut, phase=phase, phase3=f"{phase:03}",
                    next=nxt, next3=f"{nxt:03}")
                files[source_path(module)] = text.encode()
                original_imports = [
                    f"{base}.Periods", f"{base}.Phase{phase:03}", f"{base}.Phase{nxt:03}"
                ]
                modules.append(rendered_source(module, endpoint, "sparse_row",
                                                cut, phase, text, original_imports))
                cut_modules.append(modules[-1])
                assembly_imports.append(f"import {module}")
                globals_for_dispatch.append(f"row{phase:03}_global_checked")
                transports.append(transport(cut, phase))
                coverage = {
                    "cut": cut, "phase": phase, "next_phase": nxt,
                    "kind": "NEW_SPARSE_OBLIGATION_FOR_ORIGINAL_ROWB",
                    "local_endpoint": endpoint,
                    "new_numeric_source": source_path(module),
                    "global_endpoint_private_name": f"row{phase:03}_global_checked",
                    "coverage_lemma":
                        f"{NS}.SparseCoverage.rowB_of_sparseRowB",
                    "transport_lemma": f"{NS}.Cut2.rowB_congr_at",
                    "complete_local_certificate_rows": [phase, nxt],
                    "chunking_enabled": False,
                    "chunk_size": None,
                }
            coverage["original_source_row"] = original_source
            coverage["original_target_row"] = original_target
            coverage["original_periods"] = original_periods
            coverage["original_successor_tests"] = {
                "definition": f"{NS}.edgeCheckB",
                "source_definition_sha256":
                    "5dd69d7b16942e0f4d8ec0e40d4c9c1111f07d33dcd9acb65574b3c3a7b4d48d",
                "d_values": list(range(19)), "e_values": [0, 1],
                "witness_count": 38, "modified_or_evaluated_here": False,
            }
            phase_coverage.append(coverage)

        root_module = f"{base}.SparseChecks.Roots"
        root_endpoint = f"{public_ns}.Roots.checked"
        root_text = template_map["RootCheck.lean.template.txt"].substitute(cut=cut)
        files[source_path(root_module)] = root_text.encode()
        modules.append(rendered_source(
            root_module, root_endpoint, "original_root", cut, None, root_text,
            [f"{base}.Periods", f"{base}.Phase000"]))
        cut_modules.append(modules[-1])
        assembly_imports.append(f"import {root_module}")

        complete_module = f"{base}.SparseChecks.Complete"
        complete_endpoint = f"{public_ns}.checkB_checked"
        complete_text = template_map["GlobalAssembly.lean.template.txt"].substitute(
            cut=cut, imports="\n".join(assembly_imports),
            transports="".join(transports), fin_cases=fin_cases(globals_for_dispatch))
        files[source_path(complete_module)] = complete_text.encode()
        originals_used = [f"{base}.Global"]
        if cut == 2:
            originals_used.append(f"{PREFIX}.Cut2.PilotTransport129")
        modules.append(rendered_source(
            complete_module, complete_endpoint, "propositional_complete_check",
            cut, None, complete_text, originals_used))
        cut_modules.append(modules[-1])
        require(complete_text.count("Fin.cases (n :=") == PHASES,
                f"Finite dispatch does not cover every phase for cut {cut}")
        require(complete_text.count("rowB_congr_at ") == PHASES - int(cut == 2),
                f"Transport count mismatch for cut {cut}")

        project = f"Full684QuadCut{cut}SparseChecks"
        registry = {project: {
            "id": f"full684-quad-cut{cut}-sparse-checks",
            "title": f"Cut{cut} complete original sparse-certificate obligations",
            "scope": "INACTIVE UNCOMPILED source inventory. All original 228 row equations "
                     "and original rootB; no accepted numerical result or cap exclusion.",
            "roots": [complete_module],
            "modules": [m["module"] for m in cut_modules],
            "endpoints": [m["endpoint"] for m in cut_modules],
            "endpoint_modules": {m["endpoint"]: m["module"] for m in cut_modules},
        }}
        files[f"registries/{project}.json"] = json_bytes(registry)
        note = (
            f"# {project}\n\n"
            "Status: UNCOMPILED source-only candidate; inactive registry.\n"
            "The original sparse arrays, period lookup and physical checker are unchanged.\n"
            "Each row uses both complete adjacent arrays and all original 38 witnesses.\n"
            "Every one of the 228 phase equations is required, including phase227 to phase0.\n"
            "RootB retains rootsFromPairs(RightRootSixteen.rootPairs cut), without a survivor filter.\n"
            "Global assembly uses the existing rowB_congr_at and checkB_of_rows APIs.\n"
            "Cut2 phase129 reuses the original Pilot129 and PilotTransport129 only.\n"
            "All numerical compilation waits for the original pilot's observed result.\n"
            "Chunking is disabled; no chunk size is selected or benchmarked.\n"
            "No mathematical acceptance, cap existence, exclusion or P196 conclusion is claimed.\n"
        )
        files[f"notes/{project}.md"] = note.encode()

    require(len(phase_coverage) == 684, "Expected all three complete phase sets")
    require({(x["cut"], x["phase"]) for x in phase_coverage} ==
            {(s, t) for s in CUTS for t in range(PHASES)}, "Phase omission/duplication")
    require(sum(x["kind"] == "REUSE_ORIGINAL_PILOT_NO_NEW_NUMERICAL_PROOF"
                for x in phase_coverage) == 1, "Original pilot reuse count")
    require(len(modules) == 689, "Expected 683 row leaves, 3 roots, 3 assemblies")
    require(len({m["module"] for m in modules}) == len(modules), "Duplicate module")
    require(len({m["endpoint"] for m in modules}) == len(modules), "Duplicate endpoint")
    require(sum(m["ordinary_decide_sites"] for m in modules) == 686,
            "Expected only new 683 row and 3 root numerical obligations")
    forbidden_pilot = source_path(f"{PREFIX}.Cut2.SparseChecks.Phase129")
    require(forbidden_pilot not in files, "Never regenerate the original pilot check")
    require(not any(m["module"] in originals for m in modules),
            "A new proof module would overwrite an original module")
    require(all("def entries :" not in b.decode()
                and "def periodEntries :" not in b.decode()
                for p, b in files.items() if p.endswith(".lean.txt")),
            "Data arrays must not be generated")
    return files, modules, phase_coverage

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recovered-source-root", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    recovered = args.recovered_source_root.resolve(strict=True)
    output = args.out.resolve()
    require(not output.exists(), "Output must be a new inactive directory")
    require(not output.is_relative_to(recovered) and
            not recovered.is_relative_to(output), "Output may not overlap original sources")

    lock_raw = (ROOT / "INPUT_LOCK.json").read_bytes()
    lock = json.loads(lock_raw)
    require(lock["status"] == STATUS and lock["ready"] is False, "Inactive lock required")
    require(lock["chunking"]["enabled"] is False and lock["chunking"]["size"] is None,
            "No chunk choice is authorized")
    require(lock["numerical_execution_authorized"] is False, "Source-only generator")
    original_sources, metadata_receipts = read_original_metadata(recovered, lock)
    template_map = templates(lock)
    files, modules, phase_coverage = render_all(original_sources, template_map)

    by_cut = {
        str(s): {
            "new_row_modules": sum(m["cut"] == s and m["kind"] == "sparse_row" for m in modules),
            "new_root_modules": 1, "new_assembly_modules": 1,
            "all_phase_obligations": PHASES,
            "existing_original_pilot_rows": int(s == 2),
            "final_endpoint": f"{NS}.Cut{s}.SparseChecks.checkB_checked",
            "original_certificate": f"{NS}.Cut{s}.certificate",
            "original_root_expression": f"rootsFromPairs (RightRootSixteen.rootPairs {s})",
        } for s in CUTS
    }
    inventory = {
        "schema": "f86-numerical-proof-source-inventory-v1",
        "status": STATUS, "ready": False,
        "new_modules": modules, "new_module_count": len(modules),
        "new_endpoint_count": len(modules), "by_cut": by_cut,
        "all_original_emitted_sources": original_sources,
        "original_emitted_source_count": len(original_sources),
        "original_pilot_reused_unchanged": True,
        "actual_original_pilot_acceptance": None,
        "accepted_export": None, "accepted_source_equivalent_baseline": None,
        "definitions_or_data_changed": False,
        "numerical_checks_run": False, "source_text_only": True,
        "upstream_api_resolution": lock["api_dependency_resolution"],
        "future_intake_must_authenticate_every_import_body_and_accepted_object": True,
        "future_intake_must_reuse_genuine_original_pilot_object_without_rebuild": True,
    }
    files["SOURCE_INVENTORY.json"] = json_bytes(inventory)
    files["PHASE_COVERAGE.json"] = json_bytes({
        "status": STATUS,
        "all_684_phase_obligations": phase_coverage,
        "selected_subset": False,
        "closing_successor_phase": {"227": 0},
        "numerical_checks_run": False,
    })
    files["GENERATION_RECEIPT.json"] = json_bytes({
        "status": "SOURCE_TEXT_RENDERED_NO_NUMERICAL_EXECUTION",
        "generator_sha256": sha(Path(__file__).read_bytes()),
        "input_lock_sha256": sha(lock_raw),
        "template_bindings": lock["templates"],
        "original_metadata_bindings": metadata_receipts,
        "prior_authenticated_source_recovery": lock["source_recovery"],
        "new_proof_source_modules": len(modules),
        "new_root_numerical_obligations": 3,
        "new_sparse_row_numerical_obligations": 683,
        "existing_pilot_numerical_obligations_reused": 1,
        "new_numerical_obligations_executed": 0,
        "Lean_invocations": 0, "checker_invocations": 0,
        "graph_or_SCC_traversals": 0, "data_emitter_invocations": 0,
        "original_source_bodies_written": 0,
        "original_source_body_rehash_performed_by_this_generator": False,
        "metadata_only_authentication_is_not_future_compile_acceptance": True,
        "chunking": lock["chunking"],
        "syntax_validation": "Python ast.parse only; Lean source remains uncompiled",
    })
    manifest = {
        "schema": "f86-source-manifest-v1", "status": STATUS,
        "files": {p: {"sha256": sha(b), "bytes": len(b)} for p, b in sorted(files.items())},
    }
    files["source_manifest.json"] = json_bytes(manifest)
    output.mkdir(parents=True, exist_ok=False)
    for relative, data in sorted(files.items()):
        target = output / safe_relative(relative)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        require(target.read_bytes() == data, f"Readback mismatch: {relative}")
    print(json.dumps({
        "status": STATUS, "output": str(output),
        "new_modules": len(modules), "all_phase_obligations": len(phase_coverage),
        "reused_original_pilot": 1, "files": len(files),
        "manifest_sha256": sha(files["source_manifest.json"]),
        "generation_receipt_sha256": sha(files["GENERATION_RECEIPT.json"]),
        "Lean_or_numerical_execution": False,
    }, sort_keys=True))

if __name__ == "__main__":
    ast.parse(Path(__file__).read_text())
    main()
