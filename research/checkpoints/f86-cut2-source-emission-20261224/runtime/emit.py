#!/usr/bin/env python3
"""Emit Lean source from the already completed cut2 SCC artifact.
No physical evaluator, graph traversal, solver, Lean process, or network call
exists in this program. All generated equations remain UNCOMPILED until the
separately reviewed official Lean gate actually checks them.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import sys
import time
import traceback

SPEC_SHA256 = "70ee59d34ddef5f5577fd4cf5d4a5672eef6a6c2a7ca7b89a219e6157b2c9a14"
MIN_FREE = 64 * 1024 * 1024
PREFIX = "P196.PeriodicCapReturn.Full684QuadCertificate.Cut2"
NAMESPACE = "PeriodicCapReturn.Full684QuadCertificate.Cut2"
SOURCE_DIR = "sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def natural(value, field, upper=None):
    require(type(value) is int and value >= 0, field + " must be a natural number")
    if upper is not None:
        require(value < upper, field + " is out of range")
    return value


def member(root, relative):
    p = PurePosixPath(relative)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts,
            "unsafe member path")
    base = root.resolve()
    path = (base / Path(*p.parts)).resolve()
    require(os.path.commonpath([str(base), str(path)]) == str(base),
            "member escapes root")
    return path


def pinned(root, descriptor):
    path = member(root, descriptor["path"])
    raw = path.read_bytes()
    require(len(raw) == descriptor["bytes"], "size mismatch: " + descriptor["path"])
    require(sha256(raw) == descriptor["sha256"], "hash mismatch: " + descriptor["path"])
    return raw


def disk_guard(path):
    require(shutil.disk_usage(path).free >= MIN_FREE,
            "unchanged64MiB output-space guard")


def atomic_write(root, relative, raw, guard):
    disk_guard(guard)
    path = member(root, relative)
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists(), "refusing to overwrite " + relative)
    tmp = path.with_name(path.name + ".part")
    with tmp.open("xb") as out:
        os.fchmod(out.fileno(), 0o644)
        out.write(raw)
        out.flush()
        os.fsync(out.fileno())
    # link() is an atomic no-overwrite publication on the same filesystem.
    os.link(tmp, path)
    tmp.unlink()
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return {"sha256": sha256(raw), "bytes": len(raw), "mode": 0o644}


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


def lean_header(imports, namespace):
    return ("\n".join("import " + m for m in imports) + "\n\n"
            "namespace " + namespace + "\n"
            "set_option autoImplicit false\n"
            "set_option Elab.async false\n"
            "set_option maxRecDepth 20000\n"
            "set_option maxHeartbeats 20000000\n\n")


def phase_source(phase, rows, source_sha):
    namespace = NAMESPACE + ".Phase%03d" % phase
    text = lean_header([PREFIX + ".Lookup"], namespace)
    text += ("/- Exact sparse rows from phases/%03d.json, SHA256 %s.\n"
             "The original color column was verified zero before retaining code/rank.\n"
             "These are untrusted certificate data; no check is assumed. -/\n" %
             (phase, source_sha))
    text += "def entries : Array SparseEntry := #[\n"
    text += ",\n".join("  ⟨%d,%d⟩" % (row[0], row[1]) for row in rows)
    text += "\n]\n\nend " + namespace + "\n"
    return text.encode("utf-8")


def periods_source(records, source_sha):
    text = lean_header([PREFIX + ".Lookup"], NAMESPACE)
    text += ("/- Exact root-rank periods from root_components.json, SHA256 %s.\n"
             "All unlisted ranks use the Lookup default1. -/\n" % source_sha)
    text += "def periodEntries : Array PeriodEntry := #[\n"
    text += ",\n".join("  ⟨%d,%d⟩" % (r["rank"], r["divisor"]) for r in records)
    text += "\n]\n\nend " + NAMESPACE + "\n"
    return text.encode("utf-8")


def global_source():
    imports = [PREFIX + ".Periods"] + [PREFIX + ".Phase%03d" % t for t in range(228)]
    text = lean_header(imports, NAMESPACE)
    text += ("/- Complete sparse domain, with all228 phase definitions shared\n"
             "byte-for-byte with every pilot or later row-check module. -/\n"
             "def rows : Nat → Array SparseEntry\n")
    text += "".join("  | %d => Phase%03d.entries\n" % (t, t) for t in range(228))
    text += "  | _ => #[]\n\n"
    text += "def certificate : Certificate :=\n  sparseCertificate rows periodEntries\n\n"
    text += "end " + NAMESPACE + "\n"
    return text.encode("utf-8")


def verify_checker(checker_root, spec):
    result = {}
    for name, pin in spec["checker"]["files"].items():
        raw = pinned(checker_root, {"path": name, **pin})
        result[name] = {"sha256": sha256(raw), "bytes": len(raw)}
    return result


def verify_certificate(root, spec):
    raw = pinned(root, spec["certificate"])
    cert = json.loads(raw)
    expected = spec["expected"]
    checks = {
        "schema": "p196-right-quad-scc-color-candidate-v1",
        "status": "CANDIDATE_REQUIRES_LEAN_COVERAGE_AND_SOUNDNESS",
        "run_id": spec["original_artifact"]["original_native_run"],
        "cut": expected["cut"], "physical_period": expected["period"],
        "memo_phases": expected["phases"], "base": expected["base"],
        "state_cells": expected["cells"], "vertices": expected["vertices"],
        "edges": expected["edges"], "unresolved_root_components": [],
        "original_transition_evaluations_performed": 0, "original_analyze_calls": 0,
        "Lean_compiled": False, "physical_cap_claimed": False, "P196_resolved": False,
    }
    for key, value in checks.items():
        require(cert.get(key) == value, "certificate field mismatch: " + key)
    require(len(cert["phase_files"]) == 228, "incomplete phase descriptors")
    for phase, pin in enumerate(cert["phase_files"]):
        require(pin["path"] == "phases/%03d.json" % phase, "phase descriptor order")
        natural(pin["nodes"], "phase nodes", 19 ** 4 + 1)
        natural(pin["bytes"], "phase bytes")
        require(re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None, "phase hash")
    require(sum(p["nodes"] for p in cert["phase_files"]) == expected["vertices"],
            "phase counts do not cover declared vertices")
    require(min(range(228), key=lambda t: (cert["phase_files"][t]["nodes"], t)) == 129,
            "pilot no longer matches minimum actual phase count")
    require(cert["phase_files"][129]["nodes"] == spec["pilot"]["source_nodes"],
            "pilot source count")
    require(cert["phase_files"][130]["nodes"] == spec["pilot"]["target_nodes"],
            "pilot target count")
    return cert, raw


def verify_root_records(root, cert, spec):
    component_raw = pinned(root, cert["root_components"])
    roots_raw = pinned(root, cert["roots"])
    records, roots = json.loads(component_raw), json.loads(roots_raw)
    require(type(records) is list and len(records) == spec["expected"]["root_components"],
            "root component record count")
    last = -1
    counts = {"bulk_head": 0, "period_blocked": 0}
    periods = {}
    for record in records:
        rank = natural(record["rank"], "root rank", cert["vertices"])
        require(rank > last, "root-rank records not strictly sorted")
        last = rank
        natural(record["vertices"], "component size", cert["vertices"] + 1)
        require(record["vertices"] > 0, "empty root component")
        kind = record["kind"]
        require(kind in counts, "unclassified root component")
        counts[kind] += 1
        divisor = natural(record["divisor"], "root period")
        if kind == "bulk_head":
            require(divisor == 0, "bulk period must be0")
        else:
            require(divisor == 685 and record["vertices"] == 1
                    and record["internal_edges"] == 0,
                    "this source is pinned to the completed cut2 acyclic records")
        periods[rank] = divisor
    require(counts["bulk_head"] == spec["expected"]["root_bulk_components"]
            and counts["period_blocked"] == spec["expected"]["root_blocked_components"],
            "root classification counts")
    require(type(roots) is list and len(roots) == spec["expected"]["roots"],
            "root list count")
    roots_by_code = {}
    for row in roots:
        require(type(row) is list and len(row) == 2, "root entry shape")
        code = natural(row[0], "root code", 19 ** 4)
        rank = natural(row[1], "root rank", cert["vertices"])
        require(code not in roots_by_code and rank in periods, "root entry binding")
        roots_by_code[code] = rank
    return records, roots_by_code, component_raw, roots_raw, counts


def verify_phase(root, phase, pin, vertices):
    raw = pinned(root, pin)
    data = json.loads(raw)
    require(type(data) is dict and data.get("phase") == phase, "phase identity")
    natural(data["bulk_head"], "native bulk-head metadata", 19)
    rows = data["nodes"]
    require(type(rows) is list and len(rows) == pin["nodes"], "phase node count")
    previous = -1
    nonzero_colors = 0
    blocks = [0] * 361
    for row in rows:
        require(type(row) is list and len(row) == 3, "sparse record shape")
        code = natural(row[0], "sparse code", 19 ** 4)
        natural(row[1], "sparse rank", vertices)
        color = natural(row[2], "sparse color")
        require(color == 0, "nonzero authenticated color: no zero-color projection allowed")
        require(code > previous, "phase codes must be strictly increasing")
        previous = code
        nonzero_colors += color != 0
        blocks[code // (19 ** 2)] += 1
    return raw, rows, {"phase": phase, "nodes": len(rows),
                       "nonzero_colors": nonzero_colors,
                       "first_two_cell_block_counts": blocks,
                       "bulk_head_metadata": data["bulk_head"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-sha256", required=True,
                        help="independently reviewed SHA256 of this exact emitter source")
    parser.add_argument("--spec", default=str(Path(__file__).with_name("INPUT_SPEC.json")))
    parser.add_argument("--certificate-dir", required=True)
    parser.add_argument("--checker-root", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--guard-root")
    args = parser.parse_args()
    own_raw = Path(__file__).read_bytes()
    require(re.fullmatch(r"[0-9a-f]{64}", args.source_sha256) is not None
            and sha256(own_raw) == args.source_sha256, "reviewed emitter source binding")
    spec_raw = Path(args.spec).read_bytes()
    require(sha256(spec_raw) == SPEC_SHA256, "frozen input specification binding")
    spec = json.loads(spec_raw)
    require(spec["schema"] == "p196-cut2-certificate-emitter-input-v1", "specification schema")
    source_root = Path(__file__).resolve().parent
    static = {}
    for name, pin in spec["static_sources"].items():
        static[name] = pinned(source_root, {"path": name, **pin})
    checker_bindings = verify_checker(Path(args.checker_root), spec)
    certificate_root = Path(args.certificate_dir).resolve()
    cert, cert_raw = verify_certificate(certificate_root, spec)
    records, roots_by_code, component_raw, roots_raw, kinds = verify_root_records(
        certificate_root, cert, spec)
    out = Path(args.out).absolute()
    require(not out.exists(), "output directory must be fresh")
    out.parent.mkdir(parents=True, exist_ok=True)
    guard = Path(args.guard_root).resolve() if args.guard_root else out.parent.resolve()
    disk_guard(guard)
    out.mkdir()
    started = time.monotonic()
    stage = "intent"
    files, inventory, phase_stats, input_bindings = {}, [], [], []
    def write(relative, raw):
        receipt = atomic_write(out, relative, raw, guard)
        files[relative] = {k: receipt[k] for k in ("sha256", "bytes")}
        return receipt
    def source(name, raw, input_origin):
        relative = SOURCE_DIR + "/" + name + ".lean.txt"
        receipt = write(relative, raw)
        inventory.append({"module": PREFIX + "." + name,
                          "path": relative, **receipt, "input_origin": input_origin,
                          "Lean_compiled": False})
    try:
        write("EMISSION_INTENT.json", json_bytes({
            "status": "SOURCE_EMISSION_STARTED_NO_LEAN_OR_GRAPH_EXECUTION",
            "emitter_sha256": sha256(own_raw), "spec_sha256": sha256(spec_raw),
            "certificate_sha256": sha256(cert_raw), "original_artifact": spec["original_artifact"],
            "physical_queries_authorized": False, "SCC_traversals_authorized": False,
            "Lean_processes_authorized": False, "guard_bytes": MIN_FREE}))
        stage = "static_lookup"
        source("Lookup", static["Lookup.lean.txt"], {"static_source": "Lookup.lean.txt"})
        source("Periods", periods_source(records, cert["root_components"]["sha256"]),
               cert["root_components"])
        write("provenance/CERTIFICATE.json", cert_raw)
        write("provenance/root_components.json", component_raw)
        write("provenance/roots.json", roots_raw)
        for phase, pin in enumerate(cert["phase_files"]):
            stage = "phase_%03d" % phase
            raw, rows, stats = verify_phase(certificate_root, phase, pin, cert["vertices"])
            if phase == 0:
                observed = {code: rank for code, rank, color in rows if code in roots_by_code}
                require(observed == roots_by_code, "root codes/ranks do not match phase0")
            source("Phase%03d" % phase, phase_source(phase, rows, pin["sha256"]), pin)
            input_bindings.append({"phase": phase, **pin})
            phase_stats.append(stats)
            print(json.dumps({"phase_committed": phase, "nodes": len(rows),
                              "source_sha256": inventory[-1]["sha256"]}), flush=True)
        stage = "global_and_pilot"
        source("Global", global_source(), {"phase_definitions": 228, "period_default": 1})
        source("Pilot129", static["Pilot129.lean.txt"], {"static_source": "Pilot129.lean.txt",
                                                      "actual_phases": [129, 130]})
        source("PilotTransport129", static["PilotTransport129.lean.txt"],
               {"static_source": "PilotTransport129.lean.txt", "numeric_check_repeated": False})
        require(len(inventory) == 233, "generated module inventory count")
        pilot_modules = [PREFIX + "." + name for name in
                         ("Lookup", "Periods", "Phase129", "Phase130", "Pilot129")]
        registry = {
            "Full684QuadCut2Pilot129": {
                "id": "full684-quad-cut2-pilot129",
                "title": "First exact sparse certificate row129 kernel pilot",
                "scope": "Source emitted only. No accepted equation, complete checkB, head forcing or cap exclusion is claimed.",
                "roots": [PREFIX + ".Pilot129"], "modules": pilot_modules,
                "endpoints": [NAMESPACE + ".findLabel_color_zero",
                              NAMESPACE + ".rowB_congr_at", NAMESPACE + ".row129_checked"],
                "endpoint_modules": {
                    NAMESPACE + ".findLabel_color_zero": PREFIX + ".Lookup",
                    NAMESPACE + ".rowB_congr_at": PREFIX + ".Lookup",
                    NAMESPACE + ".row129_checked": PREFIX + ".Pilot129"}}}
        write("REGISTRY_PILOT.json", json_bytes(registry))
        write("SOURCE_INVENTORY.json", json_bytes({
            "status": "UNCOMPILED_GENERATED_SOURCE", "sources": inventory,
            "pilot_modules": pilot_modules,
            "future_transport_endpoint": NAMESPACE + ".row129_global_checked",
            "full_certificate_module": PREFIX + ".Global",
            "numerical_rows_claimed_checked": []}))
        write("INPUT_BINDINGS.json", json_bytes({
            "certificate": spec["certificate"], "original_artifact": spec["original_artifact"],
            "checker": {"commit": spec["checker"]["commit"], "files": checker_bindings},
            "phase_files": input_bindings, "root_components": cert["root_components"],
            "roots": cert["roots"], "root_kinds": kinds,
            "emitter_source_sha256": sha256(own_raw), "spec_sha256": SPEC_SHA256,
            "static_sources": spec["static_sources"],
            "zero_color_projection": spec["zero_color_projection"]}))
        write("PHASE_STATISTICS.json", json_bytes({
            "origin": "Hash-verified certificate fields only; no transition or SCC evaluation.",
            "phases": phase_stats, "total_nodes": sum(x["nodes"] for x in phase_stats),
            "total_nonzero_colors": sum(x["nonzero_colors"] for x in phase_stats),
            "pilot": spec["pilot"]}))
        write("PILOT_SCOPE.json", json_bytes({
            "status": "UNCOMPILED_PERFORMANCE_PILOT",
            "phase": 129, "successor": 130, "labelled_source_nodes": 1473,
            "labelled_target_nodes": 12086, "bounded_source_tuples_checked": 19 ** 4,
            "physical_witnesses_per_labelled_source": 38,
            "total_lookup_source_domain_is_sparse": False,
            "sparse_storage_omits_no_required_source_check": True,
            "row_equation": "rowB pilotCertificate 2 129 = true",
            "method": "by decide; ordinary kernel reduction, no native_decide",
            "period_map_default": 1, "lookup_fuel": 32,
            "original_colors_required_zero": True, "returned_label_color": 0,
            "global_transport": "PilotTransport129 reuses the identical two row definitions and period lookup through rowB_congr_at.",
            "global_checkB_equation_claimed": False, "all_other_rows_still_require_checks": True}))
        readme = (
            "# Cut2 sparse Lean certificate sources\n\n"
            "All files are uncompiled generated source until the official gate reports success.\n"
            "Every phase payload was hash-checked against the completed original artifact.\n"
            "No physical evaluator, SCC traversal, solver, or Lean process was run by this emitter.\n"
            "Sparse lookup has bounded fuel and checks exact code equality before returning a label.\n"
            "Every authenticated color was checked zero; labels return zero by construction.\n"
            "The original complete rowB checks every bounded four-tuple and all38 physical witnesses per labelled source.\n"
            "Root bulk ranks have period0, blocked ranks685, and unlisted ranks default1.\n"
            "Pilot129 imports only the exact rows129/130 plus the shared lookup and period map.\n"
            "Its equation remains unproved until actual kernel checking.\n"
            "PilotTransport129 reuses that equation for the complete byte-identical global rows.\n"
            "Every remaining row/root check is still mandatory before universal head forcing.\n"
            "No cap exclusion or P196 result is asserted here.\n")
        write("README.md", readme.encode("utf-8"))
        stage = "manifest"
        manifest = {"schema": "f86-source-manifest-v1",
                    "status": "SOURCE_EMITTED_NO_LEAN_ACCEPTANCE", "files": dict(files)}
        manifest_receipt = atomic_write(out, "source_manifest.json", json_bytes(manifest), guard)
        outcome = {"status": "SOURCE_EMISSION_COMPLETE_NO_LEAN_ACCEPTANCE",
                   "source_modules": len(inventory), "phase_files": len(input_bindings),
                   "manifest": manifest_receipt, "elapsed_seconds": time.monotonic() - started,
                   "new_physical_evaluations": 0, "new_SCC_traversals": 0,
                   "Lean_processes": 0, "numerical_checks_proved": 0,
                   "P196_resolved": False}
        atomic_write(out, "EMISSION_OUTCOME.json", json_bytes(outcome), guard)
        print(json.dumps(outcome), flush=True)
        return 0
    except BaseException as exc:
        failure = {"status": "SOURCE_EMISSION_FAILURE_PRESERVE_PARTIAL_OUTPUT",
                   "stage": stage, "exception": type(exc).__name__, "message": str(exc),
                   "committed_sources": len(inventory), "elapsed_seconds": time.monotonic() - started,
                   "new_physical_evaluations": 0, "new_SCC_traversals": 0,
                   "Lean_processes": 0, "P196_resolved": False}
        try:
            atomic_write(out, "FAILURE.json", json_bytes(failure), guard)
        except BaseException:
            pass
        print(json.dumps(failure), file=sys.stderr, flush=True)
        traceback.print_exc()
        return 1


if __name__ == "__main__":
    sys.exit(main())
