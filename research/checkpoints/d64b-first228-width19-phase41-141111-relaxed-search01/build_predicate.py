"""INERT draft: exact width19/228 original cycle with only Q193 prefix [14,11,11].

This file defines a builder only. It has no solver invocation and no CLI that
builds a CNF. Root must separately review/release any future execution.
The unchanged existing encoder supplies every original edge and closure.
"""
from pathlib import Path
import hashlib
import importlib.util
import os
import sys

CASE_ID = "d64b-first228-width19-phase41-141111-relaxed-search01"
WIDTH = 19
DEPTH = 228
PINNED_FILES = {
    "calculation/n76_seam_chain_w17/seam_survival_sat.py":
        ("cf74485ec08809f9d8b317d02a54db5b258c7e5814dbcaeb7a7b4e540bd0b17c", 9726),
    "calculation/n76_seam_chain_w17/n76_reference.py":
        ("157f00f5d3a727ebdbaba61658e46b9c7a3c7f358aff1029126e309223df028d", 10068),
    "lean/P196/N76AssemblyMod11/Data.lean":
        ("29400393b6a90517f252774ceb299fe3d5ef3fbfff2627df86bcd4585761de09", 10221),
}

def load_exact_modules(repo_root):
    root = Path(repo_root).resolve()
    for relative, (sha256, size) in PINNED_FILES.items():
        data = (root / relative).read_bytes()
        if len(data) != size or hashlib.sha256(data).hexdigest() != sha256:
            raise ValueError("Pinned input mismatch: " + relative)
    directory = root / "calculation/n76_seam_chain_w17"
    for name in ("n76_reference", "_d64b_exact_n76_encoder"):
        if name in sys.modules:
            raise RuntimeError("Use a fresh process; module already imported: " + name)
    os.environ["P196_REPO"] = str(root)
    sys.path.insert(0, str(directory))
    path = directory / "seam_survival_sat.py"
    spec = importlib.util.spec_from_file_location("_d64b_exact_n76_encoder", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("Cannot load the exact existing encoder")
    encoder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(encoder)
    reference = sys.modules["n76_reference"]
    if Path(reference.__file__).resolve() != directory / "n76_reference.py":
        raise RuntimeError("Reference import escaped the pinned directory")
    return encoder, reference

def build_problem(repo_root):
    """Future call only: one fixed predicate, never a width or branch sweep."""
    encoder, reference = load_exact_modules(repo_root)
    clauses, pool, words = encoder.build(WIDTH, DEPTH, closure=True, t0=0)
    base_clause_count = len(clauses)
    base_variable_count = pool.top
    for position, value in enumerate((14, 11, 11)):
        clauses.append([words[193][position][value]])

    metadata = {
        "case_id": CASE_ID, "width": WIDTH, "depth": DEPTH, "closure": True,
        "base_encoder_unchanged": True, "base_clause_count": base_clause_count,
        "added_clause_count": len(clauses)-base_clause_count,
        "base_variable_count": base_variable_count,
        "added_variable_count": pool.top-base_variable_count,
        "variables": pool.top, "clauses": len(clauses),
        "selected_phase41": 193, "selected_prefix": [14, 11, 11],
        "prefix_positions": [0, 1, 2],
        "lap_equalities_added": [], "mass_constraints_added": [],
        "auxiliary_tail_constraints_added": [],
        "solver_calls_by_builder": 0,
    }
    return clauses, pool, words, metadata, encoder, reference

def decode_model(model, words):
    positive = {literal for literal in model if literal > 0}
    decoded = []
    for row in words:
        output = []
        for cell in row:
            values = [value for value, literal in enumerate(cell)
                      if literal in positive]
            if len(values) != 1:
                raise ValueError("SAT model lacks a unique coefficient")
            output.append(values[0])
        decoded.append(output)
    return decoded

if __name__ == "__main__":
    raise SystemExit("INERT: obtain an independent source/runtime release before calling build_problem.")
