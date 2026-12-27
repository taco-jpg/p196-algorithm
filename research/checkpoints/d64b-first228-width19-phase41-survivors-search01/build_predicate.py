"""INERT draft: exact width19/228 original-cycle predicate with checked branch cuts.

This file defines a builder only. It has no solver invocation and no CLI that
builds a CNF. Root must separately review/release any future execution.
The unchanged existing encoder supplies every original edge and closure.
"""
from pathlib import Path
import hashlib
import importlib.util
import itertools
import os
import sys

CASE_ID = "d64b-first228-width19-phase41-survivors-search01"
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
    trace_bindings = []

    def exactly_one(literals):
        clauses.append(list(literals))
        for left, right in itertools.combinations(literals, 2):
            clauses.append([-left, -right])

    def force(literal, bit, guard=None):
        if bit not in (0, 1):
            raise ValueError("Carry must be binary")
        clause = [literal if bit else -literal]
        clauses.append(clause if guard is None else [-guard] + clause)

    def prefix(selector, phase, values):
        for position, value in enumerate(values):
            clauses.append([-selector, words[phase][position][value]])

    def carry(phase, start, stop, reverse, inlet, name):
        """Same threshold clauses as the existing encoder's cF transition.

        Every cell is an EXISTING Q one-hot row, so these are carries of the
        indicated physical substring, not independent abstract tail variables.
        """
        positions = list(range(start, stop))
        if reverse:
            positions.reverse()
        variables = [pool.id((CASE_ID, "carry", name, i))
                     for i in range(len(positions) + 1)]
        force(variables[0], inlet)
        for offset, position in enumerate(positions):
            cell = words[phase][position]
            cin, cout = variables[offset], variables[offset + 1]
            for literal in cell[10:]:
                clauses.append([-literal, cout])
            for literal in cell[:9]:
                clauses.append([-literal, -cout])
            clauses.append([-cell[9], -cin, cout])
            clauses.append([-cell[9], cin, -cout])
        trace_bindings.append({
            "name": name, "phase": phase, "positions": positions,
            "inlet": inlet, "outlet_literal": variables[-1],
        })
        return variables[-1]

    ends = {}
    specs = [
        ("F_forward0", 189, 2, WIDTH, False, 0),
        ("F_reverse0", 189, 2, WIDTH, True, 0),
        ("P_forward0", 187, 0, WIDTH-1, False, 0),
        ("P_reverse0", 187, 0, WIDTH-1, True, 0),
        ("K_forward0", 191, 0, WIDTH-1, False, 0),
        ("K_reverse0", 191, 0, WIDTH-1, True, 0),
        ("L_reverse0", 189, 2, WIDTH-1, True, 0),
        ("V_reverse0", 187, 0, WIDTH-2, True, 0),
        ("Q190_forward1", 190, 0, WIDTH, False, 1),
        ("Q192_forward1", 192, 0, WIDTH, False, 1),
        ("L_forward0", 189, 2, WIDTH-1, False, 0),
        ("V_forward0", 187, 0, WIDTH-2, False, 0),
        ("AP_forward0", 188, 0, WIDTH-1, False, 0),
        ("AF_forward1", 190, 0, WIDTH-1, False, 1),
        ("R_reverse0", 189, 3, WIDTH, True, 0),
        ("H39_two_reverse0", 191, 2, WIDTH, True, 0),
    ]
    for name, phase, start, stop, reverse, inlet in specs:
        ends[name] = carry(phase, start, stop, reverse, inlet, name)
    for name, expected in [
        ("F_forward0", 0), ("F_reverse0", 0),
        ("P_forward0", 0), ("P_reverse0", 0),
        ("K_forward0", 0), ("K_reverse0", 1),
        ("L_reverse0", 0), ("V_reverse0", 0),
        ("Q190_forward1", 0), ("Q192_forward1", 1),
    ]:
        force(ends[name], expected)

    leading = [pool.id((CASE_ID, "leading", name))
               for name in ("a6", "a8", "a9_z3", "a9_z6")]
    exactly_one(leading)
    for selector, p37, p39, p41 in [
        (leading[0], [8, 6], [11], [10, 6, 6]),
        (leading[1], [8, 8], [15], [10, 6, 6]),
        (leading[2], [8, 9, 3], [17, 16], [14, 11, 11]),
        (leading[3], [8, 9, 6], [17, 12], [14, 11, 11]),
    ]:
        prefix(selector, 189, p37)
        prefix(selector, 191, p39)
        prefix(selector, 193, p41)
    for selector, bit in ((leading[2], 1), (leading[3], 0)):
        force(ends["R_reverse0"], bit, selector)
        force(ends["H39_two_reverse0"], bit, selector)

    for phase, value in ((187, 5), (188, 10), (190, 4), (191, 5), (192, 10)):
        clauses.append([words[phase][WIDTH-1][value]])
    terminal = [pool.id((CASE_ID, "terminal", name))
                for name in ("t0_p4", "t5_p2", "t5_p6")]
    exactly_one(terminal)
    for selector, t, p, el, ev, eap, eaf in [
        (terminal[0], 0, 4, 1, 1, 0, 0),
        (terminal[1], 5, 2, 0, 0, 0, 1),
        (terminal[2], 5, 6, 0, 1, 1, 1),
    ]:
        clauses.append([-selector, words[189][WIDTH-1][t]])
        clauses.append([-selector, words[187][WIDTH-2][p]])
        force(ends["L_forward0"], el, selector)
        force(ends["V_forward0"], ev, selector)
        force(ends["AP_forward0"], eap, selector)
        force(ends["AF_forward1"], eaf, selector)

    metadata = {
        "case_id": CASE_ID, "width": WIDTH, "depth": DEPTH, "closure": True,
        "base_encoder_unchanged": True, "base_clause_count": base_clause_count,
        "added_clause_count": len(clauses)-base_clause_count,
        "variables": pool.top, "clauses": len(clauses),
        "trace_bindings": trace_bindings,
        "leading_selectors": leading, "terminal_selectors": terminal,
        "selected_phase41": 193, "lap_equalities_added": [],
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
