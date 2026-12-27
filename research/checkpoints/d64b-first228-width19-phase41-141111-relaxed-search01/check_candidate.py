"""Unexecuted candidate checker for the fixed width19 First228 proposal.

This reuses the saved Python reference's DIRECT original checker on a newly
found candidate, not historical enumeration or historical witness tests.
Lean certification remains mandatory.
"""
import hashlib
import json
from build_predicate import CASE_ID, WIDTH, DEPTH, load_exact_modules

PREDICATE_GIT_BLOB = "7c6d10a58dc529f265bd737f41f0d94dc6e1929b"
BUILDER_GIT_BLOB = "c36a52fb1187eb64533bd5d2924e912dffbc6b7c"

def check_candidate_bytes(repo_root, candidate_bytes, reference=None):
    candidate = json.loads(candidate_bytes)
    if candidate.get("case_id") != CASE_ID:
        raise ValueError("Wrong candidate case")
    if candidate.get("predicate_git_blob") != PREDICATE_GIT_BLOB:
        raise ValueError("Wrong predicate identity")
    if candidate.get("builder_git_blob") != BUILDER_GIT_BLOB:
        raise ValueError("Wrong builder identity")
    if candidate.get("width") != WIDTH or candidate.get("depth") != DEPTH:
        raise ValueError("Wrong dimensions")
    rows = candidate.get("rows")
    if not isinstance(rows, list) or len(rows) != DEPTH + 1:
        raise ValueError("Need all 229 rows, including explicit closing row")
    for row in rows:
        if not isinstance(row, list) or len(row) != WIDTH:
            raise ValueError("Wrong row width")
        if any(type(value) is not int or not 0 <= value <= 18 for value in row):
            raise ValueError("Coefficient outside the exact natural-number range")
    if rows[-1] != rows[0]:
        raise ValueError("The actual closing row differs from Q0")
    if reference is None:
        _, reference = load_exact_modules(repo_root)
    edge_records = []
    for phase in range(DEPTH):
        why_direct = []
        why_reduced = []
        source, target = rows[phase], rows[phase + 1]
        direct = reference.mwedgeOK_direct(
            10, reference.edge_direct(phase, source, target), why_direct)
        reduced = (reference.seamGuards(phase, source, why_reduced)
                   and reference.nextSeam(phase, source) == target)
        edge_records.append({
            "phase": phase, "target_phase_mod228": (phase + 1) % DEPTH,
            "direct_original": direct, "reduced_reference": reduced,
            "direct_failures": why_direct, "guard_failures": why_reduced,
        })
    if not all(e["direct_original"] and e["reduced_reference"]
               for e in edge_records):
        return {
            "status": "REJECTED_ORIGINAL_EDGE", "case_id": CASE_ID,
            "candidate_sha256": hashlib.sha256(candidate_bytes).hexdigest(),
            "edges": edge_records, "lean_checked": False,
        }

    def require(condition, label):
        if not condition:
            raise ValueError("Candidate branch relation failed: " + label)

    require(rows[193][:3] == [14, 11, 11], "Q193 prefix [14,11,11]")
    seed = reference.val(10, reference.word(reference.pieces(0), rows[0], 2, 2))
    require(seed > 0, "positive ordinary seed value")
    return {
        "status": "PASS_PYTHON_CANDIDATE_ONLY_REQUIRES_LEAN",
        "case_id": CASE_ID, "predicate_git_blob": PREDICATE_GIT_BLOB,
        "builder_git_blob": BUILDER_GIT_BLOB,
        "candidate_sha256": hashlib.sha256(candidate_bytes).hexdigest(),
        "width": WIDTH, "depth": DEPTH, "original_edges_checked": DEPTH,
        "closing_row_equal": True, "edges": edge_records,
        "selected_phase41": 193, "selected_prefix": rows[193][:3],
        "ordinary_seed_a": 2, "ordinary_seed_k": 2,
        "ordinary_seed_decimal": str(seed),
        "lean_checked": False, "reachability_from_196_claimed": False,
    }

if __name__ == "__main__":
    raise SystemExit("INERT: this checker is only for a newly returned, separately authorized candidate.")
