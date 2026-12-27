"""Unexecuted candidate checker for the fixed width19 First228 proposal.

This reuses the saved Python reference's DIRECT original checker on a newly
found candidate, not historical enumeration or historical witness tests.
Lean certification remains mandatory.
"""
import hashlib
import json
from build_predicate import CASE_ID, WIDTH, DEPTH, load_exact_modules

PREDICATE_GIT_BLOB = "01b1fb6183ff9224b2a025a01cbdba10324980d5"
BUILDER_GIT_BLOB = "8e2925e27f896384f62b2fec5332bd16b6cad775"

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

    def exit_carry(word, inlet):
        return reference.norm(10, word, inlet)[1]

    def aligned(word, low=0, high=0):
        left = reference.norm(10, word, low)[0]
        right = reference.norm(10, list(reversed(word)), high)[0][::-1]
        require(len(left) == len(right), "aligned lengths")
        return [a + b for a, b in zip(left, right)]

    def window(word, low, high, tail_low, head_high, tail_high):
        left = reference.norm(10, word, low)[0] + tail_low
        right = (head_high
                 + reference.norm(10, list(reversed(word)), high)[0][::-1]
                 + tail_high)
        require(len(left) == len(right), "complete window lengths")
        return [a + b for a, b in zip(left, right)]

    a = rows[189][1]
    F, L = rows[189][2:], rows[189][2:-1]
    P, V = rows[187][:-1], rows[187][:-2]
    K = rows[191][:-1]
    R, H39_two = rows[189][3:], rows[191][2:]
    AP, AF = rows[188][:-1], rows[190][:-1]
    prefix41 = rows[193][:3]
    if a == 6:
        require(rows[189][:2] == [8, 6] and rows[191][0] == 11
                and prefix41 == [10, 6, 6], "leading a6")
        leading = "a6"
    elif a == 8:
        require(rows[189][:2] == [8, 8] and rows[191][0] == 15
                and prefix41 == [10, 6, 6], "leading a8")
        leading = "a8"
    else:
        require(a == 9 and prefix41 == [14, 11, 11], "leading a9")
        z = F[0]
        if z == 3:
            require(rows[189][:3] == [8, 9, 3] and rows[191][:2] == [17, 16],
                    "leading a9 z3")
            expected = 1
        else:
            require(z == 6 and rows[189][:3] == [8, 9, 6]
                    and rows[191][:2] == [17, 12], "leading a9 z6")
            expected = 0
        require(exit_carry(R[::-1], 0) == expected, "same R reverse port")
        require(exit_carry(H39_two[::-1], 0) == expected,
                "same two-column phase39 suffix reverse port")
        leading = "a9_z" + str(z)

    for phase, value in ((187, 5), (188, 10), (190, 4), (191, 5), (192, 10)):
        require(rows[phase][-1] == value, "terminal cell phase " + str(phase))
    for label, word, inlet, expected in [
        ("F forward0", F, 0, 0), ("F reverse0", F[::-1], 0, 0),
        ("P forward0", P, 0, 0), ("P reverse0", P[::-1], 0, 0),
        ("K forward0", K, 0, 0), ("K reverse0", K[::-1], 0, 1),
        ("L reverse0", L[::-1], 0, 0), ("V reverse0", V[::-1], 0, 0),
        ("Q190 forward1", rows[190], 1, 0),
        ("Q192 forward1", rows[192], 1, 1),
    ]:
        require(exit_carry(word, inlet) == expected, label)
    t, p = F[-1], P[-1]
    terminal_rows = {
        (0, 4): ("t0_p4", 1, 1, 0, 0),
        (5, 2): ("t5_p2", 0, 0, 0, 1),
        (5, 6): ("t5_p6", 0, 1, 1, 1),
    }
    require((t, p) in terminal_rows, "terminal pair")
    terminal, el, ev, eap, eaf = terminal_rows[(t, p)]
    for label, word, inlet, expected in [
        ("L forward0", L, 0, el), ("V forward0", V, 0, ev),
        ("AP forward0", AP, 0, eap), ("AF forward1", AF, 1, eaf),
    ]:
        require(exit_carry(word, inlet) == expected, label)
    require(rows[190] == [2*a] + aligned(F) + [4], "complete phase38 image")
    require(rows[188] == aligned(P) + [10], "complete phase36 image")
    require(rows[192] == aligned(K) + [10], "complete phase40 image")
    require(AF == [2*a] + aligned(F), "physical AF identity")
    require(AP == aligned(P), "physical AP identity")
    require(window(AF, 1, 0, [4 + exit_carry(AF, 1)],
                   [7 + exit_carry(AF[::-1], 0)], []) == rows[191],
            "complete phase38 residual")
    require(window(AP, 0, 1, [exit_carry(AP, 0)],
                   [3 + exit_carry(AP[::-1], 1)], []) == rows[189],
            "complete phase36 residual")
    require(len(P) == len(F)+1 and len(V) == len(F)
            and len(F) >= 2 and (t != 0 or len(F) >= 3), "same-tail lengths")
    seed = reference.val(10, reference.word(reference.pieces(0), rows[0], 2, 2))
    require(seed > 0, "positive ordinary seed value")
    return {
        "status": "PASS_PYTHON_CANDIDATE_ONLY_REQUIRES_LEAN",
        "case_id": CASE_ID, "predicate_git_blob": PREDICATE_GIT_BLOB,
        "builder_git_blob": BUILDER_GIT_BLOB,
        "candidate_sha256": hashlib.sha256(candidate_bytes).hexdigest(),
        "width": WIDTH, "depth": DEPTH, "original_edges_checked": DEPTH,
        "closing_row_equal": True, "edges": edge_records,
        "leading_case": leading, "terminal_case": terminal,
        "same_words": {"F": F, "P": P, "K": K, "L": L, "V": V,
                       "R": R, "H39_two": H39_two},
        "ordinary_seed_a": 2, "ordinary_seed_k": 2,
        "ordinary_seed_decimal": str(seed),
        "lean_checked": False, "reachability_from_196_claimed": False,
    }

if __name__ == "__main__":
    raise SystemExit("INERT: this checker is only for a newly returned, separately authorized candidate.")
