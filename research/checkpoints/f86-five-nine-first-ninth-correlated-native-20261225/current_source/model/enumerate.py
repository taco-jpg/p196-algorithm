#!/usr/bin/env python3
"""One new bounded correlated First-FiveNine ninth-column inspection.

This is mathematical data, not an orbit witness, Lean proof, native stage,
accepted-input replay, or a rerun of any previous model. Every one of the
608 assignments and every guard is retained. Run only after immutable freeze.
"""
import hashlib
import itertools
import json
from pathlib import Path


def label_class(x):
    if x in (2, 7):
        return 1
    if x == 9:
        return 2
    if x in (10, 11, 14, 15, 16):
        return 3
    if x in (12, 17):
        return 4
    return 0


def compatible(x, y):
    if not (x < 19 and y < 19 and x % 5 != 3 and y % 5 != 3):
        return False
    a, b = label_class(x), label_class(y)
    return (a == 0 or
            (a == 1 and b in (0, 1)) or
            (a == 2 and b != 1) or
            (a == 3 and b in (0, 2, 3)) or
            (a == 4 and b in (0, 2)))


def first_pairs(x, q):
    return ((x == 17 and q in (2, 3, 4, 9)) or
            (x == 18 and q in (7, 8, 9, 11, 12, 13)))


def assignment(x, w, alpha, beta, gamma, epsilon):
    # Actual row columns at index6 are U=4,T=9,R=0,Q=2,B=9.
    # Actual low carry states at index7 are U=0,T=1,R=0,Q=0.
    # The three actual reflected states at L-7 are all1.
    # alpha,beta,gamma,epsilon are the SAME U,T,R,Q carries at L-9.
    a = (w + alpha) // 10
    t7 = x % 10 + (x + a) % 10
    t8 = (w + x // 10) % 10 + (w + alpha) % 10
    b = (t8 + beta) // 10
    r7 = (t7 + 1) % 10 + (t7 + b) % 10
    r8 = (t8 + (t7 + 1) // 10) % 10 + (t8 + beta) % 10
    c = (r8 + gamma) // 10
    q7 = r7 % 10 + (r7 + c) % 10
    q8 = (r8 + r7 // 10) % 10 + (r8 + gamma) % 10
    e = (q8 + epsilon) // 10
    q_high7 = (q7 + e) // 10
    b7 = q7 % 10 + (2 + q_high7) % 10
    b8 = (q8 + q7 // 10) % 10 + (q7 + e) % 10
    guards = {
        "U_reflected7_is1": (x + a) // 10 == 1,
        "T_reflected7_is1": (t7 + b) // 10 == 1,
        "R_reflected7_is1": (r7 + c) // 10 == 1,
        "existing_FirstEighthPairs": first_pairs(x, q7),
        "same_B6_B7_Compatible": compatible(9, b7),
        "same_B7_B8_Compatible": compatible(b7, b8),
    }
    return {
        "input": {"U7": x, "U8": w, "U_cut9": alpha,
                  "T_cut9": beta, "R_cut9": gamma, "Q_cut9": epsilon},
        "derived": {"U_cut8": a, "T7": t7, "T8": t8,
                    "T_cut8": b, "R7": r7, "R8": r8,
                    "R_cut8": c, "Q7": q7, "Q8": q8,
                    "Q_cut8": e, "Q_cut7": q_high7, "B7": b7, "B8": b8},
        "guards": guards,
        "survives": all(guards.values()),
    }


def main():
    rows = [assignment(x, w, *bits)
            for x in (17, 18) for w in range(19)
            for bits in itertools.product((0, 1), repeat=4)]
    surviving = [r for r in rows if r["survives"]]
    support = sorted({(r["input"]["U7"], r["derived"]["Q7"],
                       r["input"]["U8"], r["derived"]["Q8"])
                      for r in surviving})
    groups = []
    for x, q in sorted({(a, b) for a, b, _, _ in support}):
        tails = [(w, z) for a, b, w, z in support if (a, b) == (x, q)]
        groups.append({"U7": x, "Q7": q, "U8_Q8": tails})
    result = {
        "schema": 1,
        "status": "BOUNDED_NEW_NECESSARY_CORRELATED_SUPPORT_ONLY",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "assignments": len(rows),
        "expected_assignments": 2 * 19 * 16,
        "surviving_assignments": len(surviving),
        "distinct_correlated_quadruples": len(support),
        "all_rows": rows,
        "correlated_support": support,
        "grouped_support": groups,
        "interpretation": "Necessary two-column actual-row relaxation only; no full-word or actual-orbit existence is asserted.",
        "first38_custody_at_authorization": "NATIVE_SUCCESS_PENDING_FINAL_CUSTODY_ADMISSION",
        "native_or_old_model_execution": False,
    }
    if len(rows) != 608:
        raise RuntimeError("Finite assignment count mismatch")
    path = Path(__file__).with_name("RESULT.json")
    if path.exists():
        raise RuntimeError("Refusing a repeated model run: RESULT.json already exists")
    path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: result[k] for k in
                     ("status", "assignments", "surviving_assignments",
                      "distinct_correlated_quadruples", "grouped_support")}, indent=2))


if __name__ == "__main__":
    main()
