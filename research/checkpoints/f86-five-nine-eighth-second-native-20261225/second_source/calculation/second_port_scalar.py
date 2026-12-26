"""New scalar statement for the SAME FiveNine U6=5 boundary.

This is not the old 96-case or 14,592-assignment extension census.
Only U7 and four actual reflected bits are enumerated: 19 * 2^4 = 304.
All preceding columns are eliminated algebraically. No orbit, word,
predecessor search, source compilation, checker, or provider is invoked.
"""
from itertools import product
import json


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
    if a == 0:
        return True
    if a == 1:
        return b in (0, 1)
    if a == 2:
        return b != 1
    if a == 3:
        return b in (0, 2, 3)
    return b in (0, 2)


def inspect():
    rows = []
    for x, u, t, r, e in product(range(19), range(2), range(2), range(2), range(2)):
        # Actual U/T/R reflected carries at L-7, derived from column7.
        a = (x + u) // 10
        y = x % 10 + (x + u) % 10
        b = (y + t) // 10
        z = (y + 1) % 10 + (y + t) % 10
        c = (z + r) // 10
        # U6=5 and actual low carries (0,1,1) give this exact Q6.
        p = 3 + 4 * a + 2 * b + c
        q = z % 10 + (z + r) % 10
        q_low7 = (p + 1) // 10
        q_high7 = (q + e) // 10
        q_high6 = (p + q_high7) // 10
        B6 = (p + 1) % 10 + (16 + q_high6) % 10
        B7 = (q + q_low7) % 10 + (p + q_high7) % 10
        tests = {
            "accepted_Q6": p in (3, 4, 7, 8, 9),
            "same_B5_B6": compatible(14, B6),
            "same_B6_B7": compatible(B6, B7),
        }
        rows.append({
            "U7": x, "cuts_L_minus_8": [u, t, r, e],
            "cuts_L_minus_7_UTR": [a, b, c],
            "T7": y, "R7": z, "Q6": p, "Q7": q,
            "Q_low7": q_low7, "Q_high7": q_high7,
            "Q_high6": q_high6, "B5": 14, "B6": B6, "B7": B7,
            "tests": tests, "survives": all(tests.values()),
        })
    survivors = [row for row in rows if row["survives"]]
    triples = sorted({(row["Q6"], row["U7"], row["Q7"]) for row in survivors})
    grouped = []
    for p in (3, 4, 7, 8, 9):
        group = [row for row in survivors if row["Q6"] == p]
        grouped.append({
            "Q6": p,
            "ports": sorted({tuple(row["cuts_L_minus_7_UTR"]) for row in group}),
            "B6_values": sorted({row["B6"] for row in group}),
            "Q_high7_values": sorted({row["Q_high7"] for row in group}),
            "pairs": sorted({(row["U7"], row["Q7"]) for row in group}),
            "survivors": len(group),
        })
    return {
        "schema": 1,
        "status": "NEW_BOUNDED_SCALAR_NECESSARY_CONDITION_OBSERVATION",
        "scope": "Only actual FiveNine U6=5, with both SAME canonical adjacency edges.",
        "assignment_count": len(rows),
        "survivor_count": len(survivors),
        "triple_count": len(triples),
        "triples": triples,
        "grouped": grouped,
        "rows": rows,
        "old96_reexecuted": False,
        "old14592_reexecuted": False,
        "actual_word_or_orbit_existence": False,
        "Lean_execution": False,
        "provider_or_ref_operations": False,
    }


if __name__ == "__main__":
    print(json.dumps(inspect(), indent=2) + "\n", end="")
