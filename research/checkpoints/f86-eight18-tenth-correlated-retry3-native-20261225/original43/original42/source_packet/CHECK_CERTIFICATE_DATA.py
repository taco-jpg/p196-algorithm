"""Bounded, source-only check of the exact proposed Boolean certificate domains.

No orbit search, Lean invocation, provider transfer, or claim of realizability.
"""
from itertools import product
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
XS = (6, 7, 9, 10, 11)
PAIRS = ((6, 7), (7, 5), (10, 10), (11, 9), (9, 9), (10, 17))

def transition(p, cut, growing=False):
    low = [0]
    for value in p:
        low.append((value + low[-1]) // 10)
    high = [0] * len(p) + [cut]
    for i in reversed(range(len(p))):
        high[i] = (p[i] + high[i + 1]) // 10
    if growing:
        return [(p[i] + low[i]) % 10 +
                (1 if i == 0 else (p[i - 1] + high[i]) % 10)
                for i in range(len(p))]
    return [(p[i] + low[i]) % 10 + (p[i] + high[i + 1]) % 10
            for i in range(len(p))]

def incoming_support(x, y, z):
    return ((x != 6 or y != 7 or 3 <= z) and
            (x != 7 or y != 5 or z <= 9) and
            (x != 10 or y != 10 or z <= 11) and
            (x != 11 or y != 9 or z <= 9) and
            (x != 9 or y != 9 or z <= 11) and
            (x != 10 or y != 17 or z <= 1 or z == 9))

def future_support(x, y, z):
    return ((x != 6 or y != 7 or z <= 1) and
            (x != 7 or y != 5 or 15 <= z) and
            (x != 10 or y != 10 or 14 <= z) and
            (x != 11 or y != 9 or 10 <= z) and
            (x != 9 or y != 9 or z == 9 or 14 <= z) and
            (x != 10 or y != 17 or 2 <= z))

incoming_rows = []
incoming_sets = {p: set() for p in PAIRS}
failures = []
for x, a8 in product(XS, range(19)):
    count = 0
    for a9, a, b in product(range(19), range(2), range(2)):
        grand = [9, 16, 11, 9, 7, 2, 9, x + 7, a8, a9]
        pred = transition(grand, a, True)
        current = transition(pred, b, True)
        count += 1
        if not incoming_support(x, current[8], current[9]):
            failures.append({"kind": "incoming", "x": x, "a8": a8,
                             "a9": a9, "cuts": [a, b], "current": current})
        if (x, current[8]) in incoming_sets:
            incoming_sets[x, current[8]].add(current[9])
    incoming_rows.append({"x": x, "a8": a8, "assignments": count})

future_rows = []
future_sets = {p: set() for p in PAIRS}
for (x, y), z in product(PAIRS, range(19)):
    count = small = 0
    for cuts in product(range(2), repeat=6):
        row = [1, 7, 15, 10, 9, 8, 3, x, y, z]
        for i, cut in enumerate(cuts):
            row = transition(row, cut, i == 3)
        count += 1
        if all(v <= 9 for v in row):
            small += 1
            future_sets[x, y].add(z)
            if not future_support(x, y, z):
                failures.append({"kind": "future", "x": x, "y": y,
                                 "z": z, "cuts": list(cuts), "terminal": row})
    future_rows.append({"x": x, "y": y, "z": z,
                        "assignments": count, "terminal_small": small})

rows = [{"U7": x, "U8": y,
         "incoming_U9": sorted(incoming_sets[x, y]),
         "future_U9": sorted(future_sets[x, y]),
         "intersection": sorted(incoming_sets[x, y] & future_sets[x, y])}
        for x, y in PAIRS]
assert not failures, failures[:3]
assert all(not r["intersection"] for r in rows[:4])
assert all(r["intersection"] == [9] for r in rows[4:])
report = {
    "schema": 1,
    "status": "SOURCE_ONLY_FINITE_DATA_CHECK_PASS",
    "scope": "two same-history growing prefix transitions and six future transitions",
    "incoming_assignments": sum(r["assignments"] for r in incoming_rows),
    "future_assignments": sum(r["assignments"] for r in future_rows),
    "incoming_rows": incoming_rows,
    "future_rows": future_rows,
    "result_rows": rows,
    "failures": failures,
    "future_guards": ["all ten final coordinates <= 9"],
    "not_assumed": ["Q prefix", "Q6 case", "earlier high-cut values",
                    "finite-prefix realizability", "actual orbit witness"],
    "native_processes": 0,
    "provider_transfers": 0,
    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
(ROOT / "EXACT_CERTIFICATE_DATA_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: report[k] for k in ("status", "incoming_assignments", "future_assignments", "result_rows")}, indent=2))
