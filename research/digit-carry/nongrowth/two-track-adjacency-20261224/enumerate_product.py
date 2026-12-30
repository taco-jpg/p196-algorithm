#!/usr/bin/env python3
"""Exact exploratory product for the existing InverseFibers.Local relation.

No Lean verification is asserted by this script.  Two carry tracks are shared
across successive columns; final paired coefficients are bounded by nine.
Run from any directory: python3 enumerate_product.py
"""
from itertools import product
from pathlib import Path
import hashlib
import json

BASE_COMMIT = "46709adaf956489187c3854b4c4370ed0cc55297"
LOCAL_BLOB = "cade8ace6359fe8246a29ec781859e3a39b00e11"


def local(s, p, q, x):
    return (0 <= x < 19
            and (x + p // 2) // 10 == q // 2
            and (x + q % 2) // 10 == p % 2
            and (x + p // 2) % 10 + (x + q % 2) % 10 == s)


states = list(product(range(4), repeat=2))
edges = []
for p, q in product(states, repeat=2):
    for x, y, z in product(range(19), range(19), range(10)):
        if local(y, p[0], q[0], x) and local(z, p[1], q[1], y):
            edges.append({"p": p, "q": q, "x": x, "y": y, "z": z})


def closure(initial, reverse=False):
    reached = set(initial)
    while True:
        old = set(reached)
        for e in edges:
            a, b = (e["q"], e["p"]) if reverse else (e["p"], e["q"])
            if a in reached:
                reached.add(b)
        if reached == old:
            return reached


initial = (0, 0)
terminal = set(product((0, 3), repeat=2))
reachable = closure([initial])
coreachable = closure(terminal, reverse=True)
trimmed = [e for e in edges if e["p"] in reachable and e["q"] in coreachable]
labels = sorted({e["x"] for e in edges})
global_pairs = sorted({(a["x"], b["x"]) for a in edges for b in edges
                       if a["q"] == b["p"]})
reachable_pairs = sorted({(a["x"], b["x"]) for a in edges for b in edges
                          if a["q"] == b["p"] and a["p"] in reachable})
accepted_pairs = sorted({(a["x"], b["x"]) for a in trimmed for b in trimmed
                         if a["q"] == b["p"]})
global_forbidden = sorted(set(product(labels, repeat=2)) - set(global_pairs))
accepted_forbidden = sorted(set(product(labels, repeat=2)) - set(accepted_pairs))

result = {
    "status": "exploratory; not Lean verified",
    "base_commit": BASE_COMMIT,
    "local_source": "lean/P196/Drafts/Agent3TwoHistory/InverseFibers.lean",
    "local_git_blob": LOCAL_BLOB,
    "definition": "Edge p q x iff exists y,z:Fin19, Local y p.1 q.1 x.val and Local z p.2 q.2 y.val and z.val<=9",
    "bounds": {"p": "Fin4 x Fin4", "q": "Fin4 x Fin4", "x": [0, 18], "y": [0, 18], "z": [0, 9]},
    "initial": initial,
    "terminals_even_center_only": sorted(terminal),
    "reachable": sorted(reachable),
    "coreachable": sorted(coreachable),
    "edges": edges,
    "trimmed_edges": trimmed,
    "labels": labels,
    "global_pairs": global_pairs,
    "reachable_pairs": reachable_pairs,
    "accepted_even_pairs": accepted_pairs,
    "global_forbidden_pairs": global_forbidden,
    "accepted_even_forbidden_pairs": accepted_forbidden,
    "scalar_insufficient_example": global_forbidden[0] if global_forbidden else None,
}
path = Path(__file__).with_name("product.json")
payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
path.write_text(payload)
summary = {
    "edges": len(edges), "trimmed_edges": len(trimmed), "labels": labels,
    "reachable": sorted(reachable), "coreachable": sorted(coreachable),
    "global_pairs": len(global_pairs), "reachable_pairs": len(reachable_pairs),
    "accepted_even_pairs": len(accepted_pairs),
    "global_forbidden": global_forbidden,
    "accepted_extra_forbidden": sorted(set(accepted_forbidden)-set(global_forbidden)),
    "product_sha256": hashlib.sha256(payload.encode()).hexdigest(),
}
print(json.dumps(summary, indent=2))
