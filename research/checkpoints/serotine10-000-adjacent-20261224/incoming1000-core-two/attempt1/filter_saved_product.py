"""Filter the existing 166-edge certificate; never construct an edge relation.

Original width 2*k+3 has one even central source coefficient x.  Its
post-overflow two central labels both equal emission(p,x,p//10), where
p is one of the four previously proved alternating-prefix classes.
The actual post-profile midpoint is fixed by carry reflection.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
PRODUCT = HERE.parent / "product.json"
EXPECTED_SHA256 = "4ebb31ddbe805a262cc80cd0dcabd9e1760dcd9d266308cf3cb816471f2fca75"
raw = PRODUCT.read_bytes()
assert hashlib.sha256(raw).hexdigest() == EXPECTED_SHA256
data = json.loads(raw)
assert len(data["edges"]) == 166

def pack(pair):
    return pair[0] + 4 * pair[1]

saved_edges = {(e["x"], pack(e["p"]), pack(e["q"])) for e in data["edges"]}
assert len(saved_edges) == 166
fixed_states = [0, 3, 12, 15]
rows = []
for p in [1, 10, 8, 17]:
    for x in range(0, 19, 2):
        c = p // 10
        a = (x + c) % 10 + (p + (x + c) // 10) % 10
        mids = [r for r in fixed_states
                if (a, 5, r) in saved_edges and (a, r, 10) in saved_edges]
        rows.append({"p": p, "x": x, "actual_inlet": c,
                     "post_core": [a, a], "fixed_middle_states": mids,
                     "full_row_sum_mod3": (2 + 2 * a) % 3})
survivors = [row for row in rows if row["fixed_middle_states"]]
expected = [(8, 8, 16), (8, 16, 15), (8, 18, 17),
            (17, 8, 16), (17, 16, 15), (17, 18, 17)]
assert [(r["p"], r["x"], r["post_core"][0]) for r in survivors] == expected
assert all(r["fixed_middle_states"] == [15] for r in survivors)
result = {
    "status": "Saved-data control only; Lean finite proof and physical consumers pending",
    "input": str(PRODUCT.relative_to(HERE.parent)),
    "input_sha256": EXPECTED_SHA256,
    "saved_edge_count": len(saved_edges),
    "new_graph_generation": False,
    "source_classes": [1, 10, 8, 17],
    "source_center": "even x in [0,18]",
    "physical_middle_fixed_states": fixed_states,
    "interfaces": [5, 10],
    "coefficient_sum": "2 + 18*k + 2*a",
    "candidate_rows": len(rows),
    "survivors": survivors,
    "rows": rows,
    "scope": "Necessary SAME-source two-column core filter, not physical realization or a P196 decision",
}
target = HERE / "saved_product_filter.json"
target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({k: result[k] for k in ["status", "input_sha256", "candidate_rows", "survivors"]}, indent=2))
