"""Exact finite 010 nonnine pair projection; no original orbit search."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
def lo(p): return p // 2
def hi(p): return p % 2
def base(n): return n - 9 * (n >= 10)
edges = []
for x in range(19):
    for p in range(4):
        for q in range(4):
            if (x + lo(p)) // 10 != lo(q):
                continue
            if (x + hi(q)) // 10 != hi(p):
                continue
            y = (x + lo(p)) % 10 + (x + hi(q)) % 10
            edges.append((x, p, q, y))
witnesses = []
for x, p, q, y in edges:
    if y == 9:
        continue
    for z, qq, r, v in edges:
        if qq == q and v != 9 and base(y) + base(v) <= 9:
            witnesses.append((x, z, p, q, r, y, v))
pairs = sorted(set((w[0], w[1]) for w in witnesses))
rows = [[z for a, z in pairs if a == x] for x in range(19)]
masks = [sum(1 << z for z in row) for row in rows]
out = dict(status='COMPUTED_ONLY', predicate='two original Local edges with identical shared state; both emitted coefficients nonnine; base-sum <= 9', source_domain=19, states=4, edges=edges, witnesses=witnesses, pairs=pairs, rows=rows, masks=masks, edge_count=len(edges), witness_count=len(witnesses), pair_count=len(pairs))
(ROOT / 'data' / 'nonnine_pairs.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({k: out[k] for k in ['edge_count', 'witness_count', 'pair_count', 'rows', 'masks']}, indent=2))
