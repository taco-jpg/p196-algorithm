#!/usr/bin/env python3
"""One saved-relation lookup; no edge or orbit predicate is recomputed."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
graph = root / 'graph.json'
assert hashlib.sha256(graph.read_bytes()).hexdigest() == '86932cbaa287d0a8f9f05b4127ced57c7b57cfbdb782e20f04971b0388de7575'
data = json.loads(graph.read_text())
rows = data['edges']
relations = {a: {(p, q) for x, p, q, _ in rows if x == a} for a in [6, 9, 18]}
nine = relations[9]
square = {(p, r) for p, q in nine for q2, r in nine if q == q2}
answers = {}
for a in [6, 18]:
    examples = []
    for p, q in sorted(relations[a]):
        for q2, r in sorted(nine):
            if q != q2:
                continue
            for r2, s in sorted(relations[a]):
                if r == r2:
                    examples.append([p, q, r, s])
    answers[str(a)] = {'one_nine_path_count': len(examples), 'first_path': examples[:1]}
result = {
    'status': 'COMPUTATIONAL_LOOKUP_ONLY; Lean proof pending',
    'input_sha256': hashlib.sha256(graph.read_bytes()).hexdigest(),
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'edge_predicate_evaluations': 0, 'orbit_steps': 0, 'scc_queries': 0,
    'saved_nine_edges': len(nine), 'nine_relation_square_equal': square == nine,
    'saved_nine_self_loops': sorted(p for p, q in nine if p == q),
    'repeated_label_spacers': answers,
}
out = root / 'saved_nine_spacer_lookup.json'
if out.exists():
    raise SystemExit('Refusing to repeat the saved-relation lookup')
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
