#!/usr/bin/env python3
"""Exact parity/carry inverse of the forced nine-prefix; no orbit search."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
LEAN = next(p for p in [ROOT / 'lean', ROOT.parents[1] / 'lean']
            if (p / 'P196').is_dir())
initial = [(0, 18, 1, 0), (0, 18, 1, 1)]
states = list(initial)
seen = set(states)
edges = []
index = 0
while index < len(states):
    z = states[index]
    index += 1
    parity, previous, low, high = z
    for coefficient in range(19):
        for next_high in range(2):
            if high != (coefficient + next_high) // 10:
                continue
            if (coefficient + low) % 10 + (previous + high) % 10 != 9:
                continue
            nxt = (1 - parity, coefficient, (coefficient + low) // 10, next_high)
            edges.append({'from': z, 'to': nxt})
            if nxt not in seen:
                seen.add(nxt)
                states.append(nxt)
assert len(states) == 6 and len(edges) == 10
for parity, coefficient, low, high in states:
    assert coefficient in ({9, 18} if parity == 0 else {0, 9})
centres = []
for parity, previous, low, high in states:
    for coefficient in range(19):
        if coefficient % 2:
            continue
        if high != (coefficient + low) // 10:
            continue
        if (coefficient + low) % 10 + (previous + high) % 10 != 18:
            continue
        centres.append({'previous_index_parity': parity, 'previous': previous,
                        'low': low, 'high': high, 'centre': coefficient})
assert centres == [{'previous_index_parity': 0, 'previous': 18,
                    'low': 1, 'high': 1, 'centre': 18}]
sources = {}
for name in ['ThirdPredecessorOverflowFinite', 'ThirdPredecessorOverflow']:
    path = LEAN / 'P196' / 'X07AdaptiveZeros' / (name + '.lean')
    sources[name] = hashlib.sha256(path.read_bytes()).hexdigest()
result = {
    'status': 'EXACT COMPUTED; Lean source verification tracked separately',
    'source_sha256': sources, 'initial_states': initial, 'states': states,
    'edges': edges, 'physical_even_centre_cases': centres,
    'scope': 'Necessary actual-carry constraints only. No realization of free paths or ordinary-image exclusion.',
    'existing_witness': {
        'module': 'P196.X07AdaptiveZeros.BackwardImageZeroWitness',
        'source_sha256': 'c1dfb75f25312acbc109c0480ac050701429171e0639ed6ecd9901149664fc8e',
        'endpoint': 'X07AdaptiveZeros.BackwardImageZeroWitness.paired_rows',
        'interpretation': 'The already-verified N35 image has coefficient9 at even index2. The even-position alternative9 is essential; no witness or orbit is recomputed here.',
    },
}
out = ROOT / 'third_predecessor_overflow_finite.json'
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'states': len(states), 'edges': len(edges), 'centre_cases': len(centres),
                  'source_sha256': sources, 'output': str(out)}))
