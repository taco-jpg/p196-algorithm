#!/usr/bin/env python3
"""Exact finite Route/overflow inverse certificate; no orbit enumeration."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
LEAN = next(p for p in [ROOT / 'lean', ROOT.parents[1] / 'lean']
            if (p / 'P196').is_dir())
STATES = [(1, 9, 1, 0), (2, 4, 0, 0), (2, 4, 0, 1),
          (3, 9, 0, 1), (0, 14, 1, 0), (0, 14, 1, 1)]
edges = []
for z in STATES:
    phase, previous, low, high = z
    choices = [('move', 14 if phase in (1, 2) else 4, (phase + 1) % 4)]
    if phase in (1, 3):
        choices.append(('hold', 9, phase))
    for kind, output, next_phase in choices:
        for coefficient in range(19):
            for next_high in range(2):
                if high != (coefficient + next_high) // 10:
                    continue
                emitted = (coefficient + low) % 10 + (previous + high) % 10
                if emitted != output:
                    continue
                nxt = (next_phase, coefficient, (coefficient + low) // 10, next_high)
                assert nxt in STATES and coefficient > 0
                edges.append({'from': z, 'to': nxt, 'kind': kind, 'output': output})
assert len(edges) == 8
boundary = []
for a in range(19):
    for b in range(19):
        for e in range(2):
            d = (b + e) // 10
            growth = (a + d) // 10
            if growth != 1:
                continue
            output = (a % 10 + 1, (b + a // 10) % 10 + (a + d) % 10)
            if output == (5, 4):
                boundary.append((a, b, e))
assert boundary == [(14, 9, 0)]
centres = []
for phase, previous, low, high in STATES:
    if phase not in (1, 2):
        continue
    output = 14 if phase == 1 else 13
    for coefficient in range(19):
        for next_high in range(2):
            if high != (coefficient + next_high) // 10:
                continue
            if (coefficient + low) % 10 + (previous + high) % 10 != output:
                continue
            assert coefficient in (4, 9, 18)
            centres.append({'phase': phase, 'previous': previous, 'low': low,
                            'high': high, 'coefficient': coefficient,
                            'next_high': next_high, 'output': output})
sources = {}
for name in ['ThirdPredecessorRouteFinite', 'ThirdPredecessorRoute']:
    path = LEAN / 'P196' / 'X07AdaptiveZeros' / (name + '.lean')
    sources[name] = hashlib.sha256(path.read_bytes()).hexdigest()
result = {
    'status': 'EXACT COMPUTED; finite Lean module separately kernel-replayed',
    'source_sha256': sources,
    'initial_state': (1, 9, 1, 0),
    'states': STATES,
    'edges': edges,
    'overflow_prefix_inverse': boundary,
    'central_inverse_cases': centres,
    'scope': 'One coherent inverse of the existing Route language. No free complete-word realizability, no all-time nonreturn claim.',
}
output_path = ROOT / 'third_predecessor_route_finite.json'
output_path.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'states': len(STATES), 'edges': len(edges), 'boundary_cases': len(boundary),
                  'centre_cases': len(centres), 'output': str(output_path),
                  'source_sha256': sources}))
