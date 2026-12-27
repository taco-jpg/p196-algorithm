"""Exact local transition calculation; computational evidence only."""
from itertools import product
from pathlib import Path
import json

targets = [(3,4,15), (3,14,14), (13,4,5), (13,14,4), (3,9,15), (13,9,4)]
edges = []
for x, low, back_next in product(range(19), range(2), range(2)):
    edges.append({'start': (low,(x+back_next)//10),
                  'end': ((x+low)//10,back_next), 'column': x,
                  'output': (x+low)%10+(x+back_next)%10})
reports = []
for target in targets:
    paths = [([], [(a,b)]) for a,b in product(range(2), repeat=2)]
    for output in target:
        paths = [(cols+[e['column']], states+[e['end']])
                 for cols,states in paths for e in edges
                 if e['start'] == states[-1] and e['output'] == output]
    rows = [{'columns': cols, 'low': [s[0] for s in states],
             'reflected': [s[1] for s in states]} for cols,states in paths]
    reports.append({'G_columns': target, 'local_H_profiles': rows,
                    'count': len(rows), 'locally_impossible': not rows})
report = {'schema': 'p196-two-nongrowth-spatial-compatibility-v1',
          'status': 'COMPUTATIONAL_EVIDENCE_ONLY',
          'hypotheses': 'H admissible, H->G nongrowing, v+2<H width; G local triple from the six-profile supplier.',
          'transition': 'low_next=(x+low)//10; back=(x+back_next)//10; output=(x+low)%10+(x+back_next)%10.',
          'checked_local_transitions': len(edges), 'targets': reports,
          'qualification': 'Nonempty local profiles do not establish a complete admissible word or an actual196 occurrence. No global exclusion or native Lean result is claimed.'}
path = Path(__file__).with_name('RESULT.json')
path.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({'counts': [r['count'] for r in reports],
                  'impossible': [r['G_columns'] for r in reports if r['locally_impossible']],
                  'result': str(path)}))
