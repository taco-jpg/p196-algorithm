#!/usr/bin/env python3
"""Exactly two analytic gap-digit controls; no saved-graph query or seed scan."""
from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent
out=P/'two_second_controls_mod9.json'
if out.exists():
    raise SystemExit('The one-shot result already exists; read it instead of repeating the arithmetic.')
K,W=6,18

def reverse(n): return int(str(n)[::-1])
def profile(n):
    d=[int(c) for c in str(n)[::-1]]
    return [d[i]+d[-1-i] for i in range(len(d))]
def carries(q):
    c=[0]
    for a in q: c.append((a+c[-1])//10)
    return c
rows=[]
for second in [0,1]:
    seed=9*10**(W-1)+(9*10**(W-2) if second==0 else 0)+1+100529*10**K+10**4
    xs=[seed]
    for _ in range(5): xs.append(xs[-1]+reverse(xs[-1]))
    qs=[profile(n) for n in xs]
    cs=[carries(q) for q in qs[:-1]]
    widths=[len(str(n)) for n in xs]
    pal=[n==reverse(n) for n in xs]
    clock=[c[-1] for c in cs]
    checks={'canonical_widths':widths==[18,19,19,19,19,19],
            'first_palindrome_five':pal==[False]*5+[True],
            'actual_clock_10000':clock==[1,0,0,0,0],
            'postgrowth_outer_one':qs[1][0]==1,
            'prescribed_postgrowth_second':qs[1][1]==second,
            'seed_nonzero_mod9':seed%9==1,
            'mod9_cycle':[n%9 for n in xs]==[1,2,4,8,7,5]}
    rows.append({'prescribed_second':second,'seed':seed,'orbit':xs,'widths':widths,
                 'palindrome':pal,'complete_profiles':qs,'complete_carry_traces':cs,
                 'terminal_carry_clock':clock,'residues_mod9':[n%9 for n in xs],
                 'checks':checks,'checks_passed':all(checks.values())})
result={'status':'COMPUTATIONAL_ONLY_LEAN_PENDING','scope':'Two predeclared k6 gap-digit constructions; no graph query or seed scan; no earlier predecessor or orbit196 occurrence asserted.',
        'construction':'9*10^17+(9*10^16 for second0, otherwise0)+1+100529*10^6+10^4',
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'fixed_inputs':2,'new_edge_evaluations':0,'saved_graph_queries':0,'controls':rows}
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'result_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
                  'controls':[{k:r[k] for k in ['prescribed_second','seed','orbit','widths','terminal_carry_clock','residues_mod9','checks_passed']} for r in rows]},indent=2))
if not all(r['checks_passed'] for r in rows): raise SystemExit(1)
