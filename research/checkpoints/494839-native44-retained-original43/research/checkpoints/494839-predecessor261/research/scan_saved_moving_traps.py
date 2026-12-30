"""Project already retained CP256 traces onto the accepted moving-column trap.

No transition search is executed. Stored representatives are not exhaustive;
their failure does not prove exclusion of a coefficient pair.
"""
from pathlib import Path
import ast, hashlib, json, re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'research' / 'saved_moving_trap_projection.json'
if OUT.exists():
    raise SystemExit('Read the retained projection; do not replay it.')
SOURCE = ROOT.parent / 'checkpoint256/research/phase5_fourth9_sixth_head_result.json'
data = json.loads(SOURCE.read_text())
spec_path = Path('semantic_pending/return_five_six_trap/five_tail_packet/reference/P196/W20ScalarT240/Spec.lean.txt')
spec = spec_path.read_text()
left = ast.literal_eval(re.search(r'def leftRows : List \(List Nat\) := (\[.*?\n\])', spec, re.S).group(1))

def norm(q, c):
    for v in q:
        c = (v+c)//10
    return c

def cut(t):
    return (t+3)//4

def low(t):
    row = left[t % 8]
    return norm(row[:cut(t) % 20], norm(row+row, 0))

records = []
for pair, case in data['cases'].items():
    for number, survivor in enumerate(case['survivors']):
        trace = {r['phase']: r for r in survivor['trace']}
        found = []
        for t, rec in trace.items():
            if t % 4 != 0 or t+1 not in trace:
                continue
            B, b = rec['src'], rec['inlet']
            C, c = trace[t+1]['src'], trace[t+1]['inlet']
            for i in range(1, len(B)+1):
                lo = norm(B[:i], low(t))
                hb = norm(B[i:][::-1], b)
                hc = norm(C[i-1:][::-1], c)
                prev = (B[i-1]+hb) % 10
                state = [lo, hb, hc, prev]
                kind = 'TRAP' if state == [0,1,1,0] else 'DUAL_TRAP' if state == [1,0,0,9] else None
                if kind:
                    found.append({'phase':t,'cut':i,'kind':kind,'state':state,'B':B,'C':C,'inlet_B':b,'inlet_C':c})
        records.append({'pair':pair,'representative':number,'matches':found})
result = {
    'status':'SAVED_REPRESENTATIVE_PROJECTION_ONLY',
    'source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'spec_sha256':hashlib.sha256(spec.encode()).hexdigest(),
    'accepted_moving_trap_source':'082efd58680a06e5cf43e670dde75d8b01879c20',
    'original_query_replays':0,
    'new_transition_expansions':0,
    'representatives':records,
    'scope':'Only retained representatives; no exhaustive pair exclusion, no actual caps witness, no moving-dual theorem is asserted.'
}
OUT.write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps({'representatives':len(records),'matched':sum(bool(r['matches']) for r in records),'matches':[{ 'pair':r['pair'],'at':[(m['phase'],m['cut'],m['kind']) for m in r['matches']]} for r in records if r['matches']]}))
