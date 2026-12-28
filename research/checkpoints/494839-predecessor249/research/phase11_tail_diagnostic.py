"""Extend only saved scalar survivors for d=2,4,6,8,9 to required head19.
No earlier transition search is rerun. These are necessary projections only.
"""
from pathlib import Path
from functools import lru_cache
import ast,hashlib,json,re

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'PHASE11_TAIL_DIAGNOSTIC.json'
if OUT.exists(): raise SystemExit('Original result already exists; do not replay')
parent_path=ROOT/'PHASE5_THREE_SCALAR_DIAGNOSTIC.json'
parent_bytes=parent_path.read_bytes()
parent=json.loads(parent_bytes)
spec_path=ROOT.parent.parent/'semantic_pending/six_eleven_fifth/packet/reference/Spec.lean.txt'
spec_bytes=spec_path.read_bytes()
left_rows=ast.literal_eval(re.search(r'def leftRows[^=]*:=([\s\S]*?)\n\ndef leftRow',spec_bytes.decode()).group(1))
def norm(q,c):
    out=[]
    for x in q: out.append((x+c)%10); c=(x+c)//10
    return out,c
def row(t): return left_rows[t%8]
def cut(t): return (t+3)//4
def low(t):
    r=row(t);c=norm(r+r,0)[1]
    return norm(r[:cut(t)%20],c)[1]
def high(t,j):
    r=row(t);rev=r[::-1];c=norm(rev+rev,0)[1]
    return norm(r[j%20:][::-1],c)[1]
def high_digit(t,j): return (row(t)[j%20]+high(t,j+1))%10
def head(t): return row(t)[cut(t)%20]
def step(t,q,c):
    l=norm(q,low(t))[0];h=norm(q[::-1],c)[0][::-1]
    if t%2: out=[x+y for x,y in zip(l,h)]
    else: out=[x+(high_digit(t,cut(t)+19) if i==0 else h[i-1]) for i,x in enumerate(l)]
    return tuple(out[1:] if t%4==0 else out)
@lru_cache(None)
def continue_head(t,q):
    if not q or q[0]!=head(t): return None
    if t==19: return ()
    for c in range(2):
        tail=continue_head(t+1,step(t,q,c))
        if tail is not None: return (c,)+tail
    return None
result={'status':'COMPUTATIONAL_EVIDENCE_ONLY','parent_sha256':hashlib.sha256(parent_bytes).hexdigest(),'spec_sha256':hashlib.sha256(spec_bytes).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'physical_witness':False,'scope':'Saved d2/4/6/8/9 survivors only; first bit at11 retained; new choices at12..18','heads':{str(t):head(t) for t in range(11,20)},'cases':{}}
for d in [2,4,6,8,9]:
    records=[]
    for old in parent['cases'][str(d)]['survivors']:
        q=tuple(old['phase11']);g=old['bits'][-1]
        path=continue_head(12,step(11,q,g))
        records.append({'saved_bits':old['bits'],'phase11':list(q),'continues':path is not None,'new_prefix_bits':list(path) if path is not None else None})
    result['cases'][str(d)]={'saved':len(records),'remaining':sum(x['continues'] for x in records),'records':records}
result['new_excluded_candidates']=[int(d) for d,r in result['cases'].items() if r['remaining']==0]
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'heads':result['heads'],'counts':{d:[r['saved'],r['remaining']] for d,r in result['cases'].items()},'excluded':result['new_excluded_candidates']}))
