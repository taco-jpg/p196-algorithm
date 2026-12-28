"""Extend only the saved fourth6/fifth14 projection, retaining phase11 inlet.
No phase5..11 transition is re-evaluated. Operator definitions are copied from
the pinned earlier program's AST; its query body is not executed.
"""
from pathlib import Path
from functools import lru_cache
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'FOUR_SIX_SURVIVOR_EXTENSION.json'
if OUT.exists():raise SystemExit('Original extension already exists; do not replay')
parent_bytes=(ROOT/'FOUR_SIX_FIFTH_DIAGNOSTIC.json').read_bytes()
parent=json.loads(parent_bytes)
operator=(ROOT/'fourth_four_six_fifth_diagnostic.py').read_bytes()
spec=(ROOT.parent.parent/'semantic_pending/six_eleven_fifth/packet/reference/Spec.lean.txt').read_bytes()
left=ast.literal_eval(re.search(r'def leftRows[^=]*:=([\s\S]*?)\n\ndef leftRow',spec.decode()).group(1))
nodes=[n for n in ast.parse(operator).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=nodes,type_ignores=[]),'retained_operator_definitions','exec'))
def head(t):return left[t%8][((t+3)//4)%20]
@lru_cache(None)
def paths(t,q):
    if not q or q[0]!=head(t):return ()
    if t==24:return ((),)
    result=[]
    for c in range(2):
        if t in (13,15) and (q[2]+c)//10!=0:continue
        for tail in paths(t+1,tuple(step(t,q,c))):result.append((c,)+tail)
    return tuple(result)
unique=sorted({(tuple(r['rows6to11'][-1]),r['bits'][-1]) for r in parent['cases']['6,14']['survivors']})
cases=[]
for q,g in unique:
    q12=tuple(step(11,q,g));pp=paths(12,q12)
    cases.append({'saved_phase11':q,'saved_inlet11':g,'phase12':q12,'paths12to23':pp,'count':len(pp)})
result={'status':'COMPUTATIONAL_EVIDENCE_ONLY','physical_witness':False,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'parent_sha256':hashlib.sha256(parent_bytes).hexdigest(),'operator_sha256':hashlib.sha256(operator).hexdigest(),'spec_sha256':hashlib.sha256(spec).hexdigest(),'heads12to24':{str(t):head(t) for t in range(12,25)},'cases':cases}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'heads':result['heads12to24'],'counts':[x['count'] for x in cases],'cases':cases}))
