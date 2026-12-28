from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent;OUT=ROOT/'phase11_zero_five_fourth_result.json'
assert not OUT.exists(), 'Read the saved new result; do not replay.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
source=ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py'
tree=ast.parse(source.read_text())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
start=time.monotonic();survivors=[];evaluated=0;gates={}
for n,x,bits in itertools.product([0,5],range(19),itertools.product(range(2),repeat=6)):
    evaluated+=1;a,b,c,d,e,f=bits
    if (x+a)//10!=(1 if n==0 else 0):continue
    q11=[1,7,n,x];q12=step(11,q11,a)[:4];q13=step(12,q12,b)[:3]
    if q13[:2]!=[8,6] or (q13[2]+c)//10!=0:continue
    q14=step(13,q13,c)[:3];q15=step(14,q14,d)[:3]
    if q14[:2]!=[17,12] or q15[:2]!=[8,11] or (q15[2]+e)//10!=0:continue
    q16=step(15,q15,e)[:3];q17=step(16,q16,f)[:2]
    if q16[:2]!=[17,2] or q17 not in ([10,2],[10,7]):continue
    survivors.append({'n11':n,'x11':x,'suffixes11to16':bits,'rows':{str(t):q for t,q in zip(range(11,18),[q11,q12,q13,q14,q15,q16,q17])}})
cover=sorted({(s['n11'],s['x11'],s['suffixes11to16'][0],s['rows']['17'][1]) for s in survivors})
result={'schema':'P196_NEW_PHASE11_ZERO_FIVE_FOURTH_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','source_spec_sha256':hashlib.sha256(spec).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'evaluated':evaluated,'survivor_count':len(survivors),'cover_n_x_H11cut4_Q17second':cover,'survivors':survivors,'elapsed_seconds':time.monotonic()-start,'scope':'Original prefix necessity with all distinct actual suffixes; not a cap construction or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
