from pathlib import Path
import ast, hashlib, itertools, json, time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase11_zero_five_fifth_result.json'
assert not OUT.exists(), 'This exact diagnostic is consumed; read its saved output.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
source=ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py'
tree=ast.parse(source.read_text())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
start=time.monotonic()
evaluated=0
survivors=[]
for k,u,y,bits in itertools.product(range(2),[0,2,7],range(19),itertools.product(range(2),repeat=4)):
    evaluated+=1
    a,b,c,d=bits
    n=5*k
    x=10*(1-k)+u
    if (y+a)//10!=(1 if u==2 else 0):continue
    q11=[1,7,n,x,y]
    q12=step(11,q11,a)[:5]
    q13=step(12,q12,b)[:4]
    r=1 if u==0 else 6
    if q13[:3]!=[8,6,r] or (q13[3]+c)//10!=(1 if u==0 else 0):continue
    q14=step(13,q13,c)[:4]
    q15=step(14,q14,d)[:4]
    if q15 not in ([8,11,6,10],[8,11,6,11]):continue
    survivors.append({'k':k,'u':u,'n11':n,'x11':x,'y11':y,'suffixes11to14':bits,
        'H14cut3':(q14[3]+d)//10,'H15cut4':1,
        'rows':{str(t):q for t,q in zip(range(11,16),[q11,q12,q13,q14,q15])}})
cover=sorted({(s['n11'],s['x11'],s['y11'],s['suffixes11to14'][0]) for s in survivors})
result={'schema':'P196_NEW_ZERO_FIVE_FIFTH_V1','status':'COMPUTATIONAL_ONLY_PENDING_LEAN',
    'source_spec_sha256':hashlib.sha256(spec).hexdigest(),
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'accepted_endpoint_source':'8772da670dbcb01f2f906c12092eb22a4b46525d',
    'evaluated':evaluated,'survivor_count':len(survivors),'cover_n_x_y_H11cut5':cover,
    'survivors':survivors,'elapsed_seconds':time.monotonic()-start,
    'unapplied_obstruction':'For r13=6, H14cut3=0 is a pending Frontier lemma, not a gate here.',
    'old_query_replays':0,'scope':'New fifth-prefix necessity only; four separate actual suffixes; not a caps witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
