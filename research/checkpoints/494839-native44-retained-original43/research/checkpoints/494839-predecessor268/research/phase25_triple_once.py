from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase25_triple_result.json'
assert not OUT.exists(), 'New once-only phase25 query already has a result; read it.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
text=spec.decode()
block=text.split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0]
LR=ast.literal_eval(block.strip())
assert len(LR)==8 and all(len(x)==20 for x in LR)
def norm(q,c):
    out=[]
    for x in q:
        out.append((x+c)%10);c=(x+c)//10
    return out,c
def ll(t,j):
    r=LR[t%8];c=norm(r+r,0)[1]
    return norm(r[:j%20],c)[1]
def hh(t,j):
    r=LR[t%8];c=norm((r+r)[::-1],0)[1]
    return norm(r[j%20:][::-1],c)[1]
def hd(t,j): return (LR[t%8][j%20]+hh(t,j+1))%10
def step(t,q,c):
    cut=(t+3)//4;lo=norm(q,ll(t,cut))[0];hi=norm(q[::-1],c)[0][::-1]
    raw=[lo[i]+(hi[i] if t%2 else hd(t,cut+19) if i==0 else hi[i-1]) for i in range(len(q))]
    return raw[(1 if t%4==0 else 0):]
start=time.monotonic();survivors=[];evaluated=0;cut_survivors=0
for r,bits in itertools.product(range(19),itertools.product(range(2),repeat=8)):
    evaluated+=1;a,b,c,d,e,f,g,h=bits
    if (r+a)//10!=1:continue
    cut_survivors+=1
    q25=[8,12,r];q26=step(25,q25,a)[:3]
    if q26[:2]!=[17,5]:continue
    q27=step(26,q26,b)[:3]
    if q27[:2]!=[14,13] or (q27[2]+c)//10!=0:continue
    q28=step(27,q27,c)[:3]
    if q28[:2]!=[9,7]:continue
    q29=step(28,q28,d)[:2]
    if q29[0]!=17:continue
    q30=step(29,q29,e)[:2]
    if q30[0]!=15:continue
    q31=step(30,q30,f)[:2]
    if q31[0]!=8:continue
    q32=step(31,q31,g)[:2]
    if q32[0]!=18:continue
    q33=step(32,q32,h)[:1]
    if q33[0]!=10:continue
    survivors.append({'r25':r,'carries25to32':bits,'rows':{str(t):q for t,q in zip(range(25,34),[q25,q26,q27,q28,q29,q30,q31,q32,q33])}})
cover=sorted({(s['r25'],s['carries25to32'][0],s['rows']['29'][1],s['carries25to32'][4]) for s in survivors})
result={'schema':'P196_NEW_PHASE25_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','source_spec_sha256':hashlib.sha256(spec).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'evaluated':evaluated,'cut25_survivors':cut_survivors,'survivor_count':len(survivors),'cover_r25_a25_q29second_a29':cover,'survivors':survivors,'elapsed_seconds':time.monotonic()-start,'scope':'SAME-prefix necessity relaxation, actual H25cut2=1,H27cut2=0; not an accepted cap or original196 verdict'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
