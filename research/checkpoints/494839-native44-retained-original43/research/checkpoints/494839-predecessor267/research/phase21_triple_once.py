from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase21_triple_result.json'
assert not OUT.exists(), 'New once-only phase21 query already has a result; read it.'
spec=(ROOT/'Spec_input.lean').read_bytes()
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
start=time.monotonic(); survivors=[];evaluated=0; cut_survivors=0
for C,r,bits in itertools.product(range(2),range(19),itertools.product(range(2),repeat=8)):
    evaluated+=1;a,b,c,d,e,f,g,h=bits
    if (r+a)//10!=1: continue
    cut_survivors+=1
    q21=[9,5+2*C,r];q22=step(21,q21,a)[:3]
    if q22[:2]!=[18,11+4*C]:continue
    q23=step(22,q22,b)[:3]
    if q23[:2]!=[16,11+4*C] or (q23[2]+c)//10!=C:continue
    q24=step(23,q23,c)[:3]
    if q24[:2]!=[14,3+9*C]:continue
    q25=step(24,q24,d)[:2]
    if q25[0]!=8:continue
    q26=step(25,q25,e)[:2]
    if q26[0]!=17:continue
    q27=step(26,q26,f)[:2]
    if q27[0]!=14:continue
    q28=step(27,q27,g)[:2]
    if q28[0]!=9:continue
    q29=step(28,q28,h)[:1]
    if q29[0]!=17:continue
    survivors.append({'C23':C,'r21':r,'carries21to28':bits,'rows':{str(t):q for t,q in zip(range(21,30),[q21,q22,q23,q24,q25,q26,q27,q28,q29])}})
cover=sorted({(s['C23'],s['r21'],s['carries21to28'][0],s['rows']['25'][1]) for s in survivors})
result={'schema':'P196_NEW_PHASE21_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','source_spec_sha256':hashlib.sha256(spec).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'evaluated':evaluated,'cut21_survivors':cut_survivors,'survivor_count':len(survivors),'cover_C23_r21_a21_q25second':cover,'survivors':survivors,'elapsed_seconds':time.monotonic()-start,'scope':'SAME-prefix necessity relaxation, actual carries separately bounded; not an accepted cap or original196 verdict'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
