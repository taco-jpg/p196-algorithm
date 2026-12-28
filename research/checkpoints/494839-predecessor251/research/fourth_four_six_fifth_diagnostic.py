"""Fresh necessary-prefix diagnostic; no old query or saved transition is replayed.
Scope: phase5 fourth4/6 with a retained fifth coordinate and independent suffix bits.
The output is computational evidence only, not an actual cap witness or theorem.
"""
from pathlib import Path
from itertools import product
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'FOUR_SIX_FIFTH_DIAGNOSTIC.json'
if OUT.exists(): raise SystemExit('Original result exists; do not replay')
spec=ROOT.parent.parent/'semantic_pending/six_eleven_fifth/packet/reference/Spec.lean.txt'
spec_bytes=spec.read_bytes()
left=ast.literal_eval(re.search(r'def leftRows[^=]*:=([\s\S]*?)\n\ndef leftRow',spec_bytes.decode()).group(1))
def norm(q,c):
    out=[]
    for x in q: out.append((x+c)%10);c=(x+c)//10
    return out,c
def low(t):
    q=left[t%8];return norm(q[:((t+3)//4)%20],norm(q+q,0)[1])[1]
def high(t,j):
    q=left[t%8];return norm(q[j%20:][::-1],norm(q[::-1]+q[::-1],0)[1])[1]
def step(t,q,c):
    lo=norm(q,low(t))[0];hi=norm(q[::-1],c)[0][::-1]
    j=(t+3)//4+19
    prev=(left[t%8][j%20]+high(t,j+1))%10
    out=[x+y for x,y in zip(lo,hi)] if t%2 else [x+(prev if i==0 else hi[i-1]) for i,x in enumerate(lo)]
    return out[1:] if t%4==0 else out
result={'status':'COMPUTATIONAL_EVIDENCE_ONLY','physical_witness':False,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'spec_sha256':hashlib.sha256(spec_bytes).hexdigest(),'scope':{'4':[3,4,10,11,12,13],'6':[5,6,14,15]},'cases':{}}
for d,zs in [(4,[3,4,10,11,12,13]),(6,[5,6,14,15])]:
    for z in zs:
        survivors=[]
        for bits in product(range(2),repeat=7):
            q=[7,10,3,d,z];trace=[]
            for t,c in zip(range(5,11),bits):
                q=step(t,q,c);trace.append(q)
            if any(q[0]!=left[(t+6)%8][((t+9)//4)%20] for t,q in enumerate(trace)):continue
            _,v,w,x=q;k3=(x+bits[6])//10;k2=(w+k3)//10
            if not ((v==2 and k2==1) or (v==7 and k2==0)):continue
            if v==2 and (w<10 or (w==10 and k3!=1)):continue
            survivors.append({'bits':bits,'rows6to11':trace,'phase11_cut3':k3,'phase11_cut2':k2})
        result['cases'][f'{d},{z}']={'count':len(survivors),'survivors':survivors}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'counts':{k:v['count'] for k,v in result['cases'].items()}}))
