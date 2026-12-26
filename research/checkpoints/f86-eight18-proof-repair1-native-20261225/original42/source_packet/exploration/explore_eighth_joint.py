"""Bounded source-only prefix calculation; no full-word/reachability claim."""
from itertools import product
from pathlib import Path
import json
OUT=Path(__file__).parent
XS=(4,6,7,8,9,10,11)
PAIRS={(4,9),(4,10),(6,9),(7,9),(7,10),(8,10),(9,10),(9,14),(10,11),(11,11)}
def low(p):
    l=[0]
    for v in p:l.append((v+l[-1])//10)
    return l
def high(p,a):
    h=[0]*len(p)+[a]
    for i in range(len(p)-1,-1,-1):h[i]=(p[i]+h[i+1])//10
    return h
def step(p,a,grow=False):
    l=low(p);h=high(p,a)
    if grow:return [(p[i]+l[i])%10+(1 if i==0 else (p[i-1]+h[i])%10) for i in range(len(p))]
    return [(p[i]+l[i])%10+(p[i]+h[i+1])%10 for i in range(len(p))]
def main():
    incoming=[]
    for x,a8,a,b in product(XS,range(19),range(2),range(2)):
        A=[9,16,11,9,7,2,9,x+7,a8]
        P=step(A,a,True);U=step(P,b,True)
        if P[:8]!=[10,6,9,1,17,9,12,x-3] or U[:8]!=[1,7,15,10,9,8,3,x]:continue
        if high(P,b)[7]!=0:continue
        incoming.append({'x':x,'y':U[8],'A8':a8,'P8':P[8],'cuts':[a,b]})
    support={(r['x'],r['y']) for r in incoming}
    future=[]
    for (x,y),bits in product(sorted(support),product(range(2),repeat=6)):
        U=[1,7,15,10,9,8,3,x,y]
        T=step(U,bits[0]);R=step(T,bits[1]);Q=step(R,bits[2]);B=step(Q,bits[3],True);C=step(B,bits[4]);D=step(C,bits[5])
        if max(D)>9:continue
        if Q[:6]!=[11,2,7,9,9,9] or (x,Q[6]) not in PAIRS:continue
        if [high(v,a)[6] for v,a in zip((U,T,R,Q),bits[:4])]!=[0,0,1,1]:continue
        future.append({'x':x,'y':y,'Q':Q[6:],'cuts':list(bits)})
    rows=[]
    for x,y in sorted({(r['x'],r['y']) for r in future}):
        inc=[r for r in incoming if (r['x'],r['y'])==(x,y)]
        fut=[r for r in future if (r['x'],r['y'])==(x,y)]
        rows.append({'U7':x,'U8':y,'A8':sorted({r['A8'] for r in inc}),'P8':sorted({r['P8'] for r in inc}),'Q6_Q7_Q8':sorted({tuple(r['Q']) for r in fut})})
    obj={'status':'SOURCE_ONLY_BOUNDED_PREFIX_CALCULATION_NOT_REACHABILITY','incoming_domain':532,'incoming_survivors':len(incoming),'incoming_pairs':len(support),'future_domain':len(support)*64,'future_survivors':len(future),'joint_pairs':len(rows),'rows':rows,'incoming':incoming,'future':future}
    (OUT/'EIGHTH_JOINT_EXPLORATION.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(json.dumps({k:v for k,v in obj.items() if k not in ('incoming','future')},indent=2))
if __name__=='__main__':main()
