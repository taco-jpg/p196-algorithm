"""Focused SAME-two-growth / six-future-cut source-only projection."""
from explore_eighth_joint import low,high,step,OUT
from itertools import product
import json

branches=[(4,9),(9,7),(9,9),(9,14)]
results=[]
for x,y in branches:
 incoming=[]
 for a8,a9,a,b in product(range(19),range(19),range(2),range(2)):
  A=[9,16,11,9,7,2,9,x+7,a8,a9];P=step(A,a,True);U=step(P,b,True)
  if P[:8]!=[10,6,9,1,17,9,12,x-3] or U[:9]!=[1,7,15,10,9,8,3,x,y]:continue
  incoming.append({'U9':U[9],'A8':a8,'A9':a9,'P8':P[8],'P9':P[9],'cuts':[a,b]})
 possible={r['U9'] for r in incoming};future=[]
 for z,bits in product(range(19),product(range(2),repeat=6)):
  U=[1,7,15,10,9,8,3,x,y,z]
  T=step(U,bits[0]);R=step(T,bits[1]);Q=step(R,bits[2]);B=step(Q,bits[3],True);C=step(B,bits[4]);D=step(C,bits[5])
  if max(D)>9:continue
  if Q[:6]!=[11,2,7,9,9,9]:continue
  if [high(v,a)[6] for v,a in zip((U,T,R,Q),bits[:4])]!=[0,0,1,1]:continue
  future.append({'U9':z,'Q6_Q7_Q8_Q9':Q[6:],'cuts':list(bits),'incoming_possible':z in possible})
 results.append({'U7':x,'U8':y,'incoming_domain':1444,'incoming_survivors':len(incoming),'incoming_U9':sorted(possible),'future_domain':1216,'future_survivors':len(future),'future_U9':sorted({r['U9'] for r in future}),'joint_U9':sorted({r['U9'] for r in future if r['incoming_possible']}),'joint_correlations':sorted({(r['U9'],*r['Q6_Q7_Q8_Q9']) for r in future if r['incoming_possible']}),'incoming':incoming,'future':future})
(OUT/'NINTH_FOCUSED_EXPLORATION.json').write_text(json.dumps({'status':'SOURCE_ONLY_NOT_REACHABILITY','branches':results},indent=2)+'\n')
print(json.dumps([{k:v for k,v in r.items() if k not in ('incoming','future','joint_correlations')} for r in results],indent=2))
