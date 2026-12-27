"""Fixed52668-assignment source-only continuation; no new orbit search."""
from explore_eighth_joint import low,high,step,OUT,XS,PAIRS
from itertools import product
import json
prior=json.loads((OUT/'EIGHTH_JOINT_EXPLORATION.json').read_text())
allowed={(r['U7'],r['U8']) for r in prior['rows']}
incoming=[]
for x,a8,a9,a,b in product(XS,range(19),range(19),range(2),range(2)):
 A=[9,16,11,9,7,2,9,x+7,a8,a9];P=step(A,a,True);U=step(P,b,True)
 if P[:8]!=[10,6,9,1,17,9,12,x-3] or U[:8]!=[1,7,15,10,9,8,3,x] or (x,U[8]) not in allowed:continue
 incoming.append({'U7':x,'U8':U[8],'U9':U[9],'A8':a8,'A9':a9,'P8':P[8],'P9':P[9],'cuts':[a,b]})
incmap={(x,y):{r['U9'] for r in incoming if (r['U7'],r['U8'])==(x,y)} for x,y in allowed}
future=[]
for (x,y),z,bits in product(sorted(allowed),range(19),product(range(2),repeat=6)):
 U=[1,7,15,10,9,8,3,x,y,z]
 T=step(U,bits[0]);R=step(T,bits[1]);Q=step(R,bits[2]);B=step(Q,bits[3],True);C=step(B,bits[4]);D=step(C,bits[5])
 if max(D)>9 or Q[:6]!=[11,2,7,9,9,9] or (x,Q[6]) not in PAIRS:continue
 if [high(v,a)[6] for v,a in zip((U,T,R,Q),bits[:4])]!=[0,0,1,1]:continue
 future.append({'U7':x,'U8':y,'U9':z,'Q6_Q7_Q8_Q9':Q[6:],'cuts':list(bits),'incoming_possible':z in incmap[x,y]})
rows=[]
for x,y in sorted(allowed):
 f={r['U9'] for r in future if (r['U7'],r['U8'])==(x,y)};i=incmap[x,y]
 rows.append({'U7':x,'U8':y,'incoming':sorted(i),'future':sorted(f),'intersection':sorted(i&f)})
j={'status':'SOURCE_ONLY_NECESSARY_PREFIX_RESTRICTION','incoming_domain':10108,'future_domain':42560,'incoming_rows':len(incoming),'future_rows':len(future),'excluded_pairs':[(r['U7'],r['U8']) for r in rows if not r['intersection']],'rows':rows,'incoming':incoming,'future':future}
(OUT/'NINTH_ALL_EXPLORATION.json').write_text(json.dumps(j,indent=2)+'\n')
print(json.dumps({'incoming_domain':10108,'future_domain':42560,'excluded_pairs':j['excluded_pairs'],'strict_restrictions':[r for r in rows if r['intersection']!=r['future']],'pair_count_after':sum(bool(r['intersection']) for r in rows)},indent=2))
