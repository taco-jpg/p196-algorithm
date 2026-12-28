from pathlib import Path
from itertools import product
import json
B=Path(__file__).resolve().parent
out=B/'NEW_ARITHMETIC_CHECK.json'
assert not out.exists()
expected=[(9,9,9,9,1,0,0),(10,1,4,9,1,1,0),(10,1,4,10,1,1,1),
 (11,2,5,11,0,0,0),(11,2,6,14,0,1,1),(11,3,7,15,1,0,0),
 (11,3,7,16,1,0,1),(12,4,9,9,0,0,0),(14,9,9,9,1,0,0)]
triples=[];survivors=[]
for u,a,b,c in product(range(9,19),range(2),range(2),range(2)):
 t=u%10+(u+a)%10;r=(t+1)%10+(t+b)%10;q=(r+1)%10+(r+c)%10
 premises=(u+a)//10==1 and (t+b)//10==0 and (r+c)//10==0 and q in [9,10,11,14,15,16]
 row=(u,t,r,q,a,b,c)
 ok=not premises or row in expected
 assert ok
 triples.append(dict(row=list(row),premises=premises,passed=ok))
 if premises:survivors.append(row)
assert survivors==expected
ancestors=[]
for a,delta in product(range(9,19),range(2)):
 p=a%10;u=(p+1)%10+9
 premises=(a+delta)//10==1 and u in [9,10,11,12,14]
 conclusion=p in [9,0,1,2,4] and (u!=9 or (a,p,a//10,delta)==(9,9,0,1)) and (u==9 or (a==u and p+10==u and a//10==1 and (p+1)//10==0))
 assert not premises or conclusion
 ancestors.append(dict(a=a,delta=delta,p=p,u=u,premises=premises,passed=not premises or conclusion))
report=dict(schema=1,status='PASS_NEW_ROW39_ARITHMETIC_ONLY',triple_ports=len(triples),ancestor_ports=len(ancestors),surviving_rows=[list(r) for r in survivors],triple_records=triples,ancestor_records=ancestors,scope='One new finite enumeration of the exact two private scalar signatures. This is DATA, not proof of actual realizability or Lean acceptance.',historical_enumerations_repeated=0,failed=0)
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','triple_ports','ancestor_ports','surviving_rows','failed']}))
