from itertools import product
import json
from pathlib import Path
out={}
for name,low,back in [("odd_seven",(0,1,0),(0,1,1)),("odd_eight",(0,1,1),(1,0,1))]:
 rows=[]
 for x,eta,theta,phi in product(range(19),range(2),range(2),range(2)):
  t=(x+low[0])%10+(x+eta)%10
  r=(t+low[1])%10+(t+theta)%10
  q=(r+low[2])%10+(r+phi)%10
  if ((x+eta)//10,(t+theta)//10,(r+phi)//10)==back and q in [9,10,11,14]:rows.append([x,t,r,q,eta,theta,phi])
 out[name]={"low":low,"back":back,"rows":rows,"status":"NECESSARY_SCALAR_EVIDENCE_ONLY_NOT_LEAN_PROOF"}
Path(__file__).with_name("NECESSARY_ROWS.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out))
