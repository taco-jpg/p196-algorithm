from pathlib import Path
from itertools import product
import json,hashlib
B=Path(__file__).resolve().parent
parents=Path('/workspace/scratch/cap-normal-sixteen-zero-future-return-0001/packet/COMPONENT_REPORT.json')
rows=json.loads(parents.read_text())['mathematical_consequence']['rows34']
out=[]
for old in rows:
 u0,t0,r0,q0,uh,th,rh=old;base=u0-3
 lows=((u0+1)//10,t0//10,(r0+1)//10)
 ports=[]
 for aa,ab,ad,pn,ub,tb,rb in product(range(19),range(2),range(2),range(2),range(2),range(2),range(2)):
  if ab!=(aa+ad)//10:continue
  p=aa%10+base+ab
  if p>18:continue
  ph=(p+pn)//10;u=(p+1)%10+base+ph
  if u>18 or (u+ub)//10!=uh:continue
  t=(u+lows[0])%10+(u+ub)%10
  if (t+tb)//10!=th:continue
  r=(t+lows[1])%10+(t+tb)%10
  if (r+rb)//10!=rh:continue
  q=(r+lows[2])%10+(r+rb)%10
  allowed=[0,5,6,7,8] if q0==9 else [0,5,6,7,8,9,14,15,16,17]
  if q not in allowed:continue
  ports.append([aa,ab,ad,p,pn,ph,u,t,r,q,ub,tb,rb])
 reduced=sorted({tuple(x[6:]) for x in ports})
 out.append(dict(previous_row=old,base=base,low_UTR35=list(lows),ports=ports,unique_row35=[list(x) for x in reduced],unique_UP35=sorted({(x[6],x[3]) for x in ports}),count=len(ports)))
result=dict(schema=1,status='FINITE_SAVED_DATA_RESEARCH_ONLY',input_rows=rows,input_source_report_sha256=hashlib.sha256(parents.read_bytes()).hexdigest(),equations=['backA35=(A35+backA36)/10','P35=A35%10+base+backA35','backP35=(P35+backP36)/10','U35=(P35+1)%10+base+backP35','current reflected U/T/R35 equal next-row quotients','next T/R/Q emission uses exact current low U/T/R35','Q35 uses checked separate nine/eighteen future support'],port_columns=['A35','backA35','backA36','P35','backP36','backP35','U35','T35','R35','Q35','backU36','backT36','backR36'],rows=out,new_enumeration_runs=1,old_enumeration_runs=0,Lean_acceptance=False)
target=B/'CURRENT_ENUMERATION.json';assert not target.exists();target.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps([dict(previous_row=x['previous_row'],port_count=x['count'],rows35=x['unique_row35'],UP35=x['unique_UP35']) for x in out]))
