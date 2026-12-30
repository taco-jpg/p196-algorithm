"""Test an alternative periodic incoming family; no universal claim."""
import json
from pathlib import Path

def advance(p,c):
 q=p+([] if c is None else [c])+p[::-1]
 ds=[];carry=0
 for a in q:
  s=a+carry;ds.append(s%10);carry=s//10
 if carry:ds.append(carry)
 h=len(ds)//2
 return [ds[i]+ds[-1-i] for i in range(h)],None if len(ds)%2==0 else 2*ds[h]

def bad(p,c):return (all(x<=9 for x in p) and (c is None or c<=9)) or (p[0]==11 and all(x in (0,11) for x in p) and (c is None or c in (0,11)))
rows=[]
for r in range(5):
 p=[1,3,0,12,8,7,12,18]+[12,18]*r+[12,18];c=12
 orbit=[{'pairs':p,'center':c,'bad':bad(p,c)}]
 for t in range(17):
  p,c=advance(p,c);orbit.append({'pairs':p,'center':c,'bad':bad(p,c)})
 target=[11,7,18,12,4]+[6]*(2*r+7)
 record={'r':r,'u18_exact':orbit[10]['pairs']==target and orbit[10]['center'] is None,'first_bad':next((i for i,w in enumerate(orbit) if w['bad']),None),'orbit':orbit}
 rows.append(record)
 print('r',r,'U18_at10',record['u18_exact'],'first_bad',record['first_bad'],'row10',orbit[10])
Path(__file__).with_name('ten_family_probe.json').write_text(json.dumps({'status':'COMPUTATIONAL_ONLY','rows':rows},indent=2)+'\n')
