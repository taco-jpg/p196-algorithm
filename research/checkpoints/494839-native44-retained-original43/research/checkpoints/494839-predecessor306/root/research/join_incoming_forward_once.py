from pathlib import Path
import json
R=Path(__file__).resolve().parent
out=R/'JOIN_INCOMING_FORWARD_RESULT.json'
guard=R/'JOIN_INCOMING_FORWARD_ENTERED.json'
assert not out.exists() and not guard.exists()
guard.write_text(json.dumps({'status':'ENTERED','inputs':'v=3/7,U/S=Fin19,beta/gamma=Fin2','cells':2888})+'\n')
t=json.loads((R/'FORWARD_SIXTH_OBSERVATION.json').read_text())
def old(v,u,e):
 if v==3:return (u<=6 or 10<=u<=15) and (u not in [6,15] or e==0)
 return (2<=u<=9 or 11<=u<=18) and (u not in [2,11] or e==1)
rows=[];tables={3:[[] for _ in range(19)],7:[[] for _ in range(19)]}
for v in [3,7]:
 for u in range(19):
  for s in range(19):
   for beta in range(2):
    b=(s+beta)//10
    x=u%10+v+(u+b)//10
    k=(s+u//10)%10+(u+b)%10
    for gamma in range(2):
     e=(k+gamma)//10
     table=t['table13' if v==3 else 'table17']
     if not old(v,u,e) or x>=19 or k not in table[x]:continue
     rows.append({'v':v,'u':u,'s':s,'beta':beta,'gamma':gamma,'x57':x,'sixth57':k,'e57':e})
     if s not in tables[v][u]:tables[v][u].append(s)
result={'status':'COMPUTATIONAL_ONLY','cells':2888,'retained':len(rows),'tables':tables,'rows':rows,'premises':'Accepted incoming bounds plus proposed forward Allowed table; no numerical replay of predecessor classifications.'}
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'cells':2888,'retained':len(rows),'tables':tables,'s9':[r for r in rows if r['s']==9]}))
