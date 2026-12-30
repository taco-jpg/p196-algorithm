"""Extract finite original-state candidates; Lean verifies each rule later."""
import json
from pathlib import Path
r=Path(__file__).parent
d=json.loads((r/'ten_family_probe.json').read_text())['rows']

def actual(p,c):
 q=p+([] if c is None else [c])+p[::-1];carry=[0];out=[]
 for x in q:
  s=x+carry[-1];out.append(s%10);carry.append(s//10)
 ext=out+[carry[-1]];L=len(q)
 return [(carry[-1],carry[i],carry[L-i],-1 if carry[-1]==0 else ext[L-i],i>0) for i in range(len(p)+1)]
cert=[]
for t in range(10):
 a=d[0]['orbit'][t];b=d[1]['orbit'][t];v=d[0]['orbit'][t+1];w=d[1]['orbit'][t+1]
 sa=actual(a['pairs'],a['center']);sb=actual(b['pairs'],b['center'])
 ok=(a['pairs'][:8]==b['pairs'][:8] and a['pairs'][8:]==b['pairs'][10:] and a['center']==b['center'] and sa[8]==sb[8]==sb[10] and v['pairs'][:8]==w['pairs'][:8] and v['pairs'][8:]==w['pairs'][10:] and v['center']==w['center'])
 rec={'t':t,'ok':ok,'source_pre':b['pairs'][:8],'source_block':b['pairs'][8:10],'source_post':b['pairs'][10:],'source_center':b['center'],'target_pre':w['pairs'][:8],'target_block':w['pairs'][8:10],'target_post':w['pairs'][10:],'target_center':w['center'],'flag':sb[0][0],'mid':sb[8],'last':sb[-1],'left_high':[s[2] for s in sb[1:9]],'block_high':[s[2] for s in sb[9:11]],'right_high':[s[2] for s in sb[11:]]}
 cert.append(rec);print(t,ok,'block',rec['source_block'],'->',rec['target_block'],'mid',rec['mid'])
(r/'loop_candidates.json').write_text(json.dumps({'status':'UNVERIFIED_CANDIDATES','rows':cert},indent=2)+'\n')
