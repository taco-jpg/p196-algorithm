exec(open('gen_class3_stack_cycle.py').read().split('data=')[0])
import re
k=4;certs=allcerts[k-1];groups=[];cur=[];weight=0
for c in certs:
 wt=sum(map(len,c[1]))+sum(map(len,c[2]))
 if cur and (weight+wt>80 or len(cur)>=8):groups.append(cur);cur=[];weight=0
 cur.append(c);weight+=wt
if cur:groups.append(cur)
seen={}
for gi,group in enumerate(groups):
 if not Path(f'Class3Stack4Group{gi}Data.lean').exists():continue
 a,X,B=group[0]
 for r in range(14):
  key=(r,tuple(X[r]),tuple(X[r+1]),tuple(B[r]),tuple(B[r+1]))
  if key not in seen:seen[key]=(gi,r);continue
  old,rr=seen[key]
  mod=f'Class3Stack4Group{gi}Edge{r//3*3}'
  if Path(mod+'.olean').exists():continue
  src=f'Class3Stack4Group{old}Edge{rr//3*3}'
  p=Path(mod+'.lean');s=p.read_text()
  if f'import {src}\n' not in s:s=f'import {src}\n'+s
  s,n=re.subn(rf'(theorem edge{r} : [^\n]+:=) by\n  rw \[←fast_forward_eq\]\n  decide \+kernel',rf'\1 {src}.edge{rr}',s)
  if n:print(mod,r,src)
  p.write_text(s)
