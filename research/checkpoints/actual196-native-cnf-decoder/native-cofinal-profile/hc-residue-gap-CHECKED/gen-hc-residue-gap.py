"""Scalar diagnostic only; emits finite candidate original-Walk invariant.
Lean independently checks every adjacency and terminal consequence.
"""
from pathlib import Path
import os,json,gzip,base64,collections
out=Path(__file__).resolve().parent
os.chdir(out.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())))
T=D['compactTr']; rev=collections.defaultdict(set)
for a,row in enumerate(T):
 for b in row:rev[b].add(a)
anc={47};todo=collections.deque(anc)
while todo:
 for a in rev[todo.popleft()]:
  if a not in anc:anc.add(a);todo.append(a)
start=(0,0,0,0);seen={start};todo=collections.deque([start]);nodes=[]
while todo:
 i,a,b,p=cur=todo.popleft();nodes.append(cur)
 for q in ([12] if i==0 else range(19)):
  if T[a][q] not in anc:continue
  for j,o in stepRows(i,q):
   v=(j,T[a][q],T[b][o],1-p)
   if v not in seen:seen.add(v);todo.append(v)
assert len(anc)==22 and len(nodes)==91
(out/'hc-residue-gap-data.json').write_text(json.dumps({'ancestors':sorted(anc),'nodes':nodes},indent=2)+'\n')
