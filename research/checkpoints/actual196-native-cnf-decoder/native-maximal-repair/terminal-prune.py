from pathlib import Path
# Load only definitions and build first filter, without emitting any new files.
exec(Path('make-prebad.py').read_text().split("r,t,f=gen_pre")[0])
r,t,f=gen_pre(ST,SF); K=len(t)
start=(0,0,0); seen={start:([],[])}; todo=deque([start]); links={}
while todo:
 i,a,b=todo.popleft(); ins,outs=seen[i,a,b]
 for z in range(11):
  for e,u in finishRows(i,z):
   bp=t[b][e] if e is not None else b
   links.setdefault(((a,z),(bp,u)),(ins,outs+([] if e is None else [e])))
 for q in range(19):
  for j,o in stepRows(i,q):
   p=(j,t[a][q],t[b][o])
   if p not in seen:
    if len(seen)>=20000:
     print('cap unknown',len(seen));raise SystemExit
    seen[p]=(ins+[q],outs+[o]);todo.append(p)
from collections import defaultdict
rev=defaultdict(list)
for x,y in links:rev[y].append(x)
badset={(a,z) for a in range(K) for z in range(11) if not f[a][z]}
blocked={x:None for x in badset}; q=deque(badset)
while q:
 y=q.popleft()
 for x in rev[y]:
  if x not in blocked: blocked[x]=y;q.append(x)
seed=(t[0][7],10)
print('triples',len(seen),'terminal links',len(links),'forbidden initial',len(badset),'blocked final',len(blocked),'of',K*11,'seed',seed,'blocked?',seed in blocked)
if seed in blocked:
 chain=[seed]
 while blocked[chain[-1]] is not None:chain.append(blocked[chain[-1]])
 print('seed terminal-cell chain',chain)
 for x,y in zip(chain,chain[1:]):print(x,'->',y,'input/output pairwords',links[x,y])
else:
 print('passing skeleton candidate! save exact final cells')
 Path('candidate.json').write_text(__import__('json').dumps({'trans':t,'final':[[ (a,z) not in blocked for z in range(11)] for a in range(K)]}))
