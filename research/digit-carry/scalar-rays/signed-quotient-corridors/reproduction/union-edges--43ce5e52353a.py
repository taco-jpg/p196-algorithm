# Merge exact edge masks from complete class_cap logs only.
from collections import defaultdict,deque
from pathlib import Path
import sys
P=[]
for m,f in enumerate(sys.argv[1:]):
 text=Path(f).read_text()
 assert " COMPLETE\n" in text and " CAP\n" not in text
 for l in text.splitlines():
  if l.startswith('edge '):
   s,t,a,b,mask=map(int,l.split()[1:]);P.append((s,t,a,b,mask,m))
print('edge records',len(P),'unique paths',len(set(e[:4] for e in P)))
for c in range(11):
 E=[e for e in P if e[4]>>c&1];deg=defaultdict(int);rev=defaultdict(list);verts=set()
 for s,t,*_ in E:deg[s]+=1;rev[t].append(s);verts|={s,t}
 q=deque(v for v in verts if deg[v]==0);dead=set(q)
 while q:
  for s in rev[q.popleft()]:
   deg[s]-=1
   if deg[s]==0:dead.add(s);q.append(s)
 print(c,'edges',len(E),'survivors',len(verts-dead))
