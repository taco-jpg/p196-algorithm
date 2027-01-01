from collections import defaultdict,deque
from math import gcd
import json
G=defaultdict(dict)
for line in open('scc_labels.txt'):
 c,i,n,e=line.split();G[int(c)][int(i)]=[(int(x),int(y)) for x,y in (z.split(':') for z in e.rstrip(',').split(','))]
g=max(G.values(),key=len)
A={(i,p):[(x,(j,1-p)) for x,j in es] for i,es in g.items() for p in [0,1]};rev=defaultdict(list)
for i,es in A.items():
 for x,j in es:rev[j].append((x,i))
def bfs(A,root):
 d={root:()};q=deque([root])
 while q:
  i=q.popleft()
  for x,j in A[i]:
   if j not in d:d[j]=d[i]+(x,);q.append(j)
 return d
best=None
for r in g:
 if len(g[r])<2:continue
 root=(r,0);f=bfs(A,root);b=bfs(rev,root);assert len(f)==len(b)==2108
 loops={}
 for i,es in A.items():
  for x,j in es:
   w=f[i]+(x,)+b[j][::-1];assert len(w)%2==0
   v=(sum(w)-9*len(w),sum((-1)**k*x for k,x in enumerate(w)))
   if v not in loops or len(w)<len(loops[v]):loops[v]=w
 items=sorted(loops.items(),key=lambda p:len(p[1]));
 for i,(v,w) in enumerate(items):
  for z,u in items[i+1:]:
   if v[0]*z[1]!=v[1]*z[0] or v[0]*z[0]+v[1]*z[1]>=0:continue
   a,b=abs(z[0] or z[1]),abs(v[0] or v[1]);d=gcd(a,b);a//=d;b//=d;length=a*len(w)+b*len(u)
   if best and length>=best[0]:continue
   if w*a+u*b==u*b+w*a:continue
   best=(length,r,a,v,w,b,z,u)
print(best)
open('neutral.json','w').write(json.dumps({'length':best[0],'state':best[1],'a':best[2],'v':best[3],'w':best[4],'b':best[5],'z':best[6],'u':best[7]},indent=2)+'\n')
