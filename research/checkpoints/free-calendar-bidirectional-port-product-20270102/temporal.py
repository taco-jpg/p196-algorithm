import numpy as np,networkx as nx,sys,time
from functools import lru_cache
from collections import deque
A=np.loadtxt('/tmp/core4.txt',dtype=np.int64,usecols=(0,1,5,6));G=A[:,2:4];b=A[:,1];cs=set(np.unique(np.load('/tmp/prefix11.npz')['cent']));D=nx.DiGraph();D.add_nodes_from(sorted(cs));D.add_edges_from((x,y,{'g':g}) for x in sorted(cs) for g,y in enumerate(G[x]) if y in cs)
cycles=sorted((tuple(map(int,C)) for C in nx.simple_cycles(D)),key=lambda C:(len(C),C))
@lru_cache(None)
def local(x,g):
 l,h,z=x;out=[[] for _ in range(19)]
 for q in range(19):
  v,B=divmod(q+h,10)
  if g and B!=z:continue
  for u in (0,1):
   L,a=divmod(q+u,10)
   if L!=l:continue
   if g:out[q].extend((a+w,(u,v,w)) for w in range(10))
   else:out[q].append((a+B,(u,v,-1)))
 return out

def successors(x,g):
 T=len(g);o=[local(x[t],g[t]) for t in range(T)];r=min(range(T),key=lambda t:sum(bool(v) for v in o[t]));o=o[r:]+o[:r];path=[];qs=[]
 for root in range(19):
  if not o[0][root]:continue
  reach=[0]*(T+1);reach[T]=1<<root
  for t in range(T-1,-1,-1):
   mask=reach[t+1];reach[t]=sum(1<<q for q in range(19) if any(mask>>k&1 for k,_ in o[t][q]))
  if not reach[0]>>root&1:continue
  def visit(t,q):
   if t==T:
    yield tuple(path[-r:]+path[:-r] if r else path),tuple(qs[-r:]+qs[:-r] if r else qs);return
   qs.append(q)
   for k,y in o[t][q]:
    if reach[t+1]>>k&1:
     path.append(y);yield from visit(t+1,k);path.pop()
   qs.pop()
  yield from visit(0,root)

def run(C,maxnodes,seconds):
 g=tuple(D[x][y]['g'] for x,y in zip(C,C[1:]+C[:1]));B=tuple(int(b[x]) for x in C);root=tuple((v,1-v,9*v if f else -1) for v,f in zip(B,g));terminal=tuple((0,f,1 if f else -1) for f in g);seen={root:None};Q=deque([root]);edges=0;start=time.monotonic();done=0
 while Q:
  x=Q.popleft();done+=1
  for y,q in successors(x,g):
   edges+=1
   if y==terminal and all(q):
    W=[q];a=x
    while seen[a] is not None:a,q0=seen[a];W.append(q0)
    rows=[list(map(int,line.split())) for line in open('/tmp/core4.txt')];heads=[tuple(v[t] for v in W) for t in range(len(C))];cores=[]
    for a in C:
     _,_,p,w,d,*_=rows[a];H=rows[a][7:7+w];cores.append(H+([2*d] if p else [])+H[::-1])
    print('CANDIDATE (requires independent verification)',C,heads,cores,flush=True);return
   if y not in seen:seen[y]=(x,q);Q.append(y)
   if len(seen)>maxnodes or (edges%1024==0 and time.monotonic()-start>seconds):print('truncated',len(C),C[0],len(seen),done,edges,flush=True);return
  if time.monotonic()-start>seconds:print('truncated',len(C),C[0],len(seen),done,edges,flush=True);return
 print('closed',len(C),C[0],len(seen),done,edges,flush=True)
for C in cycles:
 print('cycle',len(C),C[0],''.join(str(D[x][y]['g']) for x,y in zip(C,C[1:]+C[:1])),flush=True);run(C,100000,12)
