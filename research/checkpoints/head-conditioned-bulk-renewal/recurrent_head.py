from collections import Counter
import networkx as nx
from pathlib import Path
import sys

def canon(q):return min(q[i:]+q[:i] for i in range(len(q)))
def image(q):
 p=len(q);k=next(i for i,a in enumerate(q) if a!=9);l=[0]*p;h=[0]*p;c=int(q[k]>9)
 for j in range(1,p+1):
  i=(k+j)%p;c,l[i]=divmod(q[i]+c,10)
 c=int(q[k]>9)
 for j in range(1,p+1):
  i=(k-j)%p;c,h[i]=divmod(q[i]+c,10)
 return tuple(canon(tuple(l[i]+h[(i-g)%p] for i in range(p))) for g in (0,1))
def head(a,b):
 g=int(a+b>=10);return g,(a+1-10*(a//10) if g else 2*a+b)
D={}; periods={}
for s in Path(sys.argv[1]).read_text().splitlines():
 t=list(map(int,s.split()));q=tuple(t[1:-1]);D[q]=t[-1];periods[q]=t[0]
G=nx.DiGraph()
for q,mask in D.items():
 imgs=image(q)
 for a in range(1,19):
  if mask>>(a-1)&1:
   for b in (0,1):
    g,aa=head(a,b);w=imgs[g];assert D[w]>>(aa-1)&1;G.add_edge((q,a),(w,aa),g=g)
C=list(nx.strongly_connected_components(G))
cyc=[s for s in C if len(s)>1 or G.has_edge(next(iter(s)),next(iter(s)))]
closed=[s for s in cyc if all(w in s for v in s for w in G.successors(v))]
print('vertices',len(G),'edges',G.number_of_edges(),'SCCs',len(C),'cyclic',len(cyc),'closed',len(closed))
print('cyclic component sizes',Counter((len(s),sum(periods[q]==6 for q,a in s)) for s in cyc))
print('closed component sizes',Counter((len(s),sum(periods[q]==6 for q,a in s)) for s in closed))
V=[v for v in G if periods[v[0]]==6];H=G.subgraph(V);assert nx.is_directed_acyclic_graph(H)
rank={};nxt={}
for v in reversed(list(nx.topological_sort(H))):
 r,w=max((rank.get(w,0),w) for w in G.successors(v));rank[v]=r+1;nxt[v]=w
v=max(rank,key=rank.get)
print('maximum primitive-six lifetime',rank[v]);print('rank distribution',sorted(Counter(rank.values()).items()))
path=[]
while v in rank:
 path.append(v);v=nxt[v]
path.append(v);print('witness',path)
