# Python 3, numpy, scipy, networkx. Run: python precision-seven-projection.py 7 7 > graph.log
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
import networkx as nx
from collections import Counter
import sys
M=int(sys.argv[1]); maxk=int(sys.argv[2]);off=[0]*(M+2)
for m in range(1,M+1):off[m+1]=off[m]+(10**m-1)//11+1
N=off[M+1]; src=[]; dst=[]; gs=[]
for m in range(1,M+1):
 w=np.arange(11,10**m,11,dtype=np.int64); w=w[w%10!=0]; y=w-1; z=y.copy(); R=np.zeros_like(y)
 for _ in range(m):R=10*R+z%10; z//=10
 F=abs(y+R-(10**m-1)); keep=F!=0; w=w[keep]; u=F[keep]; l=np.zeros_like(u)
 while (z:=u%10==0).any():u[z]//=10;l[z]+=1
 for g in (0,1):
  n=m+g-2*l; good=(n>=1)&(n<=M)&(u%11==0); n=n[good]; uu=u[good]; ww=w[good]; good2=uu<10**n; n=n[good2]; uu=uu[good2]; ww=ww[good2]
  src.append((off[m]+ww//11).astype(np.int32));dst.append((np.array(off)[n]+uu//11).astype(np.int32));gs.append(np.full(len(ww),g,dtype=np.int8))
s=np.concatenate(src); t=np.concatenate(dst); g=np.concatenate(gs); del src,dst,gs
A=sp.csr_matrix((np.ones(len(s),dtype=np.int8),(s,t)),shape=(N,N)); nc,L=connected_components(A,directed=True,connection='strong'); sz=np.bincount(L); mask=(L[s]==L[t]) & ((sz[L[s]]>1)|(s==t)); good_ids=set(L[s[mask & (g==1)]].tolist()); print('M',M,'N',N,'edges',len(s),'cyclic growth SCC sizes',Counter(int(sz[i]) for i in good_ids),flush=True)
keep=mask & np.isin(L[s],list(good_ids)); G=nx.DiGraph();G.add_edges_from((int(a),int(b),{'g':int(c)}) for a,b,c in zip(s[keep],t[keep],g[keep]));del A,L,s,t,g
print('middle retained',len(G),G.number_of_edges(),flush=True)
def rev(x,k):return int(str(x).zfill(k)[::-1])
def cap(a,b,g,k):
 D=10**k; aa=(a+rev(b,k))%D
 for c in (0,1):
  h=b+rev(a,k)+c
  if h//D==g:yield aa,(D//10+(h%D)//10 if g else h%D)
def retain(H):
 cs=[]
 for c in nx.strongly_connected_components(H):
  if any(d['g'] for _,_,d in H.subgraph(c).edges(data=True)):cs.append(c)
 print('projected',len(H),H.number_of_edges(),'growth SCC',Counter(map(len,cs)),flush=True)
 J=nx.DiGraph()
 for c in cs:J.add_edges_from(H.subgraph(c).edges(data=True))
 return J
H=nx.DiGraph(); opts={g:[(a,b,aa,bb) for a in range(10) for b in range(1,10) for aa,bb in cap(a,b,g,1) if bb] for g in (0,1)}
for u,v,d in G.edges(data=True):
 g=d['g']; H.add_edges_from(((u,a,b),(v,aa,bb),d) for a,b,aa,bb in opts[g])
H=retain(H)
for k in range(2,maxk+1):
 if not H:break
 J=nx.DiGraph(); prev=10**(k-1)
 for (u,a,b),(v,aa,bb),d in H.edges(data=True):
  g=d['g']
  for i in range(10):
   for j in range(10):
    x=a+i*prev;y=b*10+j
    for low,high in cap(x,y,g,k):
     if low%prev==aa and high//10==bb:J.add_edge((u,x,y),(v,low,high),g=g)
 H=retain(J)
print('FINAL',len(H),H.number_of_edges(),flush=True)
with open('precision-seven-roots.txt','w') as f:
 for u,a,b in H:
  if u==23: print(a,b,file=f)
