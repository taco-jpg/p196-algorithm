import json,networkx as nx
from collections import Counter
from rank_alt import read
E,G=read('alternate_graph.txt');J=json.load(open('alternate_rank.json')); covered=set();n=0
for C in J:
 assert C['status']=='exact_rank';S=set(C['vertices']);assert S in list(map(set,nx.strongly_connected_components(G)))
 r={tuple(a[:-1]):a[-1] for a in C['rank']};w=lambda u,i:r.get(('w',u,i),0);o=lambda u:r.get(('o',u),0);drop=Counter()
 for j,u,v,A,B,t in E:
  if u not in S or v not in S:continue
  assert j in C['edges'];covered.add(j);n+=1
  assert all(w(u,i)>=0 for i in range(len(A))) and all(w(v,i)>=0 for i in range(len(B)))
  for i,(p,x,z,m,f) in enumerate(A):
   assert x==f
   if z>=0:assert p==B[z][0]*m and w(u,i)>=w(v,z)
  delta=o(u)-o(v)+sum(w(u,i)*p*x for i,(p,x,z,m,f) in enumerate(A))-sum(w(v,i)*p*y for i,(p,y) in enumerate(B));assert delta>=t*C['scale'];drop[(t,delta)]+=1
 print('SCC',len(S),'min physical drop',min(d for t,d in drop if t),'min identity drop',min(d for t,d in drop if not t),'physical',sum(v for (t,d),v in drop.items() if t),'identity',sum(v for (t,d),v in drop.items() if not t))
for S in nx.strongly_connected_components(G):
 ee=[e for e in E if e[1] in S and e[2] in S]
 if any(e[-1] for e in ee):assert all(e[0] in covered for e in ee)
print('exact integer verification:',n,'edges, every SCC with physical step covered')
