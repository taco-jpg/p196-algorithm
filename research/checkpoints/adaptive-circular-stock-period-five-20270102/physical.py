import sys,networkx as nx
p=int(sys.argv[1]);k=int(sys.argv[2]);P=18*19**(k-1);B=19**(k-1)
def dec(a,k):
 w=[]
 for _ in range(k):a,z=divmod(a,19);w.append(z)
 return w[::-1]
def enc(w):
 a=0
 for z in w:a=19*a+z
 return a
def construct(q,c):
 h=[min(9,z) for z in q];l=[z-a for z,a in zip(q,h)]
 return int(''.join(map(str,h+([] if c==10 else [c])+l[::-1])))
def folded(n):
 d=list(map(int,str(n)));m=len(d)//2
 return [d[i]+d[-1-i] for i in range(m)],d[m] if len(d)%2 else 10
def calc(w,c,g):
 q=[18 if g else 1]+w*6
 n=construct(q,c);m=n+int(str(n)[::-1]);qq,cc=folded(m)
 assert (len(str(m))>len(str(n)))==bool(g)
 v=qq[1+2*p:1+3*p]
 if not all(qq[1+j]==v[j%p] for j in range(2*p,4*p)):raise AssertionError((w,c,g))
 return v,cc,qq[1+4*p:]
groups=[]
for line in open(f'c{p}.log'):
 if line.startswith('G SCC:'):groups.append([])
 elif ' center ' in line:
  a,w,_,c,_,f,_,g=line.split();groups[-1].append((int(a),list(map(int,w.rstrip(',').split(','))),int(c),int(f),int(g)))
G=nx.DiGraph()
for line in open(f'dump{p}.log'):
 if line.startswith('EDGE '):
  _,a,b,g=line.split();G.add_edge(a,b,g=int(g))
checks=0
for group in groups:
 ids={a:(w,c) for a,w,c,f,g in group}
 for a,w,c,f,g in group:
  for flag,t in enumerate((f,g)):
   if t not in ids:continue
   v,cc,tail=calc(w,c,flag)
   assert tail==[v[j%p] for j in range(len(tail))]
   rotate=len(tail)%p;v=v[rotate:]+v[:rotate]
   assert (v,cc)==ids[t],(a,t,v,cc,ids[t]);checks+=1
print('independent center edge checks',checks,flush=True)
E={};attempt=0
for node in G:
 groupidx,a=map(int,node.split(':'));ci,prefixid=divmod(a,P);group=groups[groupidx-1];_,w,c,_,_=group[ci];prefix=dec(prefixid+B,k)
 for r in range(p):
  attempt+=1;stocklen=4*p+r;phase=w[-r:]+w[:-r] if r else w
  q=prefix+[phase[j%p] for j in range(stocklen)];n=construct(q,c);m=n+int(str(n)[::-1]);qq,cc=folded(m);g=int(len(str(m))>len(str(n)));rr=(len(qq)-k)%p
  for nextnode,ed in G[node].items():
   if ed['g']!=g:continue
   gi,aa=map(int,nextnode.split(':'));cii,pi=divmod(aa,P);_,ww,ccc,_,_=groups[gi-1][cii]
   if cc!=ccc or qq[:k]!=dec(pi+B,k):continue
   ph=ww[-rr:]+ww[:-rr] if rr else ww
   if qq[k:]!=[ph[j%p] for j in range(len(qq)-k)]:continue
   assert str(m)!=str(m)[::-1]
   E[(node,r)]=((nextnode,rr),g);break
H=nx.DiGraph();H.add_edges_from((a,b,{'g':g}) for a,(b,g) in E.items());s=[c for c in nx.strongly_connected_components(H) if any(d['g'] and b in c for a in c for b,d in H[a].items())];print('physical attempts',attempt,'exact fixed-cut edges',len(E),'growth SCCs',len(s),'sizes',sorted(map(len,s)),flush=True)
if s: print('candidate',nx.find_cycle(H.subgraph(s[0])))
