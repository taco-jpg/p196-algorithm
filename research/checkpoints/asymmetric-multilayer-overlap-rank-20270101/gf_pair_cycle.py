"""Exact GF-pair and cyclic column support. Necessary constraints only.
Run python gf_pair_cycle.py 7 10. No Lean check or Lychrel claim.
"""
from itertools import product
from collections import defaultdict,deque
Z=[(q,a,b,int(q+a>=10),int(q+b>=10)) for q in range(19) for a,b in product(range(2),repeat=2)]
def f(z):
 q,a,b,u,v=z;return 2*q+a+b-10*(u+v)
rows=[[18,9,2,9,18,0,9,16,9,0],[8,12,12,8,9,10,6,6,10,9],[18,5,5,18,9,0,13,13,0,9],[8,14,10,14,8,10,4,8,4,10]]
P=[]
for r in rows:
 sol=[]
 for a,b in product(range(2),repeat=2):
  low=[a];high=[b]
  for i in range(10):
   low.append(int(r[9-i]+low[-1]>=10));high.append(int(r[i]+high[-1]>=10))
  if low[-1]==a and high[-1]==b:sol.append([(q,low[9-j],high[j],low[10-j],high[j+1]) for j,q in enumerate(r)])
 assert len(sol)==1;P.append(sol[0])
R=[];S=[];top=[];bot=[];pairs=[]
for e,o in product(Z,repeat=2):
 q,a,b,u,v=e;p,c,d,w,x=o
 if not 0<=f(o)<=18:continue
 R.append((u,b,w,d,q-10*v+u));S.append((a,v,c,x,p-q+10*u-v));top.append(q);bot.append(f(o));pairs.append((e,o))
def masks(arr):
 d=defaultdict(int)
 for i,s in enumerate(arr):d[s]|=1<<i
 return dict(d)
rm=masks(R);sm=masks(S);tm=masks(top);bm=masks(bot);qm=tm
spaces=[(rm[s],sm[s]) for s in sorted(set(rm)&set(sm))]
times=[(bm[q],tm[q]) for q in range(19) if q in bm and q in tm]
ALL=(1<<len(pairs))-1
head=sum(1<<i for i,(e,o) in enumerate(pairs) if e[0]==17 and e[1]==0 and e[4]==1 and o[0]==8 and o[1]==0 and o[4]==0)
C=[(17,5,0),(17,6,11),(17,8,17),(17,13,14)]
def test(depth,offset,h,cycle=True):
 W=depth+4;T=20;D=[ALL]*(W*T);cs=[];inc=[[] for _ in D]
 def ix(x,t):return x*T+t%T
 def add(vs,typ):
  k=len(cs);cs.append((vs,typ))
  for v in vs:inc[v].append(k)
 for t in range(T):
  for x,q in enumerate(C[(t+h)%4]):D[ix(x,t)] &=qm[q]
  D[ix(0,t)] &=head
  j=2*t
  D[ix(W-1,t)]=1<<pairs.index((P[j%4][(offset+(j+1)//4)%10],P[(j+1)%4][(offset+(j+2)//4)%10]))
 for x in range(W):
  if cycle:add(tuple(ix(x,t) for t in range(T)),2)
  for t in range(T):
   if not cycle:add((ix(x,t),ix(x,t+1)),1)
   if x:add((ix(x-1,t),ix(x,t)),0)
 queue=deque(range(len(cs)));queued=set(queue);cnt=0
 while queue:
  k=queue.popleft();queued.remove(k);vs,typ=cs[k];cnt+=1
  old=[D[v] for v in vs]
  if typ<2:
   a,b=old;aa=bb=0
   for l,r in spaces if typ==0 else times:
    al=a&l;br=b&r
    if al and br:aa|=al;bb|=br
   new=[aa,bb]
  else:
   rel=[]
   for d in old:
    edges=[]
    for q in range(19):
     z=d&tm[q];edges.append([(r,z&m) for r,m in bm.items() if z&m])
    rel.append(edges)
   new=[0]*T
   for q0 in range(19):
    forward=[{q0}]
    for edges in rel:
     forward.append({r for q in forward[-1] for r,m in edges[q]})
     if not forward[-1]:break
    if len(forward)!=T+1 or q0 not in forward[-1]:continue
    back={q0}
    for t in range(T-1,-1,-1):
     nxt=set()
     for q in forward[t]:
      for r,m in rel[t][q]:
       if r in back:new[t]|=m;nxt.add(q)
     back=nxt
  for v,o,n in zip(vs,old,new):
   if n==0:return False,cnt
   if n!=o:
    D[v]=n
    for k2 in inc[v]:
     if k2!=k and k2 not in queued:queue.append(k2);queued.add(k2)
 return True,sum(d.bit_count() for d in D)
if __name__=='__main__':
 import sys,time
 assert len(pairs)==5776 and len(spaces)==160
 for d in range(int(sys.argv[1]),int(sys.argv[2])+1):
  st=time.monotonic();out=[test(d,j,h) for j in range(10) for h in range(4)]
  print(d,sum(a for a,b in out),max(b for a,b in out),round(time.monotonic()-st,2),flush=True)
  if d<=9:assert not any(a for a,b in out)
