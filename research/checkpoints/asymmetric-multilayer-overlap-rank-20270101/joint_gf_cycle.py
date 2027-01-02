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
rm=masks(R);sm=masks(S);tm=masks(top);bm=masks(bot)
spaces=[(rm[s],sm[s]) for s in sorted(set(rm)&set(sm))]
ALL=(1<<len(pairs))-1
head=sum(1<<i for i,(e,o) in enumerate(pairs) if e[0]==17 and e[1]==0 and e[4]==1 and o[0]==8 and o[1]==0 and o[4]==0)
C=[(17,5,0),(17,6,11),(17,8,17),(17,13,14)]
def groups(mask):
 return [(q,r,z&b) for q,a in tm.items() if (z:=mask&a) for r,b in bm.items() if z&b]
GE=[]
for a,b in spaces:
 for q,r,am in groups(a):
  for s,t,bm_ in groups(b):GE.append((19*q+s,19*r+t,am,bm_))
print('GE',len(GE),flush=True)
def joint(old):
 T=len(old)//2;rel=[]
 for t in range(T):
  a,b=old[t],old[t+T];e={}
  for src,dst,am,bm_ in GE:
   al=a&am
   if al and (bl:=b&bm_):
    k=(src,dst)
    if k in e:
     aa,bb=e[k];e[k]=aa|al,bb|bl
    else:e[k]=al,bl
  if not e:return [0]*len(old)
  rel.append(e)
 cut=min(range(T),key=lambda t:len({s for s,d in rel[t]}));rel=rel[cut:]+rel[:cut]
 start={s for s,d in rel[0]} & {d for s,d in rel[-1]}
 A=[{s:1<<s for s in start}]
 for e in rel:
  n=defaultdict(int);p=A[-1]
  for s,d in e:
   if s in p:n[d]|=p[s]
  if not n:return [0]*len(old)
  A.append(n)
 valid={s:1<<s for s in start if A[-1].get(s,0)&(1<<s)}
 if not valid:return [0]*len(old)
 new=[0]*len(old);B=valid
 for t in range(T-1,-1,-1):
  n=defaultdict(int);p=A[t];i=(t+cut)%T
  for (s,d),(a,b) in rel[t].items():
   if s in p and d in B and p[s]&B[d]:
    new[i]|=a;new[i+T]|=b;n[s]|=B[d]
  B=n
 return new

def test(depth,offset,h):
 W=depth+4;T=20;D=[ALL]*(W*T);cs=[];inc=[[] for _ in D]
 def ix(x,t):return x*T+t%T
 def add(vs,typ):
  k=len(cs);cs.append((vs,typ))
  for v in vs:inc[v].append(k)
 for t in range(T):
  for x,q in enumerate(C[(t+h)%4]):D[ix(x,t)] &=tm[q]
  D[ix(0,t)] &=head
  j=2*t
  D[ix(W-1,t)]=1<<pairs.index((P[j%4][(offset+(j+1)//4)%10],P[(j+1)%4][(offset+(j+2)//4)%10]))
 for x in range(W):
  add(tuple(ix(x,t) for t in range(T)),2)
  for t in range(T):
   if x:add((ix(x-1,t),ix(x,t)),0)
 queue=deque(range(len(cs)));queued=set(queue);cnt=0;stage=0
 while True:
  if not queue:
   if stage:return True,cnt,sum(d.bit_count() for d in D)
   stage=1
   for x in range(1,W):add(tuple(ix(y,t) for y in [x-1,x] for t in range(T)),3)
   queue.extend(k for k,(_,ty) in enumerate(cs) if ty==3);queued.update(queue)
  k=queue.popleft();queued.remove(k);vs,typ=cs[k];cnt+=1
  old=[D[v] for v in vs]
  if typ==0:
   a,b=old;aa=bb=0
   for l,r in spaces:
    al=a&l;br=b&r
    if al and br:aa|=al;bb|=br
   new=[aa,bb]
  elif typ==2:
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
  else:new=joint(old)
  for v,o,n in zip(vs,old,new):
   if n==0:return False,cnt,0
   if n!=o:
    D[v]=n
    for k2 in inc[v]:
     if k2!=k and k2 not in queued:queue.append(k2);queued.add(k2)
if __name__=='__main__':
 import sys,time
 d=int(sys.argv[1]); st=time.monotonic()
 for h in range(4):print(d,0,h,test(d,0,h),round(time.monotonic()-st,2),flush=True)
