from itertools import product
from functools import lru_cache
from collections import deque
@lru_cache(None)
def g(s,q):
 l,h,z=s
 return tuple((z+(q+h)%10,(a,(q+h)//10,(q+a)%10)) for a in (0,1) if (q+a)//10==l)
@lru_cache(None)
def f(s,q):
 l,h=s
 return tuple(((q+a)%10+(q+h)%10,(a,(q+h)//10)) for a in (0,1) if (q+a)//10==l)
@lru_cache(None)
def passflat(ss,q):
 if not ss:return ((q,()),)
 return tuple((w,(t,)+ts) for v,t in f(ss[0],q) for w,ts in passflat(ss[1:],v))
GS=((0,1,8),(1,1,9))
def edges(s,mode):
 first,fl,last=s
 for q in range(19):
  for v,a in (g(first,q) if mode=='G' else f(first,q)):
   for w,b in passflat(fl,v):
    for y,c in g(last,w):
     if y==9:yield (a,b,c), (q,v,w)
def starts(mode,j):
 if mode=='G':return [(a,((1,1),)*j,c) for a,c in product(GS,repeat=2)]
 return [((0,1),b,c2) for c in GS for w,b in passflat(((1,1),)*j,17) for y,c2 in g(c,w) if y==9]
def graph(mode,j):
 S=starts(mode,j); seen=set(S); Q=deque(S); adj={}
 while Q:
  s=Q.popleft(); es=list(edges(s,mode)); adj[s]=es
  for t,_ in es:
   if t not in seen:seen.add(t);Q.append(t)
 active=set()
 @lru_cache(None)
 def depth(s):
  if s in active:raise ValueError('cycle')
  active.add(s);v=max((1+depth(t) for t,_ in adj[s]),default=0);active.remove(s);return v
 try:d=max((depth(s) for s in S),default=-1)
 except ValueError:d='cycle'
 print(mode,j,'starts',len(S),'states',len(seen),'depth',d)
 return S,adj,d
if __name__=='__main__':
 for mode in ['G','B']:
  for j in range(5):graph(mode,j)

def all_edges(s,mode):
 first,fl,last=s
 for q in range(19):
  for v,a in (g(first,q) if mode=='G' else f(first,q)):
   for w,b in passflat(fl,v):
    for y,c in g(last,w):yield y,(a,b,c),q

def tail(s,mode,i,j):
 if mode=='G':
  for y,t,q in all_edges(s,mode):
   if y!=j or q==0:continue
   a,fl,c=t
   if a[:2]!=(0,1):continue
   for w,b in passflat(fl,1+a[2]):
    if any(z!=(0,0) for z in b):continue
    for y,c2 in g(c,w):
     if y==i+j+1 and c2==(0,1,i):return True
 else:
  for y,t,q in all_edges(s,mode):
   if y!=j:continue
   for y2,t2,q2 in all_edges(t,mode):
    if y2!=i+j+1 or q2==0:continue
    a,b,c=t2
    if a==(0,0) and all(z==(0,0) for z in b) and c==(0,1,i):return True
 return False

def reach(mode,j):
 S=starts(mode,j);seen=set();Q=deque()
 for s in S:
  for y,t,q in all_edges(s,mode):
   if y==9 and q!=18:seen.add(t);Q.append(t)
 while Q:
  s=Q.popleft()
  for t,_ in edges(s,mode):
   if t not in seen:seen.add(t);Q.append(t)
 caps=[(i,k) for i in range(1,8) for k in range(9) if i+k>=9]
 res={ij:sum(tail(s,mode,*ij) for s in seen) for ij in caps}
 print('tail',mode,j,len(seen),{k:v for k,v in res.items() if v})
 return seen
if __name__=='__main__':
 reach('G',1);reach('B',3)

def longcaps(mode,j):
 S=starts(mode,j);first={(t,1) for s in S for y,t,q in all_edges(s,mode) if y==9 and q!=18};seen=set(first);Q=deque(first);adj={}
 while Q:
  s,p=Q.popleft();es={(t,1-p) for t,_ in edges(s,mode)};adj[s,p]=es
  for t in es:
   if t not in seen:seen.add(t);Q.append(t)
 indeg=dict.fromkeys(seen,0)
 for es in adj.values():
  for t in es:indeg[t]+=1
 Q=deque(s for s in seen if indeg[s]==0); removed=set()
 while Q:
  s=Q.popleft();removed.add(s)
  for t in adj[s]:
   indeg[t]-=1
   if indeg[t]==0:Q.append(t)
 long=seen-removed
 caps=[(i,k) for i in range(1,8) for k in range(9) if i+k>=9]
 parity=1 if mode=='G' else 0
 res={ij:sum(tail(s,mode,*ij) for s,p in long if p==parity) for ij in caps}
 print('arbitrary odd r',mode,j,'states',len(seen),'long',len(long),{k:v for k,v in res.items() if v})
 return {k for k,v in res.items() if v}
if __name__=='__main__':
 a=longcaps('G',1);b=longcaps('B',3);print('union',len(a|b),sorted(a|b))

def tailword(s,mode,i,j):
 if mode=='G':
  for y,t,q in all_edges(s,mode):
   if y!=j or q==0:continue
   a,fl,c=t
   if a[:2]!=(0,1):continue
   for w,b in passflat(fl,1+a[2]):
    if any(z!=(0,0) for z in b):continue
    for y,c2 in g(c,w):
     if y==i+j+1 and c2==(0,1,i):return (q,)
 else:
  for y,t,q in all_edges(s,mode):
   if y!=j:continue
   for y2,t2,q2 in all_edges(t,mode):
    if y2!=i+j+1 or q2==0:continue
    a,b,c=t2
    if a==(0,0) and all(z==(0,0) for z in b) and c==(0,1,i):return (q,q2)
 return None

def stock(n):
 d=str(n);k=len(d)//2
 if len(d)%2 and d[k]!='9':return 0
 s=len(d)%2
 for h in range(k):
  if d[k-1-h]!='9' or d[k+(len(d)%2)+h]!='9':break
  s+=2
 return s

def literal(qs,mode,j,i,k,r):
 q=list(reversed(qs));s=2 if mode=='G' else 3
 n=int(''.join(str(min(v,9)) for v in q)+'9'*s+''.join(str(v-min(v,9)) for v in reversed(q)))
 assert stock(n)==s
 initial=n;hist=[]
 for clock in range(j+3):
  m=n+int(str(n)[::-1]);hist.append(('G' if len(str(m))>len(str(n)) else 'F',stock(m)));assert str(m)!=str(m)[::-1];n=m
 assert hist==[(('G' if mode=='G' else 'F'),1)]+[('F',1)]*j+[('G',0),('F',2*r)],hist
 k0=i+k-9
 assert str(n)==f'{i+2}{k0}{k}'+'9'*(2*r)+f'{k+1}{k0}{i+1}'
 return initial

def witnesses(mode,j,targets):
 S=starts(mode,j);d={t:(q,) for s in S for y,t,q in all_edges(s,mode) if y==9 and q!=18};found={}
 for length in range(1,102):
  r=length+(mode=='B')
  if r>=15 and r%2:
   for cap in sorted(targets-found.keys()):
    for s,path in d.items():
     tw=tailword(s,mode,*cap)
     if tw is not None:
      seed=literal(path+tw,mode,j,*cap,r);found[cap]=(r,seed);break
  if targets<=found.keys():break
  d={t:path+(q[0],) for s,path in d.items() for t,q in edges(s,mode)}
 assert targets<=found.keys(),(targets,found)
 print('literal target witnesses',mode,j,len(found),{c:r for c,(r,_) in found.items()})
 return found
if __name__=='__main__':
 witnesses('G',1,a);witnesses('B',3,b)
