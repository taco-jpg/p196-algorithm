from itertools import product
from functools import lru_cache
from collections import Counter
# Inverse F edge: outside l,o; target q; result inward l,h,source q.
@lru_cache(None)
def f(l,o,q):
 return tuple((lo,h,s) for s,h in product(range(19),range(2)) for lo,d in [divmod(s+l,10)] for ho,e in [divmod(s+h,10)] if ho==o and d+e==q)
@lru_cache(None)
def g(l,o,prev,q):
 return tuple((lo,h,e,s) for s,h in product(range(19),range(2)) for lo,d in [divmod(s+l,10)] for ho,e in [divmod(s+h,10)] if ho==o and d+prev==q)
@lru_cache(None)
def edge(state,q,has_g,first):
 if has_g and len(state)==1:
  return tuple(((l,h,e),) for l,h,e,s in g(*state[0],q) if not first or s>0)
 if not state:return ((),)
 return tuple(((l,h),)+tail for l,h,s in f(*state[0],q) if not first or s>0 for tail in edge(state[1:],s,has_g,first))
def advance(st,q,has_g,first=False):return frozenset(t for s in st for t in edge(s,q,has_g,first))
def accept(s,c,has_g):
 for l,h in (s[:-1] if has_g else s):
  n=c+10*h-l
  if n%2 or not 0<=n<=18:return False
  c=n//2
 if has_g:
  l,h,e=s[-1];return l==h and c==e
 return True
def check(a,b,p,d,has_g):
 st=frozenset([((0,0),)*d+(((0,1,1),) if has_g else ())]); st=advance(st,a,has_g,True);st=advance(st,b,has_g)
 seen={}; i=0; hits=[]; mx=len(st)
 while (st,i%2) not in seen:
  seen[(st,i%2)]=i; y=p if i%2==0 else 9-p;st=advance(st,y,has_g);i+=1;mx=max(mx,len(st))
  if y%2 and any(accept(s,(9-y)//2,has_g) for s in st):hits.append(i)
 return hits,i,mx,seen[(st,i%2)]
if __name__=='__main__':
 caps=[(a,b,p) for a in range(11,19) for b in range(10,18) if a+b>=28 for p in range(18-b)]
 print(len(caps)); ct=Counter(); hits=[];maxst=0;maxi=0
 for a,b,p in caps:
  for d in range(5):
   h,i,m,j=check(a,b,p,d,True);ct[d]+=bool(h);maxst=max(maxst,m);maxi=max(maxi,i)
   if h:hits.append((a,b,p,d,h,j,i))
 print('g hits',ct,'maxi',maxi,'maxst',maxst);print(hits)
 assert len(caps)==120
 assert hits==[(17,13,2,2,[2],8,10),(17,13,2,4,[2],7,9),(18,11,0,2,[4],18,20),(18,11,0,3,[4],22,24),(18,15,0,2,[8],22,24)]
 assert all(max(h)<j for a,b,p,d,h,j,i in hits)
 def folded(n):
  s=str(n); return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),int(s[len(s)//2]) if len(s)%2 else None
 def step(n):return n+int(str(n)[::-1])
 witnesses=[(17,13,2,2,2,99195044),(17,13,2,4,2,91060001),(18,11,0,2,4,996997045084),(18,11,0,3,4,949278000302),(18,15,0,2,8,99969865497000030594)]
 for a,b,p,d,r,n in witnesses:
  v=tuple(p if i%2==0 else 9-p for i in range(r)); assert str(n)!=str(n)[::-1]
  for t in range(d+1):
   m=step(n); assert len(str(m))-len(str(n))==int(t==0); assert str(m)!=str(m)[::-1]; n=m
  assert folded(n)==((a,b)+v,(9-v[-1])//2)
 print('five literal exception witnesses pass')
 import random
 rng=random.Random(20270102); checks=0
 for a,b,p in caps:
  for r in [i for i in range(1,36) if i%2==p%2]:
   v=tuple(p if i%2==0 else 9-p for i in range(r)); q=(a,b)+v;c=(9-v[-1])//2
   left=[rng.randint(max(0,x-9),min(9,x)) for x in q];right=[x-y for x,y in zip(q,left)]
   n=int(''.join(map(str,left+[c]+right[::-1])));m=step(n);s=str(m)
   assert len(s)==len(str(n))+1
   assert (int(s[0]),int(s[-1]),int(s[1]),int(s[-2]))==(1,a-10,a-9,b-9)
   A=a-9;B=a+b-18;C=p+b-9
   assert folded(m)==((A,B,C)+(9,)*r,None)
   assert int(s[0])<int(s[-1]) or abs(int(s[1])-int(s[-2])) in range(2,9)
   checks+=1
 print('literal birth / no-flat-alias exterior controls:',checks)
