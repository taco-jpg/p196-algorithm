"""Exact local-language obstruction and alternative recurrent bulk; no all-time seed."""
from itertools import product
from collections import defaultdict
from functools import lru_cache
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
S=list(product(range(2),repeat=2)); Sg=list(product(range(19),range(2),range(2)))
F=defaultdict(list); G=defaultdict(list)
for q,a,b in product(range(19),range(2),range(2)):
 u=int(q+a>=10);v=int(q+b>=10)
 z=2*q+a+b-10*(u+v)
 if 0<=z<=18:F[(a,v),q].append(((u,b),z))
for s,t in product(Sg,repeat=2):
 q,u,v=s;r,U,V=t
 if U!=int(r+u>=10) or v!=int(q+V>=10):continue
 x=r-10*U+V+q-10*v+u
 if 0<=x<=18:G[s].append((t,x))
@lru_cache(None)
def tail(st,x):
 if not st:return [((),x)]
 return [((s,)+ss,z) for s,y in F[st[0],x] for ss,z in tail(st[1:],y)]
def counts(j,p,limit):
 st={(s,)+v for s in Sg for v in product(S,repeat=j)}; ns=[]
 for n in range(limit):
  k=p[n%4]
  st={(t,)+ss for s,*v in st for t,x in G[s] for ss,z in tail(tuple(v),x) if z in k}
  ns.append(len(st))
  if not st:break
 return ns
for j,want in enumerate((7,15,23,23,23)):
 ns=counts(j,((12,),(9,),(0,),(7,16)),want)
 assert len(ns)==want and ns[-1]==0 and all(ns[:-1])
 print('original',j,ns)
for j,want in enumerate((9,10,13,14),1):
 ns=counts(j,((10,),(2,),(10,),(7,)),want)
 assert len(ns)==want and ns[-1]==0 and all(ns[:-1])
 print('same-next longer alias',j,ns)

def word(n):
 ds=list(map(int,str(n)[::-1]));return [a+b for a,b in zip(ds,ds[::-1])]
def realize(q):
 W=len(q);assert W%2==1 and q==q[::-1] and q[W//2]%2==0
 ds=[0]*W
 for i in range(W//2):ds[i]=max(0,q[i]-9);ds[-1-i]=min(9,q[i])
 ds[W//2]=q[W//2]//2
 n=int(''.join(map(str,ds[::-1])));assert word(n)==q
 return n
# New recurrent period-four tile, actual true center verified; finite exterior demonstration only.
rows=[(6,9,12,9),(16,16,2,2),(13,13,5,5),(7,7,11,11),(15,15,3,3),(9,12,9,6)]
cal=(1,0,0,0,1)*2
for m in (30,31,40,70,200):
 W=4*m+1; guard=32
 q=[rows[0][i%4] if guard<=i<W-guard else 0 for i in range(W)]
 q[0]=q[-1]=10;q[1]=q[-2]=3
 n=realize(q);start=W
 for t in range(11):
  q=word(n);assert n!=int(str(n)[::-1]);assert len(q)==start+sum(cal[:t])
  k,h=divmod(t,5); r=rows[h]
  for i in range(guard+t,start-guard-t):assert q[i]==r[(i+k)%4],(t,i,q[i],r[(i+k)%4])
  if t<10:
   nn=n+int(str(n)[::-1]); assert len(str(nn))-len(str(n))==cal[t];n=nn
 assert q[:2]==[10,7]
 nn=n+int(str(n)[::-1]);assert len(str(nn))==len(q)+1
 print('actual 2 macro replay with center',m,'width',len(q),'cap',q[:8])
