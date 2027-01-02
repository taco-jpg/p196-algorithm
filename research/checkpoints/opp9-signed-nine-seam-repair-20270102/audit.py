"""Exact physical two-growth signed-nine seam compensation; not an all-time proof."""
from random import Random

def step(q,c):
 l=0;A=[]
 for x in q:l,a=divmod(x+l,10);A.append(a)
 if c is None:h=l;D=None
 else:h,D=divmod(c+l,10)
 B=[]
 for x in q[::-1]:h,b=divmod(x+h,10);B.append(b)
 B.reverse();g=h
 if not g:return [a+b for a,b in zip(A,B)],None if D is None else 2*D,0
 v=[a+b for a,b in zip(A,[1]+B[:-1])]
 if D is None:return v,2*B[-1],1
 return v+[D+B[-1]],None,1

def anti(u):return all(a+b==18 for a,b in zip(u,u[::-1]))
def literal(q,c):
 a=[min(x,9) for x in q];b=[x-y for x,y in zip(q,a)]
 return int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])))
def fold(n):
 s=str(n);m=len(s)//2
 return [int(s[i])+int(s[-1-i]) for i in range(m)],2*int(s[m]) if len(s)%2 else None

rng=Random(1202);counts={-9:0,9:0};longest={-9:0,9:0};returns={-9:0,9:0}
for i in range(12000):
 for sign in [-9,9]:
  a=rng.randrange(11,19) if sign<0 else rng.randrange(8)
  W0=[rng.randrange(19) for _ in range(rng.randrange(14))]
  W=W0+([9] if rng.randrange(2) else [])+[18-x for x in W0[::-1]]
  P,c,b=([9,9],10,8) if sign<0 else ([9,18,9],8,10)
  U=[a,b]+W+[18-b,18-a];q=P+U;k=len(P);n=literal(q,c)
  v,cc,g=step(q,c);n1=n+int(str(n)[::-1])
  assert g==1 and cc is None and fold(n1)==(v,cc)
  V=v[k:]
  assert V[0]+V[-1]-18==sign and anti(V[1:-1])
  assert 9 not in (V[0],V[-1],V[1],V[-2]) and len(V)==len(U)+1
  z,cz,g=step(v,cc);n2=n1+int(str(n1)[::-1])
  assert g==1 and cz is not None and fold(n2)==(z,cz)
  assert anti(z[k+1:]) and z[k+1]==(2*a-20 if sign<0 else 2*a+2)
  assert len(z[k+1:])==len(U)
  assert all(str(x)!=str(x)[::-1] for x in (n,n1,n2));counts[sign]+=1
  if i==0:print('example',sign,n,n1,n2,q,c,v,z,cz)
  q,c,k=z,cz,k+1;t=2;renew=0
  while t<100:
   v,cc,g=step(q,c);kk=k+int(g and c is None)
   if anti(v[kk:]) and any(x!=9 for x in v[kk:]):
    q,c,k=v,cc,kk;t+=1;continue
   if g and c is not None and cc is None:
    V=v[k:];d=V[0]+V[-1]-18
    if abs(d)==9 and anti(V[1:-1]) and 9 not in (V[0],V[-1],V[1],V[-2]):
     z,cz,g2=step(v,cc)
     if g2 and anti(z[k+1:]) and any(x!=9 for x in z[k+1:]):
      q,c,k=z,cz,k+1;t+=2;renew+=1;continue
   break
  longest[sign]=max(longest[sign],t);returns[sign]+=bool(renew)
print('counts',counts,'longest',longest,'additional returns',returns)
assert counts=={-9:12000,9:12000} and longest=={-9:5,9:15} and returns=={-9:0,9:0}
