"""Exact moving anti-reflection suffix criterion and direct decimal regression.
No generic cap enumeration; no Lean or all-time seed claim.
"""
from random import Random

def step(q,c):
 l=0;A=[];L=[0]
 for x in q:l,a=divmod(x+l,10);A.append(a);L.append(l)
 if c is None:h=l;C=None
 else:h,C=divmod(c+l,10)
 H=h;B=[]
 for x in q[::-1]:h,b=divmod(x+h,10);B.append(b)
 B.reverse()
 if not h:return [a+b for a,b in zip(A,B)],None if C is None else 2*C,0,(L,H,A,B,C)
 t=[a+b for a,b in zip(A,[1]+B[:-1])]
 if C is None:return t,2*B[-1],1,(L,H,A,B,C)
 return t+[C+B[-1]],None,1,(L,H,A,B,C)

def anti(u):return all(x+y==18 for x,y in zip(u,u[::-1]))

def criterion(q,c,k):
 v,cc,g,(L,h,A,B,D)=step(q,c);u=q[k:];l=L[k];e=h-(1-l);z=next((i for i,x in enumerate(u[::-1]) if x!=9),None)
 if z is None:return None
 if not g:pred=e==0;kk=k
 elif c is None:pred=e==0 or z==0;kk=k+1
 else:
  prev=B[k-1] if k else 1
  pred=(e==0 or z==0) and prev+D+e==9;kk=k
 assert pred==anti(v[kk:]),(q,c,k,e,z,g,pred,v[kk:])
 return pred,v,cc,kk,g

def literal(q,c):
 hi=[min(x,9) for x in q];lo=[x-y for x,y in zip(q,hi)]
 return int(''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1])))

def fold(n):
 d=list(map(int,str(n)));m=len(d)//2
 return [d[i]+d[-i-1] for i in range(m)],2*d[m] if len(d)%2 else None

def checked(q,c,k,n):
 assert fold(n)==(q,c) and anti(q[k:])
 r=criterion(q,c,k)
 if r is None:return None
 pred,v,cc,kk,g=r
 n1=n+int(str(n)[::-1]);assert fold(n1)==(v,cc)
 assert len(str(n1))-len(str(n))==g
 assert str(n1)!=str(n1)[::-1]
 return pred,v,cc,kk,g,n1

if __name__=='__main__':
 rng=Random(1776);cases={};checks=0
 for i in range(50000):
  p=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(rng.randrange(6))]
  a=[rng.randrange(19) for _ in range(1+rng.randrange(14))];u=a+([9] if rng.randrange(2) else [])+[18-x for x in a[::-1]]
  if all(x==9 for x in u):continue
  q=p+u;c=None if rng.randrange(2) else 2*rng.randrange(10);k=len(p)
  r=checked(q,c,k,literal(q,c));assert r is not None
  pred,v,cc,kk,g,n1=r;cases[(g,c is None,pred)]=cases.get((g,c is None,pred),0)+1;checks+=1
 print('arbitrary one-step literal checks',checks,sorted(cases.items()))
 assert checks==49798
 rng=Random(901);hist={};best=0;checks=0;passed=0
 for i in range(50000):
  p=[17,5,0];a=[rng.randrange(19) for _ in range(3+rng.randrange(12))];u=a+[18-x for x in a[::-1]];q=p+u;c=None;k=len(p);t=0;calendar=[];n=literal(q,c)
  while t<40:
   r=checked(q,c,k,n)
   if r is None:break
   checks+=1
   if not r[0]:break
   _,q,c,k,g,n=r;t+=1;calendar.append(g);passed+=1
  hist[t]=hist.get(t,0)+1
  if t>best:best=t;print('best',best,p,a,calendar,flush=True)
 print('genealogy one-step checks',checks,'accepted clocks',passed,'histogram',sorted(hist.items()))
 assert (checks,passed,best)==(131804,81877,22)
 q=[17,5,0,0,10,0,3,4,14,15,18,8,18];c=None;k=3;n=literal(q,c)
 assert n==95009034999899096500010008
 for t in range(23):
  r=checked(q,c,k,n);assert r is not None
  pred,v,cc,kk,g,n1=r
  assert pred==(t<22) and g==1-t%2
  if pred:q,c,k,n=v,cc,kk,n1
 print('MOVING_ANTI_SUFFIX_PASS; exact first 22 preservation clocks; fails clock 23')
