"""Exact multi-layer defect repair, original decimal operation; not all-time."""
from itertools import product
from random import Random

def fold(n):
 s=list(map(int,str(n))); m=len(s)//2
 return [s[i]+s[-1-i] for i in range(m)], 2*s[m] if len(s)%2 else None

def literal(q,c=None):
 a=[min(x,9) for x in q];b=[x-y for x,y in zip(q,a)]
 return int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])))

def step(q,c):
 l=0;A=[];L=[0]
 for x in q:l,a=divmod(x+l,10);A.append(a);L.append(l)
 if c is None:h=l;D=None
 else:h,D=divmod(c+l,10)
 B=[];H=[h]
 for x in q[::-1]:h,b=divmod(x+h,10);B.append(b);H.append(h)
 B.reverse();H.reverse();g=h
 if not g:v=[a+b for a,b in zip(A,B)];cc=None if D is None else 2*D
 else:
  v=[a+b for a,b in zip(A,[1]+B[:-1])]
  if D is None:cc=2*B[-1]
  else:v+=[D+B[-1]];cc=None
 return v,cc,g,L,H,A,B,D

def anti(u):return all(a+b==18 for a,b in zip(u,u[::-1]))
def defects(u):return [a+b-18 for a,b in zip(u,u[::-1])][:(len(u)+1)//2]

def audit(W):
 assert anti(W)
 q=[6,6,7,2]+W+[16,16,7];c=None;n=literal(q);k=1
 assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
 assert defects(q[k:])==[-5,5]+[0]*((len(W)+3)//2)
 v,cc,g,*_=step(q,c);n+=int(str(n)[::-1]);assert g==0 and cc is None and fold(n)==(v,cc) and str(n)!=str(n)[::-1]
 assert v[:3]==[12,12,14] and v[-2:]==[13,15]
 assert defects(v[k:])==[9,9]+[0]*((len(W)+3)//2)
 assert v[3] in (4,5) and v[-3]==18-v[3]
 q,c=v,cc;v,cc,g,*_=step(q,c);n+=int(str(n)[::-1]);assert g==1 and cc==12 and fold(n)==(v,cc) and str(n)!=str(n)[::-1]
 assert v[:2]==[3,6] and v[2]==8 and v[-1]==10 and anti(v[2:])
 return n

def layer_audit(rng):
 # arbitrary strict defect layers; first inner anti pair strict.
 m=rng.randrange(1,40); pairs=[]
 for _ in range(m):
  a,b=rng.choice([(a,b) for a in range(19) if a!=9 for b in range(19) if b!=9]);pairs.append((a,b))
 X=[rng.randrange(19) for _ in range(rng.randrange(20))];W=X+([9] if rng.randrange(2) else [])+[18-x for x in X[::-1]]
 z=rng.choice([x for x in range(19) if x!=9]);q=[12]+[a for a,b in pairs]+[z]+W+[18-z]+[b for a,b in pairs[::-1]];u=q[1:]
 v,c,g,*_=step(q,None);assert g==1
 H=[a+b-18-9*(int(a>=10)+int(b>=10)-1) for a,b in pairs]+[0]
 d=defects(v[2:]);assert d[:m]==[a+b for a,b in zip(H,H[1:])] and all(x==0 for x in d[m:])
 assert anti(v[2:])==all(x==0 for x in H)
 n=literal(q);n+=int(str(n)[::-1]);assert fold(n)==(v,c) and str(n)!=str(n)[::-1]

if __name__=='__main__':
 count=0
 for m in range(4):
  for X in product(range(19),repeat=m):
   for mid in ([],[9]):audit(list(X)+mid+[18-x for x in X[::-1]]);count+=1
 rng=Random(20270102)
 for _ in range(10000):
  X=[rng.randrange(19) for _ in range(rng.randrange(4,50))];audit(X+([9] if rng.randrange(2) else [])+[18-x for x in X[::-1]]);count+=1
 for _ in range(3000):layer_audit(rng)
 print('PASS families',count,'family steps',2*count,'family safe rows',3*count,'arbitrary layered checks',3000)
 q=[6,6,7,2,16,16,7];n=literal(q);print('literal seed',n);print('first two outputs', n+int(str(n)[::-1]),audit([]))
