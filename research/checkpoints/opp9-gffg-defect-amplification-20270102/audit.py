"""Exact GFFG signed-defect return; finite regression, not all-time."""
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

def audit(W):
 assert anti(W)
 q=[12,12,10,18,12,10,18,18,10]+W+[8,0,0];c=6;k=6;n=literal(q,c);w=len(q)-k
 prefixes=[[12,12,10,18,12,10],[3,6,4,10,12,4],[6,12,9,1,5,10],[13,4,9,3,11,0],[4,8,13,12,5,2,4]]
 for t in range(5):
  U=q[k:];assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
  assert q[:k]==prefixes[t]
  assert U[0]+U[-1]-18==[0,-2,-5,-9,0][t] and anti(U[1:-1])
  assert len(U)==w+[0,1,1,1,0][t]
  assert c==[6,None,None,None,10][t]
  if t==4:assert U[0]==11 and U[-1]==7;return
  v,cc,g=step(q,c);assert g==[1,0,0,1][t]
  k+=int(g and c is None);q,c=v,cc;n+=int(str(n)[::-1])

def connected():
 q=[9,18,9,7,10,18,0,18,11,7,18,12,17,9,9,9,1,6,0,11,7,0,18,0,8,11];c=8;k=3
 n=literal(q,c)
 assert n==99979909979999991609709089420090020000008390290910090
 for t in range(28):
  U=q[k:];d=U[0]+U[-1]-18
  assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
  if t in (0,2,*range(3,16),19,20):assert anti(U)
  if t in (1,16,17,18,21):
   assert anti(U[1:-1]) and d=={1:9,16:-2,17:-5,18:-9,21:-1}[t]
  if t==15:
   assert q[:k]==[12,12,10,18,12,10] and U[:3]==[18,18,10] and U[-3:]==[8,0,0] and c==6
  if t==22:assert not anti(U[1:-1])
  if t==27:break
  v,cc,g=step(q,c);k+=int(g and c is None);q,c=v,cc;n+=int(str(n)[::-1])

if __name__=='__main__':
 from itertools import product
 count=0
 for m in range(4):
  for X in product(range(19),repeat=m):
   for mid in ([],[9]):audit(list(X)+mid+[18-x for x in X[::-1]]);count+=1
 rng=Random(20270102)
 for _ in range(20000):
  X=[rng.randrange(19) for _ in range(rng.randrange(4,60))];audit(X+([9] if rng.randrange(2) else [])+[18-x for x in X[::-1]]);count+=1
 connected()
 print('PASS',count,4*count,5*count)
 print('empty-W seed',literal([12,12,10,18,12,10,18,18,10,8,0,0],6))
