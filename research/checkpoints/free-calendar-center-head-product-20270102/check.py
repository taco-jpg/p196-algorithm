from random import Random
from itertools import product
R=Random(196)
def norm(q,c):
 d=[]
 for a in q:
  c,x=divmod(a+c,10);d.append(x)
 return d,c
def val(q):return sum(x*10**i for i,x in enumerate(q))
def rev(n):return int(str(n)[::-1])
def fold(d):return [a+b for a,b in zip(d,d[::-1])]
checks=0; outcomes=[0,0]; center_checks=0; rejected=0
for _ in range(60000):
 w=R.randrange(0,5);p=R.randrange(2)
 if not (w or p):continue
 h=[R.randrange(19) for _ in range(w)];C=h+([2*R.randrange(10)] if p else [])+h[::-1]
 if C[0]==9:continue
 b=int(C[0]<9);D,c=norm(C,b);assert c==1-b
 for g in (0,1):
  d=D+([9*b] if g else []);v=val(C)+b-c*10**len(C)+g*9*b*10**len(C)
  assert v==val(d); f=fold(d);assert val(f)==v+val(d[::-1]);center_checks+=1
 H=[R.randrange(1,19)]+[R.randrange(19) for _ in range(R.randrange(1,13))]
 A,l=norm(H,0)
 if l!=b:continue
 E,g=norm(H[::-1],1-b);B=E[::-1]
 H2=[a+(B[i] if not g else B[i-1] if i else 1) for i,a in enumerate(A)]
 if g:H2.append(9*(1-b)+B[-1])
 Z=fold(D+([9*b] if g else []));r=0
 while len(Z)>=2 and Z[0]==9:Z=Z[1:-1];r+=1
 for k in (2,3,9):
  Q=H+[9]*k+C+[9]*k+H[::-1];n=val(Q);assert n>0
  Q2=H2+[9]*(k-g+r)+Z+[9]*(k-g+r)+H2[::-1]
  assert n+rev(n)==val(Q2)
  assert n!=rev(n)
  assert len(str(n))==len(Q)+g
  checks+=1;outcomes[g]+=1
print('center controls',center_checks,'physical checks',checks,'flat/growth',outcomes)
