from random import Random
from collections import Counter
from itertools import product
rng=Random(20270101)
def fold(n):
 s=list(map(int,str(n)));m=len(s)//2
 return tuple(s[i]+s[-1-i] for i in range(m)),s[m] if len(s)%2 else -1

def lift(W,c):
 # realize any folded word by exact positive integer
 hi=[min(x,9) for x in W];lo=[x-y for x,y in zip(W,hi)]
 return int(''.join(map(str,hi+([c] if c>=0 else [])+lo[::-1])))

def walk(W,c):
 raw=list(W)+([2*c] if c>=0 else [])+list(W[::-1]);p=[];car=[0]
 for x in raw:
  carry,d=divmod(x+car[-1],10);car.append(carry);p.append(d)
 g=car[-1];l=0;h=g;delay=1 if g else 0;out=[]
 for i,x in enumerate(W):
  H=car[len(raw)-i-1];assert h==(x+H)//10
  low=(x+l)%10;high=(x+H)%10
  out.append(low+(delay if g else high));l=(x+l)//10;h=H;delay=high if g else 0
 if c<0:
  assert l==h;C=delay if g else -1
 else:
  assert (2*c+l)//10==h
  if g:out.append((2*c+l)%10+delay);C=-1
  else:C=(2*c+l)%10
 safe=any(x not in (0,11) for x in raw) if g else any(x>=10 for x in raw)
 return tuple(out),C,safe,g

def sig(W):
 A=tuple(dict.fromkeys(W));return A,A.index(W[-1]),sum(1<<(i*3+j) for i,j in set((A.index(a),A.index(b)) for a,b in zip(W,W[1:])))
count=Counter()
for k in (1,2,3):
 for _ in range(20000):
  A=rng.sample(range(19),k)
  if not any(A):continue
  W=(rng.choice([x for x in A if x]),)+tuple(rng.choice(A) for _ in range(rng.randrange(1,70)))
  c=rng.randrange(-1,10);n=lift(W,c);assert fold(n)==(W,c)
  z=n+int(str(n)[::-1]);w,C,s,g=walk(W,c);assert (w,C)==fold(z);assert s==(str(z)!=str(z)[::-1]);assert g==len(str(z))-len(str(n));count[k]+=1
print('integer arithmetic audits',dict(count),'total',sum(count.values()))
# Independent exact three-column exterior contradiction for the two remaining cycles.
# Enumerate the unknown inward carry of the three high columns. The prefix states
# of the first G and subsequent F are necessary for every actual width >=6.
def prefix(W,g,t):
 p=[];l=0
 for x in W:l,d=divmod(x+l,10);p.append(d)
 H=[];h=t
 for x in W[::-1]:h,d=divmod(x+h,10);H.append(d)
 if h!=g:return None
 H=H[::-1]
 if g:H=[1]+H[:-1]
 return tuple(a+b for a,b in zip(p,H))
A=(17,3,14);B=(8,11,16);allowed={(0,0),(0,1),(1,0),(1,2),(2,1)}
def valid_prefix(W,A):
 if any(x not in A for x in W):return False
 seen=tuple(dict.fromkeys(W));return seen==A[:len(seen)] and all((A.index(a),A.index(b)) in allowed for a,b in zip(W,W[1:]))
N=0;validG=0;validGF=0
for W in product(A,repeat=3):
 if not valid_prefix(W,A):continue
 for t in (0,1):
  X=prefix(W,1,t);N+=1
  if X is None or not valid_prefix(X,B):continue
  validG+=1
  for u in (0,1):
   Y=prefix(X,0,u)
   if Y is not None and valid_prefix(Y,A):validGF+=1
print('three-column prefix checks',N,'G survivors',validG,'GF survivors',validGF);assert validGF==0
