from functools import lru_cache
from random import Random
P=(15,18,9,4,14,17,16,9,15,15,10,9,17,11)
B=(16,10,18,17,12,12,18,11,11,9,17,11)
S=(16,10,18,17,7)
WIDTHS=(1,0,1,0,0,1,0)
CUT=((0,0),(1,0,6),(1,0),(0,1),(0,1,1),(1,0),(1,1,2)) # latest to earliest

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def row(n):
 a=str(n); h=len(a)//2
 return tuple(int(a[i])+int(a[-i-1]) for i in range(h)),int(a[h]) if len(a)%2 else None

def realize(q,c,rng=None):
 left=[];right=[]
 for i,s in enumerate(q):
  lo=max(0,s-9,int(i==0));hi=min(9,s)
  x=hi if rng is None else rng.randint(lo,hi)
  left.append(str(x));right.append(str(s-x))
 return int(''.join(left)+('' if c is None else str(c))+''.join(right[::-1]))

def trace(n):
 q,c=row(n); raw=q+(() if c is None else (2*c,))+q[::-1]
 carries=[0]; digits=[]
 for s in raw:
  co,d=divmod(s+carries[-1],10);carries.append(co);digits.append(d)
 out=digits+([1] if carries[-1] else [])
 assert int(''.join(map(str,out[::-1])))==step(n)
 return raw,carries,digits

def cut(n,i):
 raw,c,d=trace(n); L=len(raw)
 assert 0<i<len(row(n)[0])
 return (c[i],c[L-i],d[L-i]) if c[-1] else (c[i],c[L-i])

def history(n):
 H=[n]
 for _ in WIDTHS:H.append(step(H[-1]))
 return H

# Finite exact block certificate. Repeated cuts justify arbitrary pumping.
H0=history(realize(P+S,9));H1=history(realize(P+B+S,9))
assert tuple(cut(n,14) for n in H1[:-1][::-1])==CUT
assert tuple(cut(n,26) for n in H1[:-1][::-1])==CUT
assert tuple(cut(n,14) for n in H0[:-1][::-1])==CUT
R=[]
for n,m in zip(H0,H1):
 q,c=row(n);v,d=row(m)
 assert q[:14]==v[:14] and q[14:]==v[26:] and c==d
 R.append((q[:14],v[14:26],q[14:],c))
assert all(any(s%2 for s in pre) for pre,_,_,_ in R)
assert R[6]==((8,10,4)+(9,)*11,(9,)*12,(9,)*7,None)
assert R[7]==((17,0,9)+(18,)*11,(18,)*12,(18,)*7,None)

# Independent original integer checks, including independently selected splits.
rng=Random(196);controls=0
for k in range(81):
 r=18+12*k
 old=realize((17,11)+(2,7)*(r//2),1)
 old1=step(old);old2=step(old1)
 for j in range(4):
  H=history(realize(P+B*k+S,9,None if j==0 else rng))
  assert tuple(len(str(b))-len(str(a)) for a,b in zip(H,H[1:]))==WIDTHS
  assert all(n!=rev(n) for n in H)
  assert all(row(n)==(pre+block*k+suf,c) for n,(pre,block,suf,c) in zip(H,R))
  assert H[6]!=old1 and H[7]==old2
  assert row(H[6])==row(old1)
  controls+=1

# Exact cap obstruction to late entry into the explicit new source.
# Inverse F and G equations: s+l=10u+D, s+h=10o+E.
# F q=D+E; G q=D+e and next pending e=E.
@lru_cache(None)
def inv(q,st,head):
 l,o=st[:2];ans=[]
 for s in range(int(head),19):
  u,D=divmod(s+l,10)
  for h in (0,1):
   oo,E=divmod(s+h,10)
   if oo==o and q==D+(E if len(st)==2 else st[2]):
    ans.append((s,(u,h) if len(st)==2 else (u,h,E)))
 return tuple(ans)
@lru_cache(None)
def composite(q,states,head):
 if not states:return ((),)
 return tuple((n,)+tail for s,n in inv(q,states[0],head) for tail in composite(s,states[1:],head))
capcounts=[]
for d in range(5):
 Q={((0,0),)*d+((0,1,1),)};counts=[]
 for i,q in enumerate(P[:2]):
  Q={n for st in Q for n in composite(q,st,i==0)};counts.append(len(Q))
 assert not Q;capcounts.append(counts)
print('PASS pump cuts', CUT)
print('PASS',controls,'independent splits,',controls*7,'original transitions; r=18+12k')
print('PASS all-rank late-entry cap counts',capcounts)
