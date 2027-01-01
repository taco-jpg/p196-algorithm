from antiwall import *
from random import Random

def fold(n):
    w=list(map(int,str(n)));m=len(w)//2
    return tuple(w[i]+w[-1-i] for i in range(m)), (w[m] if len(w)%2 else None)

def raw_number(q,c):
    hi=[min(x,9) for x in q];lo=[max(x-9,0) for x in q]
    return int(''.join(map(str,hi+([] if c is None else [c])+lo[::-1])))

def reflected(q,k):return tuple(18-q[(k-i)%len(q)] for i in range(len(q)))

def glued(A,k,positions,defects,i):
    j=0;Q=A
    for pos,L in zip(positions,defects):
      K=2*pos+k;w=2*len(L)+1-k;left=(K-w+1)//2;right=(K+w-1)//2
      if i<left:return Q[i%len(Q)]
      if i<=right:return wall_at(Q,k,L,i-pos)
      Q=reflected(Q,k)
    return Q[i%len(Q)]

def gaps(k,positions,defects,N):
    widths=[2*len(L)+1-k for L in defects];axes=[2*a+k for a in positions]
    starts=[(K-w+1)//2 for K,w in zip(axes,widths)];ends=[(K+w-1)//2 for K,w in zip(axes,widths)]
    j=N//2-1-ends[-1]
    return widths,[starts[i+1]-ends[i]-1 for i in range(len(axes)-1)],j

rng=Random(20270101);checks=walls=grows=odd=0
base=(7,10,10,7,2)
for test in range(1200):
    rot=rng.randrange(5);q=base[rot:]+base[:rot];R=(3-2*rot)%10;k=rng.randrange(2)
    for _ in range(rng.randrange(20)):
      g=rng.randrange(2);rows,(q,k)=phases(q,k,[g]);R=(R+g-2*rows[0][-1])%10
      if all(a==9 for a in q):break
    if all(a==9 for a in q):continue
    g=rng.randrange(2);rows,(Q,nk)=phases(q,k,[g]);sh=rows[0][-1]
    if all(a==9 for a in Q):continue
    nwall=rng.choice([2,4,6]);positions=[35+45*j for j in range(nwall)]
    L=[];NL=[];A=q
    for pos in positions:
      d=canonical(A,k,tuple(rng.randrange(19) for _ in range(rng.randrange(0,7))))
      L.append(d);r,_=phases(A,k,[g]);NL.append(step(r[0],d));A=reflected(A,k)
    assert A==q
    # Even number of walls means the true terminal background is q.
    N=2*(positions[-1]+35)+1
    N+=(R-(N-1))%10;m=N//2
    if N%2:assert q[m%5]%2==0
    c=q[m%5]//2 if N%2 else None
    source=[glued(q,k,positions,L,i) for i in range(m)]
    source[0]=16 if g else 2
    n=raw_number(source,c);nn=n+int(str(n)[::-1]);out,oc=fold(nn)
    assert len(str(nn))==N+g
    p2=[x+sh for x in positions];nN=N+g;nm=nN//2
    # new q has been shifted into the moving coordinate; use i-sh globally.
    predicted=[glued(Q,nk,positions,NL,i-sh) for i in range(nm)]
    if out[12:]!=tuple(predicted[12:]):
      print("FAIL",test,k,g,q,Q,R,N,[(i,out[i],predicted[i]) for i in range(12,nm) if out[i]!=predicted[i]][:40],L,NL);raise AssertionError
    cc=Q[(nm-sh)%5]//2 if nN%2 else None
    assert oc==cc
    w,s,j=gaps(k,positions,L,N);nw,ns,nj=gaps(nk,p2,NL,nN)
    for i in range(nwall-1):assert 2*s[i]+w[i]+w[i+1]==2*ns[i]+nw[i]+nw[i+1]
    assert 2*j+w[-1]+N%2==2*nj+nw[-1]+nN%2
    # Intrinsically safe cyclic body implies literal nonpalindrome.
    u=cyclic(q);v=cyclic(q[::-1])[::-1]
    if any(u[i]!=v[(i-g)%5] for i in range(5)):assert str(nn)!=str(nn)[::-1]
    checks+=1;walls+=nwall;grows+=g;odd+=N%2
print('literal integer checks',checks,'walls',walls,'growth',grows,'odd source',odd)
# General alternating charge and immediate period-two collapse.
charge=0;collapse=0
for p in (2,4,6,8,10):
  for t in range(5000):
    q=tuple(rng.randrange(19) for _ in range(p))
    if all(x==9 for x in q):continue
    A=sum((-1)**i*x for i,x in enumerate(q))
    for g in (0,1):
      r=ring(q,g);B=sum((-1)**i*x for i,x in enumerate(r))
      assert (B-(1+(-1)**g)*A)%11==0;charge+=1
      if p==2 and g:assert r[0]==r[1];collapse+=1
print('alternating charge checks',charge,'period-two growth collapse controls',collapse)
