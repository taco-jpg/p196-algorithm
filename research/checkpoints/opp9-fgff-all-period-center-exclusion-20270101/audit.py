"""FGFF recurrent suffix exclusion: exact Python 3 certificate.
Uses original folded reverse-add carries; no Lean or existence claim."""
from itertools import product
from collections import deque,defaultdict,Counter
A=list(map(int,'010010101101')); G=[0,1,0,0]*3
V=[(a,)+v for a in range(9) for v in product(range(19),repeat=2)]
idx={v:i for i,v in enumerate(V)}; N=len(V); INF=10**9
E=[]
def outputs(q,t):
    g=G[t%12];flip=A[t%12]!=A[(t+1)%12];l=1;X=[]
    for x in q:l,d=divmod(x+l,10);X.append(d)
    for h in range(2):
        Y=[]
        for x in q[::-1]:h,d=divmod(x+h,10);Y.append(d)
        Y.reverse();assert h==0
        y=tuple(x+d for x,d in zip(X,[9]+Y[:-1] if g else Y))
        if flip:y=tuple(18-x for x in y)
        yield y
for t in range(12):
    ee=[]
    for i,q in enumerate(V):
        for y in set(outputs(q,t)):
            r=next((j for j,x in enumerate(y) if x!=9),3)
            if r<3 and y[r]>=9:continue
            if r==3:ee.append((i,-1,r));continue
            for suf in product(range(19),repeat=r):ee.append((i,idx[y[r:]+suf],r))
    E.append(ee)
def advance(D,t):
    B=[INF]*N; z=INF
    for i,j,r in E[t%12]:
        d=D[i]+r
        if j<0:z=min(z,d)
        else:B[j]=min(B[j],d)
    return [min(d,z) for d in B]
D=[0]*N; H=[]; g=0
for t in range(72):
    if t>=48:H.append([2*d-g for d in D])
    D=advance(D,t);g+=G[t%12]
assert [2*d-g for d in D]==H[0]
def trim(edges):
    F=defaultdict(set);R=defaultdict(set)
    for a,b,r in edges:F[a].add((b,r));R[b].add((a,r))
    live=set(F)|set(R); Q=deque(i for i in live if not F[i] or not R[i])
    while Q:
        i=Q.popleft()
        if i not in live:continue
        live.remove(i)
        for j,r in F[i]:
            R[j].discard((i,r))
            if j in live and not R[j]:Q.append(j)
        for j,r in R[i]:
            F[j].discard((i,r))
            if j in live and not F[j]:Q.append(j)
    return {(a,b,r) for a in live for b,r in F[a] if b in live}, live
edges=set()
for t in range(24):
    d=H[t];e=H[(t+1)%24];g=G[t%12]
    for i,j,r in E[t%12]:
        w=2*r-g+d[i]
        for k in (range(N) if j<0 else [j]):
            assert w>=e[k]
            if w==e[k]:edges.add(((t,V[i]),((t+1)%24,V[k]),r))
edges,live=trim(edges)
print('3',len(live),len(edges),Counter(r for a,b,r in edges),flush=True)
cores={3:(edges,live)}
for depth in range(4,7):
    F=defaultdict(set)
    for a,b,r in edges:F[a].add((b,r))
    ee=set()
    for (t,q) in live:
        for a in range(19):
            v=q+(a,)
            for y in set(outputs(v,t)):
                r=next((j for j,x in enumerate(y) if x!=9),depth)
                if r>3 or y[r]>=9:continue
                for (t2,b),rr in F[t,q]:
                    if rr!=r:continue
                    if b[:len(y[r:])]!=y[r:][:len(b)]:continue
                    if r==0:
                        w=y
                        if w[:-1]!=b:continue
                        ee.add(((t,v),(t2,w),r))
                    else:
                        for z in range(19):ee.add(((t,v),(t2,b+(z,)),r))
    edges,live=trim(ee)
    print(depth,len(live),len(edges),Counter(r for a,b,r in edges),flush=True)
    cores[depth]=(edges,live)
    if not live:break
assert [(len(cores[d][1]),len(cores[d][0])) for d in range(3,7)]==[(427,601),(856,1235),(737,1036),(0,0)]
def step(s):
    t,q,c=s;a=A[t%12];g=G[t%12];l=a;X=[]
    for x in q:l,d=divmod(x+l,10);X.append(d)
    if c is None:h=l;C=None
    else:h,C=divmod(c+l,10)
    Y=[]
    for x in reversed(q):h,d=divmod(x+h,10);Y.append(d)
    Y.reverse()
    if h!=1-a:return None
    p=Y[-1] if q else 9*a
    if g:
        y=[x+d for x,d in zip(X,[9*a]+Y)]
        if C is None:cn=2*p
        else:y.append(C+p);cn=None
    else:y=[x+d for x,d in zip(X,Y)];cn=None if C is None else 2*C
    j=0
    while j<len(y) and y[j]==9:j+=1
    return ((t+1)%24,tuple(y[j:]),cn),j
def norm(t,q):return q if A[t%12] else tuple(18-x for x in q)
for d in range(3,6):
    edges,live=cores[d]; count=0;maxlife=0;vis=set(); invalid=Counter()
    for t,v in sorted(live):
        for c in [None]+list(range(0,19,2)):
            s=(t,norm(t,v),c);count+=1;seen=set()
            while True:
                assert s not in seen,('cycle',d,s,seen)
                seen.add(s);vis.add(s)
                w=step(s)
                if w is None:invalid['port']+=1;break
                s2,r=w;t2,q2,c2=s2
                if len(q2)<d:invalid['smaller']+=1;break
                assert len(q2)<=d+2,('budget',d,s2)
                a=(s[0],norm(s[0],s[1])[:d]);b=(t2,norm(t2,q2)[:d])
                if (a,b,r) not in edges:invalid['not tight']+=1;break
                s=s2
            maxlife=max(maxlife,len(seen))
    print('exact',d,count,len(vis),maxlife,dict(invalid),flush=True)
    assert (count,len(vis),maxlife)=={3:(4697,5858,13),4:(9416,10980,15),5:(8107,9479,12)}[d]
# Literal arithmetic regression for distinct port-valid visited states.
P=[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4,9]
Ps=[]
for a,g in zip(A,G):
    Ps.append(P);l=0;X=[]
    for x in P:l,b=divmod(x+l,10);X.append(b)
    h=1-a;Y=[]
    for x in P[::-1]:h,b=divmod(x+h,10);Y.append(b)
    Y.reverse();assert h==g and l==a
    P=[x+y for x,y in zip(X,([1]+Y[:-1]) if g else Y)]
assert P==Ps[0]
checks=set()
for d in range(3,6):
    edges,live=cores[d]
    for t,v in live:
        for c in [None]+list(range(0,19,2)):
            s=(t,norm(t,v),c)
            while True:
                if s in checks:break
                w=step(s)
                if w is None:break
                checks.add(s);s2,r=w;t,q,c=s;t2,q2,c2=s2
                word=Ps[t%12]+[9]*8+list(q)
                hi=[max(0,x-9) for x in word];lo=[x-h for x,h in zip(word,hi)]
                if hi[0]==0:hi[0]=1;lo[0]-=1
                ns=''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1]))
                assert ns!=ns[::-1];ns=str(int(ns)+int(ns[::-1]));assert ns!=ns[::-1]
                digits=list(map(int,ns));m=len(digits)//2;raw=[digits[i]+digits[-1-i] for i in range(m)]
                C=2*digits[m] if len(digits)%2 else None;p=Ps[t2%12]
                assert C==c2 and raw[:len(p)]==p and raw[len(p):]==[9]*(m-len(p)-len(q2))+list(q2)
                if len(q2)<d:break
                if ((t,norm(t,q)[:d]),(t2,norm(t2,q2)[:d]),r) not in edges:break
                s=s2
print('literal distinct checks',len(checks))
# Reproduce all-phase min-plus budget and short-width entrance exclusion.
for t in range(12):
    D=[0]*N;hist=[D];ng=0;gain=0
    for k in range(1,100):
        phase=(t+k-1)%12;ng+=G[phase];D=advance(D,phase);hist.append(D)
        gain=max(gain,(ng+1)//2-min(D))
        if k>=24 and all(x==y+3 for x,y in zip(D,hist[k-24])):
            assert gain==2;break
    else:raise AssertionError('no translation')
memo={None};count=0;maxlife=0
for t in range(12):
    for k in range(3):
        for q in product(range(19),repeat=k):
            if q and q[0]==9:continue
            for c in [None]+list(range(0,19,2)):
                s=(t,q,c);seen=set();count+=1
                while s not in memo:
                    assert s not in seen and len(s[1])<=5
                    seen.add(s);w=step(s)
                    if w is None:s=None
                    else:
                        (t2,q2,c2),_=w;s=(t2%12,q2,c2)
                memo.update(seen);maxlife=max(maxlife,len(seen))
assert (count,len(memo)-1)==(47652,56081)
print('low-width entrances / explored',count,len(memo)-1)
