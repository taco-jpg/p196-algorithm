"""FGFF moving-front min-plus certificate; Python 3, no dependencies."""
from itertools import product
from collections import deque
A=list(map(int,'010010101101')); G=[0,1,0,0]*3
V=[(a,)+v for a in range(9) for v in product(range(19),repeat=2)]
idx={v:i for i,v in enumerate(V)}; N=len(V); INF=10**9
E=[]
for t in range(12):
    g=G[t]; flip=A[t]!=A[(t+1)%12]; ee=[]
    for i,q in enumerate(V):
        l=1; X=[]
        for x in q:l,d=divmod(x+l,10);X.append(d)
        for h in range(2):
            Y=[]
            for x in q[::-1]:h,d=divmod(x+h,10);Y.append(d)
            Y.reverse();assert h==0
            y=tuple(x+d for x,d in zip(X,[9]+Y[:-1] if g else Y))
            if flip:y=tuple(18-x for x in y)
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

for s in range(12):
    D=[0]*N; hist=[D]; g=0; best=0
    for t in range(1,100):
        phase=(s+t-1)%12;g+=G[phase];D=advance(D,phase);hist.append(D)
        best=max(best,(g+1)//2-min(D))
        if t>=24 and all(x==y+3 for x,y in zip(D,hist[t-24])):
            assert best==2
            print('phase, translation witness, max gain',s,t-24,t,best);break
    else:raise AssertionError('no translation certificate')

# Exact periodic potential and tight-edge core.
D=[0]*N; H=[]; g=0
for t in range(72):
    if t>=48:H.append([2*d-g for d in D])
    D=advance(D,t);g+=G[t%12]
assert [2*d-g for d in D]==H[0]
M=24*N; F=[[] for _ in range(M)]; R=[[] for _ in range(M)]
for t in range(24):
    d=H[t];e=H[(t+1)%24];g=G[t%12]
    for i,j,r in E[t%12]:
        w=2*r-g+d[i]
        for k in (range(N) if j<0 else [j]):
            assert w>=e[k]
            if w==e[k]:
                a=t*N+i;b=((t+1)%24)*N+k;F[a].append(b);R[b].append(a)
assert sum(map(len,F))==99091
inc=list(map(len,R));out=list(map(len,F));live=[True]*M
Q=deque(i for i in range(M) if not inc[i] or not out[i])
while Q:
    i=Q.popleft()
    if not live[i]:continue
    live[i]=False
    for j in F[i]:
        inc[j]-=1
        if live[j] and inc[j]==0:Q.append(j)
    for j in R[i]:
        out[j]-=1
        if live[j] and out[j]==0:Q.append(j)
assert sum(live)==427 and sum(out[i] for i in range(M) if live[i])==734
print('tight edges / trimmed vertices / trimmed edges',99091,427,734)

def step(s):
    t,q,c=s;a=A[t];g=G[t];l=a;X=[]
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
    return ((t+1)%12,tuple(y[j:]),cn)

def starts():
    for t in range(12):
        for k in range(3):
            for q in product(range(19),repeat=k):
                if q and q[0]==9:continue
                for c in [None]+list(range(0,19,2)):yield t,q,c

# Exhaust all entrances into the short true-center region, not arbitrary caps.
memo={None:0};maxwidth=0;maxlife=0;valid=0;count=0
for s in starts():
    count+=1
    if step(s) is not None:valid+=1
    path=[];seen=set()
    while s not in memo:
        assert s not in seen,('actual suffix cycle',path,s)
        assert len(s[1])<=5,s
        maxwidth=max(maxwidth,len(s[1]));seen.add(s);path.append(s);s=step(s)
    life=memo[s]
    for v in reversed(path):life+=1;memo[v]=life
    maxlife=max(maxlife,life)
assert (count,valid,len(memo)-1,maxwidth,maxlife)==(47652,23820,56081,4,20)
print('short entrances / valid / explored / max width / max visited rows',count,valid,len(memo)-1,maxwidth,maxlife)

# Verify every valid short entrance against literal decimal addition, glued to
# the independently constructed stationary 53-column exterior.
P=[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4,9]
Ps=[]
for a,g in zip(A,G):
    Ps.append(P);l=0;X=[]
    for x in P:l,d=divmod(x+l,10);X.append(d)
    h=1-a;Y=[]
    for x in P[::-1]:h,d=divmod(x+h,10);Y.append(d)
    Y.reverse();assert h==g and l==a
    P=[x+y for x,y in zip(X,([1]+Y[:-1]) if g else Y)]
assert P==Ps[0]
count=0
for s in starts():
    t,q,c=s;v=step(s)
    if v is None:continue
    word=Ps[t]+[9]*8+list(q);hi=[max(0,x-9) for x in word];lo=[x-h for x,h in zip(word,hi)]
    if hi[0]==0:hi[0]=1;lo[0]-=1
    n=int(''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1])))
    assert str(n)!=str(n)[::-1]
    ns=str(n+int(str(n)[::-1]));assert ns!=ns[::-1]
    d=list(map(int,ns));m=len(d)//2;raw=[d[i]+d[-1-i] for i in range(m)];C=2*d[m] if len(d)%2 else None
    t2,q2,c2=v;p=Ps[t2]
    assert C==c2 and raw[:len(p)]==p and raw[len(p):]==[9]*(m-len(p)-len(q2))+list(q2)
    count+=1
assert count==23820
print('literal physical checks',count)
