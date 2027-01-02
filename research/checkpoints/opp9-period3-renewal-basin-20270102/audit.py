"""Exact forward center genealogy; no arbitrary cap enumeration.
Run: python audit.py 3 4 5 6 7
Not a Lean kernel certificate or an existence proof.
"""
from collections import deque
from functools import lru_cache

@lru_cache(None)
def cyc(p,g):
    l=int(next(x for x in p[::-1] if x!=9)>9)
    h=int(next(x for x in p if x!=9)>9)
    L=[l]; X=[]; Y=[]
    for x in p:
        l,a=divmod(x+l,10); X.append(a); L.append(l)
    for x in p[::-1]:
        h,b=divmod(x+h,10); Y.append(b)
    Y.reverse()
    return tuple(X[i]+Y[(i-g)%3] for i in range(3)),L

def tail(p,c,w,g):
    k=len(w); n=k+6; a,L=cyc(p,g)
    q=[p[(i-n)%3] for i in range(n)]; q[n-k:]=w
    l=L[-n%3]; X=[]; Y=[]
    for x in q:
        l,d=divmod(x+l,10); X.append(d)
    if c is None: h=l; D=None
    else: h,D=divmod(c+l,10)
    for x in q[::-1]:
        h,d=divmod(x+h,10); Y.append(d)
    Y.reverse()
    v=[X[i]+Y[i-g] for i in range(1,n)]
    want=[a[(i-n)%3] for i in range(1,n)]
    assert v[:2]==want[:2]
    if g and c is not None:
        v.append(D+Y[-1]); want.append(a[0]); a=a[1:]+a[:1]
    j=next((i for i,(x,y) in enumerate(zip(v,want)) if x!=y),len(v))
    return a,(2*Y[-1] if c is None else None) if g else (None if c is None else 2*D),tuple(v[j:])

def run(K,limit=2000000):
    s=((9,0,18),None,(13,)); S=[s]; ids={s:0}; E=[]
    for i,u in enumerate(S):
        e=[]
        for g in (0,1):
            v=tail(*u,g)
            if len(v[2])>K: continue
            if v not in ids: ids[v]=len(S); S.append(v)
            e.append((g,ids[v]))
        E.append(e)
        if len(S)>limit: raise RuntimeError((K,i,len(S)))
    R=[[] for s in S]
    for i,row in enumerate(E):
        for g,j in row: R[j].append(i)
    d=list(map(len,E)); Q=deque(i for i,x in enumerate(d) if not x); dead=set(Q)
    rank=[0]*len(S)
    while Q:
        j=Q.popleft()
        rank[j]=1+max((rank[v] for g,v in E[j]),default=0)
        for i in R[j]:
            d[i]-=1
            if not d[i]: dead.add(i); Q.append(i)
    live=set(range(len(S)))-dead
    cycle=[((9,0,18),None,(13,)),((8,10,9),8,(4,)),((18,0,9),16,()),((9,10,8),None,(6,))]
    assert {S[i] for i in live}==set(cycle)
    for i,u in enumerate(cycle):
        assert [(g,S[j]) for g,j in E[ids[u]] if j in live]==[(1-i%2,cycle[(i+1)%4])]
    deviations=[rank[j] for u in cycle for g,j in E[ids[u]] if j not in live]
    assert deviations=={3:[16,12,19,12],4:[37,18,37,18],5:[45,25,45,27],6:[51,43,73,45],7:[83,53,93,60]}[K]
    assert max(rank)==max(deviations)
    print("deviation ranks",deviations,"global max",max(rank),flush=True)
    result=(len(S),sum(map(len,E)),len(live))
    expected={3:(681,684,4),4:(4663,4681,4),5:(32205,32270,4),6:(196902,197204,4),7:(1304625,1305990,4)}
    assert result==expected[K]
    print(K,*result,flush=True)
    return result

if __name__=='__main__':
    import sys
    for k in map(int,sys.argv[1:]): run(k)
