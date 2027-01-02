from itertools import product
from collections import deque, Counter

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
    assert sorted(a)[1]==9 and sum(a)==27 and a.count(9)==1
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
    return a, (2*Y[-1] if c is None else None) if g else (None if c is None else 2*D), tuple(v[j:])

def audit(K):
    S=[]
    for x in range(19):
        if x==9: continue
        for i in range(3):
            p=(x,9,18-x); p=p[i:]+p[:i]
            for c in [None,*range(0,19,2)]:
                for k in range(K+1):
                    for w in product(range(19),repeat=k):
                        if not w or w[0]!=p[-k]: S.append((p,c,w))
    ids={s:i for i,s in enumerate(S)}; assert len(ids)==len(S)
    E=[]; R=[[] for s in S]
    for i,s in enumerate(S):
        row=[]
        for g in (0,1):
            v=tail(*s,g)
            if len(v[2])>K: continue
            j=ids[v]; row.append((g,j)); R[j].append(i)
        E.append(row)
    deg=list(map(len,E)); Q=deque(i for i,d in enumerate(deg) if not d); dead=set(Q)
    while Q:
        j=Q.popleft()
        for i in R[j]:
            deg[i]-=1
            if not deg[i]: dead.add(i); Q.append(i)
    live=set(range(len(S)))-dead
    # On the small surviving graph, SCC via mutual reachability.
    def reach(i,reverse=False):
        seen={i}; todo=[i]
        for j in todo:
            for v in (R[j] if reverse else [v for g,v in E[j]]):
                if v in live and v not in seen: seen.add(v); todo.append(v)
        return seen
    rem=set(live); hist=Counter(); grow=[]
    while rem:
        i=min(rem); C=reach(i)&reach(i,True); rem-=C
        internal=[(u,g,v) for u in C for g,v in E[u] if v in C]
        if not internal: continue
        assert len(internal)==len(C) and len({u for u,g,v in internal})==len(C)
        hist[len(C)]+=1
        if any(g for u,g,v in internal):
            assert len(C)==4
            j=i; clocks=[]; states=[]
            for _ in range(4):
                states.append(S[j]); g,j=next((g,v) for g,v in E[j] if v in C); clocks.append(g)
            assert j==i and clocks in ([0,1,0,1],[1,0,1,0])
            grow.append(states)
    print(K,len(S),sum(map(len,E)),len(live),sorted(hist.items()),grow)
    assert len(grow)==2
    if K==2: assert (len(S),sum(map(len,E)),len(live),hist)==(214434,135206,310,Counter({10:12,4:2}))

if __name__=='__main__':
    audit(1); audit(2)
