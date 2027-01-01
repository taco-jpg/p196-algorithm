from collections import deque
B=(1,0);C=(1,0,0,0);D=(1,0,0)
H={(p,r) for p in range(1,19) for r in range(19)}
def step(s,g):
    p,r=s
    for b in (0,1):
        c=(r+b)//10
        if (p+c)//10!=g:continue
        a=(r+p//10)%10
        yield (p%10+1,a+(p+c)%10) if g else (2*p+c,a+(r+b)%10)
def word(s,w):
    R={s}
    for g in w:R={v for u in R for v in step(u,g)}
    return R
adj={s:{(k,t) for k,w in [('B',B),('C',C)] for t in word(s,w)} for s in H}
def reach(s):
    R={s};Q=[s]
    for u in Q:
        for k,v in adj[u]:
            if v not in R:R.add(v);Q.append(v)
    return R
R={s:reach(s) for s in H};rem=set(H);cyc=[]
while rem:
    s=min(rem);K={t for t in R[s] if s in R[t]};rem-=K
    if len(K)>1 or any(t==s for k,t in adj[s]):cyc.append(K)
M={(10,16),(10,17),(11,9),(14,12),(14,13),(14,18),(16,9),(16,11)}
assert sorted(map(len,cyc))==[1,4,5,8]
assert [K for K in cyc if {k for s in K for k,t in adj[s] if t in K}=={'B','C'}]==[M]
ret=set();root=(11,9)
def visit(s,w,seen):
    for k,t in adj[s]:
        if t not in M:continue
        if t==root:ret.add(w+k)
        else:
            assert t not in seen
            visit(t,w+k,seen|{t})
visit(root,'',{root});assert ret=={'CBB','CBBC','CBBCB'}
print('HEAD_GRAPH',len(H),sum(map(len,adj.values())),sorted(map(len,cyc)),sorted(ret))
def audit(w,head=root,expected=None):
    G=tuple(g for k in w for g in {'B':B,'C':C,'D':D}[k])
    def edges(S,a0=None,qend=None):
        for a in range(19) if a0 is None else [a0]:
            def ext(t,q,T):
                if t==len(G):
                    if qend is None or q==qend:yield tuple(T)
                    return
                l,h,d=S[t];g=G[t];lo,u=divmod(q+l,10)
                for b in (0,1):
                    hh,v=divmod(q+b,10)
                    if hh==h:yield from ext(t+1,u+(d if g else v),T+[(lo,b,v if g else 0)])
            yield from ext(0,a,[])
    S={tuple((0,g,g) for g in G)}
    for a in head:S={t for p in S for t in edges(p,a,a)}
    if expected is not None:
        assert (len(S),sum(1 for p in S for t in edges(p)))==expected
        print(w,head,'THIRD_COLUMN',expected);return
    if w!='CBB':
        assert len(S)=={'CBBC':4,'CBBCB':8}[w]
        assert all(not list(edges(p)) for p in S)
        print(w,'NO THIRD COLUMN',len(S));return
    Q=deque(S);seen=set(S);n=0
    while Q:
        p=Q.popleft()
        for t in edges(p):
            n+=1
            if t not in seen:seen.add(t);Q.append(t)
    assert len(S)==6 and len(seen)==238 and n==256
    assert all(any(l==h for l,h,d in p) for p in seen)
    print(w,'NO SHARED OPP9 CUT',len(seen),n)
for w in sorted(ret):audit(w)
for h,e in [((13,0),(8,44)),((13,9),(12,124))]:
    assert h in word(h,D+B+B)
    audit('DBB',h,e)
