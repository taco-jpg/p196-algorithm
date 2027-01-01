"""Exact DBB physical witness and autonomous-head restrictions (not Lean)."""
G=(1,0,0,1,0,1,0)
# left non-nine-ending prefix, gap surplus over M, right non-nine-starting
# suffix, true raw center (None=even). The first variant starts head (13,0).
L0=[(13,0,9,14,18,0,0,6,4),(4,4,10,4,14,9,0,6,10,14),
    (8,9,0,10,8,9,1,13,1),(16,18,1,0,17,18,3,6,4),
    (7,16,10,1,8,17,12,9,10,14),(15,13,1,3,17,15,6,0,2),
    (6,10,5,4,11,14,12,6,2,12),(13,0,11,9,3,10,5,13,5,4)]
L9=[(13,9,11,18,0,0,6,4),(4,4,2,11,9,0,6,10,14),
    (8,8,5,2,9,1,13,1),(16,16,10,4,18,3,6,4),
    (7,14,8,5,13,12,9,10,14),(15,8,17,11,7,6,0,2),
    (6,14,16,10,9,13,6,2,12),(13,9,14,2,0,7,13,5,4)]
K=(1,0,2,2,1,2,1,1)
R=((14,4),(4,9),(18,),(17,),(7,13),(16,7),(6,14),(14,9))
C=(None,8,16,14,None,None,14,10)
E=(0,1,0,0,1,0,1)
def row(L,M,t):return L[t]+(9,)*(M+K[t])+R[t],C[t]
def folded_step(q,c):
    l=[0];A=[]
    for x in q:
        k,a=divmod(x+l[-1],10);l.append(k);A.append(a)
    if c is None:h=[l[-1]];z=None
    else:k,z=divmod(c+l[-1],10);h=[k]
    B=[]
    for x in reversed(q):
        k,b=divmod(x+h[-1],10);h.append(k);B.append(b)
    h.reverse();B.reverse();g=h[0]
    if not g:return tuple(a+b for a,b in zip(A,B)), None if z is None else 2*z,g,l,h,B
    t=tuple(a+b for a,b in zip(A,[1]+B[:-1]))
    return (t,2*B[-1],g,l,h,B) if z is None else (t+(z+B[-1],),None,g,l,h,B)
def integer(q,c):
    hi=[max(0,x-9) for x in q];lo=[x-h for x,h in zip(q,hi)]
    assert hi[0]>0
    return int(''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1])))
def fold(n):
    s=list(map(int,str(n)));m=len(s)//2
    return tuple(s[i]+s[-i-1] for i in range(m)),2*s[m] if len(s)%2 else None

def physical():
    # M=3 suffices for the fixed insertion cut to have two adjacent nines
    # on every source row. The port check at this M proves the insertion
    # identity; larger finite decimal runs are independent controls.
    for L in (L0,L9):
        cut=len(L[0])+2
        for t,g in enumerate(G):
            q,c=row(L,3,t);q1,c1,gg,l,h,B=folded_step(q,c)
            assert (q1,c1)==row(L,3,t+1) and gg==g
            assert q[cut-1:cut+1]==(9,9)
            assert (l[cut],h[cut])==(E[t],1-E[t])
            if g:assert B[cut-1]==9*E[t]
        for M in range(3,101):
            n=integer(*row(L,M,0))
            for t in range(8):
                assert fold(n)==row(L,M,t) and str(n)!=str(n)[::-1]
                if t<7:n+=int(str(n)[::-1])
    print('PHYSICAL: 196 seeds, 1372 direct decimal transitions, 1568 nonpal rows; 14 full-port insertion checks')

def prefix_step(q,g):
    l=0;A=[]
    for x in q:l,a=divmod(x+l,10);A.append(a)
    for b in (0,1):
        h=b;B=[]
        for x in reversed(q):h,v=divmod(x+h,10);B.append(v)
        if h!=g:continue
        B.reverse()
        yield tuple(a+v for a,v in zip(A,[1]+B[:-1] if g else B))
def macro(q):
    S={q}
    for g in G:S={v for u in S for v in prefix_step(u,g)}
    return S

def cyclic_components(S,adj):
    def reach(x):
        R={x};Q=[x]
        for u in Q:
            for v in adj[u]:
                if v not in R:R.add(v);Q.append(v)
        return R
    R={x:reach(x) for x in S};left=set(S);K=[]
    while left:
        x=min(left);C={v for v in R[x] if x in R[v]};left-=C
        if len(C)>1 or x in adj[x]:K.append(C)
    return K

def head():
    S={(p,r) for p in range(1,19) for r in range(19)}
    live=None
    for m in (2,3,4):
        if m>2:S={q+(a,) for q in live for a in range(19)}
        adj={q:macro(q)&S for q in S};K=cyclic_components(S,adj);live=set().union(*K)
        print('HEAD',m,len(S),sum(map(len,adj.values())),sorted(map(len,K)),sorted(live))
        if m==2:assert live=={(13,0),(13,9)}
        if m==3:assert live=={(13,0,9),(13,9,9),(13,9,11)}
        if m==4:assert live=={(13,9,9,a) for a in (9,11,12,13)}|{(13,9,11,a) for a in (14,15)}

def prefix_rank(word,heads):
    T=len(word)
    def edges(S,a0=None,mid=None):
        def ext(t,q,a,P):
            if t==7 and mid is not None and q!=mid:return
            if t==T:
                if q==a:yield tuple(P)
                return
            l,h,d=S[t];g=word[t];lo,u=divmod(q+l,10)
            for b in (0,1):
                hh,v=divmod(q+b,10)
                if hh==h:yield from ext(t+1,u+(d if g else v),a,P+[(lo,b,v if g else 0)])
        for a in range(19) if a0 is None else (a0,):yield from ext(0,a,a,[])
    S={tuple((0,g,g) for g in word)}
    for j,a in enumerate(heads[0]):S={v for u in S for v in edges(u,a,heads[1][j] if len(heads)==2 else None)}
    Q=list(S);seen=set(S);adj={}
    for u in Q:
        adj[u]=list(edges(u))
        for v in adj[u]:
            if v not in seen:seen.add(v);Q.append(v)
    visiting=set();rank={}
    def visit(u):
        if u in rank:return rank[u]
        assert u not in visiting,'cycle'
        visiting.add(u);rank[u]=max((1+visit(v) for v in adj[u]),default=0);visiting.remove(u)
        return rank[u]
    result=(len(S),len(Q),sum(map(len,adj.values())),max(map(visit,S)))
    print('RANK',heads,result)
    return result
if __name__=='__main__':
    physical();head()
    assert prefix_rank(G,((13,0),))==(8,16,8,1)
    assert prefix_rank(G,((13,9),))==(12,52,40,3)
    for a,b,expected in [(0,0,(64,128,64,1)),(0,9,(128,128,0,0)),(9,0,(128,128,0,0)),(9,9,(144,2816,2672,4))]:
        assert prefix_rank(G+G,((13,a),(13,b)))==expected
    print('DBB_AUDIT_PASS')
