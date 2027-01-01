"""Exact physical DBBB terminal returns and stationary-prefix obstruction."""
W=(1,0,1,0,1,0,1,0,0)
E=(1,0,1,0,1,0,0,1,0)
R=((4,9,11),None)
P0=(17,9,7,7,9,14,9,9)
P1=(17,1,7,7,9,9,14,9)
O0=(18,6,16,3,12,9,9,14)
O1=(17,0,13,12,17,1,3,14)

def step(q,c):
    l=[0];A=[]
    for x in q:b,a=divmod(x+l[-1],10);l.append(b);A.append(a)
    if c is None:h=[l[-1]];C=None
    else:b,C=divmod(c+l[-1],10);h=[b]
    B=[]
    for x in reversed(q):b,v=divmod(x+h[-1],10);h.append(b);B.append(v)
    h.reverse();B.reverse();g=h[0]
    if not g:return tuple(a+b for a,b in zip(A,B)),None if C is None else 2*C,g,l,h,B
    t=tuple(a+b for a,b in zip(A,[1]+B[:-1]))
    return (t,2*B[-1],g,l,h,B) if C is None else (t+(C+B[-1],),None,g,l,h,B)

def integer(q,c):
    a=[max(0,x-9) for x in q];b=[x-y for x,y in zip(q,a)]
    assert a[0]>0
    return int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])))

def fold(n):
    a=list(map(int,str(n)));k=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(k)),2*a[k] if len(a)%2 else None

def physical():
    for P,O in ((P0,O0),(P1,O1)):
        for M in range(3,101):
            q=P+(9,)*M+R[0];c=None;n=integer(q,c);cut=len(P)+1
            for t,g in enumerate(W):
                assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
                z,d,gg,l,h,B=step(q,c)
                assert gg==g and q[cut-1:cut+1]==(9,9)
                assert (l[cut],h[cut])==(E[t],1-E[t])
                if g:assert B[cut-1]==9*E[t]
                q,c=z,d;n+=int(str(n)[::-1])
            assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
            assert (q,c)==(O+(9,)*(M+2)+R[0],None)
    print('PHYSICAL 196 seeds, 1764 transitions, 1960 safe rows; 18 reference insertion loops')

ROOT=tuple((0,g,g) for g in W)
TARGET=tuple((e,1-e,9*e if g else 0) for e,g in zip(E,W))
def edges(S,a0=None,aT=None,stationary=False):
    def ext(t,q,a,P):
        if t==len(W):
            if (aT is None or q==aT) and (not stationary or q==a):yield tuple(P)
            return
        l,h,d=S[t];g=W[t];lo,u=divmod(q+l,10)
        for b in (0,1):
            hh,v=divmod(q+b,10)
            if hh==h:yield from ext(t+1,u+(d if g else v),a,P+[(lo,b,v if g else 0)])
    for a in range(19) if a0 is None else (a0,):yield from ext(0,a,a,[])

def closure(S,stationary=False):
    Q=list(S);seen=set(S);adj={}
    for u in Q:
        adj[u]=list(edges(u,stationary=stationary))
        for v in adj[u]:
            if v not in seen:seen.add(v);Q.append(v)
    return adj

def rank():
    A=closure({ROOT},True)
    assert len(A)==1577 and sum(map(len,A.values()))==1576
    visiting=set();r={}
    def visit(u):
        if u in r:return r[u]
        assert u not in visiting
        visiting.add(u);r[u]=max((1+visit(v) for v in A[u]),default=0);visiting.remove(u);return r[u]
    assert visit(ROOT)==16 and len(r)==len(A)
    assert not any(all(l+h==1 and d==(9*l if g else 0) for (l,h,d),g in zip(u,W)) for u in A)
    print('STATIONARY 1577 vertices 1576 edges longest path 16; no Opp9 port')
    for a,b,i,j in ((9,9,20,164),(0,9,8,136)):
        S={ROOT}
        for x,y in ((17,17),(a,b)):S={v for u in S for v in edges(u,x,y)}
        A=closure(S)
        assert len(S)==i and len(A)==j and TARGET not in A
        print('HEAD2_EDGE',a,b,'initial',i,'reachable',j,'target absent')

if __name__=='__main__':physical();rank();print('RENEWAL9_PASS')
