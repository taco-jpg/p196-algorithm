"""Exact CBB asymmetric family and all-width returning-head port exclusion.
No Lean kernel verification or all-time seed claim.
"""
from itertools import product
from collections import deque,Counter
G=(1,0,0,0,1,0,1,0)
# head0, head1, x-x0, y-y0, left tip, right tip, raw true center
TRACE=[(11,0,0,0,4,14,None),(2,2,1,0,14,4,18),
 (4,4,0,0,8,10,18),(8,8,0,0,18,0,18),(16,16,0,0,16,2,18),
 (7,14,1,0,6,12,None),(15,8,1,0,14,4,None),
 (6,14,2,0,4,14,18),(13,9,1,1,14,4,18)]
def word(L,M,N):
    p=[11]+[0]*L+[1,6,9,4]
    r=[0]*N+[7,1,4]
    return p+[9]*M+[18-z for z in reversed(r)],len(p)-1,len(p)+M

def step(q,c):
    m=len(q);l=[0]*(m+1);h=[0]*(m+1);A=[];B=[0]*m
    for i,z in enumerate(q):l[i+1],a=divmod(z+l[i],10);A.append(a)
    if c is None:h[m]=l[m];C=None
    else:h[m],C=divmod(c+l[m],10)
    for i in range(m-1,-1,-1):h[i],B[i]=divmod(q[i]+h[i+1],10)
    g=h[0];D=[1]+B[:-1] if g else B;o=[a+b for a,b in zip(A,D)]
    if not g:cn=None if C is None else 2*C
    elif C is None:cn=2*B[-1]
    else:o.append(C+B[-1]);cn=None
    return o,cn,g,l,h,A,B

def fold(n):
    d=list(map(int,str(n)));m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)],2*d[m] if len(d)%2 else None

def integer(q):
    a=[min(9,x) for x in q];b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+b[::-1])))

def audit(L,M,N,loops=False):
    q,x0,y0=word(L,M,N);c=None;n=integer(q);mid=x0+1+M//2
    cuts=[(1+L//2,0),(mid,9),(y0+3+N//2,18)]
    count=0
    for t,e in enumerate(TRACE):
        assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
        x=max(i for i in range(mid) if q[i]!=9)
        y=min(i for i in range(mid,len(q)) if q[i]!=9)
        assert (q[0],q[1],x-x0,y-y0,q[x],q[y],c)==e
        assert all(z==9 for z in q[x+1:y])
        if t==8:
            assert q[x-1:x+1]==[7,14] and q[y:y+2]==[4,3]
            if loops:
                for i,z in cuts:assert q[i-1]==q[i]==z
            break
        o,cn,g,l,h,A,B=step(q,c);assert g==G[t]
        if loops:
            for i,z in cuts:
                assert q[i-1]==q[i]==z and o[i]==z
                assert l[i+1]==l[i] and h[i+1]==h[i]
                if g:assert B[i]==B[i-1]
                if z==9:assert A[i]!=(B[i-1] if g else B[i])
                count+=1
        q,c=o,cn;n+=int(str(n)[::-1])
    return count

# All-width temporal column graph: each state gives the eight complete
# ordinary-column carry ports at a fixed spatial cut. Edges derive solely
# from actual original carry arithmetic; no bound on spatial width.
START=tuple((0,g,g) for g in G)
def edges(S,allowed=range(19),qend=None):
    for a in allowed:
        def extend(t,q,T):
            if t==len(G):
                if qend is None or q==qend:yield tuple(T)
                return
            l,h,d=S[t];g=G[t];lo,u=divmod(q+l,10)
            for b in (0,1):
                hh,v=divmod(q+b,10)
                if hh==h:yield from extend(t+1,u+(d if g else v),T+[(lo,b,v if g else 0)])
        yield from extend(0,a,[])

def head_port_audit():
    S={START}
    for a in (11,9):S={T for P in S for T in edges(P,[a],a)}
    assert len(S)==6
    Q=deque(S);seen=set(S);edgecount=0
    while Q:
        P=Q.popleft();T=list(edges(P));edgecount+=len(T)
        for t in T:
            if t not in seen:seen.add(t);Q.append(t)
    assert len(seen)==238 and edgecount==256
    # Closure separately replayed for every state. At least one time layer
    # has equal carries, so no shared persistent Opp9 cut is reachable.
    assert all(t in seen for p in seen for t in edges(p))
    histogram=Counter(sum(l==h for l,h,d in p) for p in seen)
    assert histogram=={1:4,2:25,3:60,4:75,5:52,6:19,7:3}
    return len(seen),edgecount,histogram

if __name__=='__main__':
    loops=audit(24,24,24,True);assert loops==24
    for L,M,N in product(range(24,31),repeat=3):audit(L,M,N)
    print('CBB_FAMILY_PASS',343,'seeds',2744,'integer transitions',3087,'safe rows',loops,'full-port loops')
    print('CBB_HEAD_PORT_PASS',head_port_audit())
