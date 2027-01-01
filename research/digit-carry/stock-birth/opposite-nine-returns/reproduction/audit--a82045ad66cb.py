"""Exact BBBD head-port pruning and centered return audit. No Lean claim."""
from collections import defaultdict
from functools import lru_cache
W=(1,0,1,0,1,0,1,0,0)
E=(1,0,1,0,1,0,0,1,0)
R=(4,9,11)
ROOT=tuple((0,g,g) for g in W)
TARGET=tuple((e,1-e,9*e if g else 0) for e,g in zip(E,W))
@lru_cache(None)
def edges(S):
    out=[]
    def ext(t,q,a,P):
        if t==len(W):out.append((a,q,tuple(P)));return
        l,h,d=S[t];g=W[t];lo,u=divmod(q+l,10)
        for b in (0,1):
            hh,v=divmod(q+b,10)
            if hh==h:ext(t+1,u+(d if g else v),a,P+[(lo,b,v if g else 0)])
    for a in range(19):ext(0,a,a,[])
    return tuple(out)
def group(S):
    H=defaultdict(set)
    for u in S:
        for a,b,v in edges(u):H[a,b].add(v)
    return H
def live(H):
    L={a for a,b in H}
    while True:
        N={a for a,b in H if b in L}
        if N==L:return L
        L=N
def recurrent(H):
    reach={a:{b for x,b in H if x==a} for a,b in H}
    for a,S in reach.items():
        Q=list(S)
        for b in Q:
            for c in reach.get(b,()):
                if c not in S:S.add(c);Q.append(c)
    return {a for a,S in reach.items() if a in S}
def absent(S,expected):
    Q=list(S);seen=set(S)
    for u in Q:
        assert u!=TARGET
        for a,b,v in edges(u):
            if v not in seen:seen.add(v);Q.append(v)
    assert len(seen)==expected,(len(seen),expected)
def head():
    H1=group({ROOT});assert {a for a,b in H1}=={17}
    H2=group(H1[17,17]);assert len(H2)==29 and live(H2)=={0,1,9,10}
    L=live(H2);H2={k:v for k,v in H2.items() if k[0] in L and k[1] in L}
    assert len(H2)==11
    no2={(0,9):136,(9,0):8,(9,1):8,(9,9):164,(9,10):24}
    for k,n in no2.items():absent(H2[k],n);del H2[k]
    assert live(H2)=={1,10} and recurrent(H2)=={1}
    print('HEAD2: all-width absent closures',no2,'eventual (17,1)')
    H3=group(H2[1,1]);L=live(H3);assert L=={1,3,5,7,8,10,12,14,16,17}
    H3={k:v for k,v in H3.items() if k[0] in L and k[1] in L}
    no3={(1,5):16,(5,5):16,(5,8):128,(5,12):168,(10,5):16,(14,5):16,(14,8):128,(14,12):128}
    no3.update({(8,b):16 for b in [5,7,8,10,12,14,16,17]})
    no3.update({(17,b):64 if b==16 else 16 for b in [5,7,8,10,12,14,16,17]})
    for k,n in no3.items():absent(H3[k],n);del H3[k]
    C=recurrent(H3);print('HEAD3: remaining edges',sorted(H3),'recurrent',sorted(C),'absent closures',len(no3))
    assert C=={1,3,7,10,12}
    assert all((a,b) not in H3 for a in C for b in live(H3)-C)
    print('HEAD GRAPH PASS')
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
def integer(q):
    a=[max(0,x-9) for x in q];b=[x-y for x,y in zip(q,a)]
    assert a[0]>0
    return int(''.join(map(str,a+b[::-1])))
def fold(n):
    a=list(map(int,str(n)));k=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(k)),2*a[k] if len(a)%2 else None
P=(17,1,3,10,4,16,9,9)
O=(17,1,3,9,2,12,10,9)
def physical():
    for M in range(3,101):
        q=P+(9,)*M+R;c=None;n=integer(q);cut=len(P)+1
        for t,g in enumerate(W):
            assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
            z,d,gg,l,h,B=step(q,c)
            assert gg==g and q[cut-1:cut+1]==(9,9)
            assert (l[cut],h[cut])==(E[t],1-E[t])
            if g:assert B[cut-1]==9*E[t]
            q,c=z,d;n+=int(str(n)[::-1])
        assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
        assert (q,c)==(O+(9,)*(M+2)+R,None)
        assert q[:3]==P[:3]
        for t in range(2):
            z,d,g,l,h,B=step(q,c)
            assert (g,l[cut],h[cut])==(W[t],E[t],1-E[t])
            q,c=z,d;n+=int(str(n)[::-1])
        assert fold(n)==(q,c)
        z,d,g,l,h,B=step(q,c)
        assert l[cut]==h[cut] or (l[cut],h[cut])!=(E[2],1-E[2])
    print('PHYSICAL PASS: 98 seeds, 882 transitions, 980 nonpal rows, 9 reference insertion loops; next macro fails at t=2')
P15=(17,1,3,3,8,4,9,0,8,7,4,0,3,5,10,5,3,14,9,9)
O15=(17,1,3,3,8,4,9,0,8,7,4,0,3,5,10,15,13,7,10,9)
P2=(17,1,3,3,8,4,9,0,8,6,2,7,9,14,9)
O2=(17,1,3,3,8,4,9,0,8,7,14,18,14,11,14)
O22=(17,1,3,3,8,4,9,0,8,11,7,9,14,9,7,18,11,6)
def audit_long():
    cases=((P15,[(O15,2)],1),(P2,[(O2,2),(O22,1)],2))
    for p,outputs,reps in cases:
        for M in range(12,101):
            q=p+(9,)*M+R;c=None;n=integer(q);cut=len(p)+6
            for t in range(9*reps):
                assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
                z,d,g,l,h,B=step(q,c);phase=t%9
                assert g==W[phase] and q[cut-1:cut+1]==(9,9)
                assert (l[cut],h[cut])==(E[phase],1-E[phase])
                if g:assert B[cut-1]==9*E[phase]
                q,c=z,d;n+=int(str(n)[::-1])
                if phase==8:
                    out,dm=outputs[t//9]
                    assert (q,c)==(out+(9,)*(M+dm)+R,None)
            assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
            z,d,g,l,h,B=step(q,c)
            if reps==1:
                assert q[:15]==p[:15] and (l[cut],h[cut])==(1,0)
            else:
                assert q[:9]==p[:9] and (g,l[cut],h[cut])==(1,0,0)
                assert q[cut-1:cut+1]==(9,9) and z[cut]==18
    print('LONG RETURN PASS: 178 seeds, 2403 transitions, 2581 nonpal rows; 27 reference insertion loops; final double-return port 00')
if __name__=='__main__':
    head();physical();print('HEAD3_TERMINAL_PASS');audit_long()
