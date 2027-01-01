"""Exact arbitrary-time prefix obstruction for clean-gate renewal.
Uses original physical carry rules, no terminal assumptions beyond binary carry.
"""
from clean_gate_inverse import init, trans, ROOT
from collections import deque


def output_prefix(p,b):
    # All complete words extending p have one of these two right high carries.
    k=len(p); h=[0]*(k+1);h[k]=b
    for i in range(k-1,-1,-1):h[i]=(p[i]+h[i+1])//10
    g=h[0];l=0;d=1;out=[]
    for i,q in enumerate(p):
        v=q+l;high=(q+h[i+1])%10
        out.append(v%10+(d if g else high))
        l=v//10;d=high
    return tuple(out)


def closure(k):
    root=(9,)*k;S={root};Q=deque([root])
    while Q:
        p=Q.popleft()
        for b in (0,1):
            v=output_prefix(p,b)
            if v not in S:S.add(v);Q.append(v)
    return S


def inverse_prefix(k,g1,g2):
    A={(init(g1),init(g2),())}
    for i in range(k):
        B=set()
        for s,t,p in A:
            for q in range(1 if i==0 else 0,19):
                for u,x in trans(g1,s,q):
                    if i==0 and x==0:continue
                    for v,y in trans(g2,t,x):
                        if y==9:B.add((u,v,p+(q,)))
        A=B
    return {p for s,t,p in A}


if __name__=='__main__':
    S=closure(3)
    assert len(S)==4194 and tuple(ROOT[:3]) not in S
    print('all-time pumped-source prefix obstruction',len(S),ROOT[:3])
    S=closure(5);P=inverse_prefix(5,0,1)
    assert len(S)==497471 and len(P)==5 and S.isdisjoint(P)
    print('all-time FG re-entry obstruction',len(S),len(P),sorted(P))
