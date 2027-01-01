#!/usr/bin/env python3
"""Width-unbounded necessary exterior carry propagation, not seed enumeration."""
from itertools import product

BITS = (0, 1)

def prefixes(k):
    # p0=11, q0=1. x,y are short source low-in/high-out;
    # u,v long source low-in/high-out. h is the next target high digit.
    # The short target's extra leading 1 shifts its high column by one.
    S = {((1,y,0,0,1+y), ((1,1),)) for y in BITS}
    for _ in range(1,k):
        T = set()
        for (x,y,u,v,h), word in S:
            for q,vn in product(range(19),BITS):
                if q+vn != 10*v+h:
                    continue
                un,l = divmod(q+u,10)
                for p in range(19):
                    xn,ll = divmod(p+x,10)
                    if ll != l:
                        continue
                    for yn in BITS:
                        yy,hn = divmod(p+yn,10)
                        if yy == y:
                            T.add(((xn,yn,un,vn,hn),word+((h,l),)))
        S=T
    return {word for _,word in S}

def step_exterior(word):
    # Exact on every physical word of width >= 2*k, with the actual high
    # incoming bit. Allow both bits for a necessary overapproximation.
    sums = [h+l for h,l in word]
    lc=0
    low=[]
    for s in sums:
        lc,l=divmod(s+lc,10)
        low.append(l)
    for hc in BITS:
        high=[]
        for s in reversed(sums):
            hc,h=divmod(s+hc,10)
            high.append(h)
        high.reverse()
        if hc:
            high=[1]+high[:-1]
        yield tuple(zip(high,low))

def block(word):
    return (sum(h*10**(len(word)-1-i) for i,(h,l) in enumerate(word)),
            sum(l*10**i for i,(h,l) in enumerate(word)))

def advance(S):
    return {q for p in S for q in step_exterior(p)}

def verify():
    c3=prefixes(3)
    assert sorted(map(block,c3)) == [(110,11),(111,11),(111,111),
        (119,801),(120,11),(120,911),(121,11),(121,21),(121,111),
        (121,121),(122,121),(122,221)]
    S=c3
    for t in range(1,12):
        S=advance(S)
        assert not S & c3, t
    c6=prefixes(6)
    assert len(c6)==351
    H={p for p in c6 if p[1]==(1,0)}
    N=c6-H
    assert len(H)==37
    S=c6
    for t in range(1,17):
        S=advance(S)
        N=advance(N)
        inter=S&c6
        print(t,len(S),len(inter),len(N&c6))
        if t==12:
            assert inter=={((1,1),(1,1),(0,0),(0,0),(0,0),(0,0)),
                           ((1,1),(1,1),(0,0),(0,0),(0,0),(1,0))}
            assert not N&c6
        else:
            assert not inter
    print("PASS: width >=6 gap >=12; width >=12 no two successive gaps <=16")
if __name__=="__main__":
    verify()
