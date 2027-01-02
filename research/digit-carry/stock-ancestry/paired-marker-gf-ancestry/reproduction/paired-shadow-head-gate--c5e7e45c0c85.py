#!/usr/bin/env python3
"""Exact short head obstruction for prior growth of paired GF ancestor G-shadow alias class.

All strict target G signed residues r admit raw aliases r,r+9 (overapprox).
Given F target x and source cut (l,h), next high H is fixed by parity,
and source q determined by choice of next low L. Physical carry gates exact.
Prior G signed shadow z decodes by tau(y-z), y-z in [-1,10].
No previous G+1/2/3F at p>=2, independent of remaining body/center.
"""
def finv(p,x):
    l,h=divmod(p,2);H=(x-l)%2
    for L in (0,1):
        a=x-l-H+10*h+10*L
        assert a%2==0
        q=a//2
        if 0<=q<=18 and (q+l)//10==L and (q+H)//10==h:yield q,2*L+H
def stack(ps,x):
    if not ps:yield x,()
    else:
        for y,p in finv(ps[0],x):
            for q,qs in stack(ps[1:],y):yield q,(p,)+qs
def tau(x):return 10 if x==-1 else -1 if x==10 else x
def run(h):
    X={((0,)*h,0)}
    counts=[]
    residues=[2,5,2,2,7,2,7,2]
    for i,r in enumerate(residues):
        Y=set()
        for ps,z in X:
            for x in ([11] if i==0 else [r,r+9]):
                for y,qs in stack(ps,x):
                    v=y-z
                    if -1<=v<=10:Y.add((qs,tau(v)))
        X=Y;counts.append(len(X))
        if not X:break
    assert not X
    return counts
if __name__=='__main__':
    results={h:run(h) for h in (1,2,3)}
    assert [len(results[h]) for h in (1,2,3)]==[7,2,3],results
    # Target head q0=11, its preceding F heads forced 5,2,1,
    # no further F from positive q0 to1; direct previous G can't emit11.
    # Therefore at p>=2 the target G-shadow alias has no earlier G at any age.
    print('PASS exact prior growth head gates',results)
