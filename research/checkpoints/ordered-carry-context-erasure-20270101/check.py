#!/usr/bin/env python3
"""Exact ordinary-integer controls for ordered carry-context erasure."""
from itertools import product

def realize(q,c=None):
    h=[min(9,x) for x in q]
    l=[x-y for x,y in zip(q,h)]
    return int(''.join(map(str,h+([] if c is None else [c//2])+l[::-1])))

def fold(n):
    d=list(map(int,str(n)))
    m=len(d)//2
    return tuple(d[i]+d[-1-i] for i in range(m)),None if len(d)%2==0 else 2*d[m]

def step(n):
    return n+int(str(n)[::-1])

def pal(n):
    s=str(n)
    return s==s[::-1]

def sign(q):
    return q>9 if q!=9 else None

def lift(s,t,sc=None,tc=None,extra=()):
    assert len(s)==len(t)>=2 and not s[0] and (any(s) or sc)
    assert (sc is None)==(tc is None)
    p=[(5 if t[0] else 1)]+[10*int(s[i])+5*int(t[i])+int(i in extra) for i in range(1,len(s))]
    c=None
    if sc is not None:
        c=10*int(sc)+((4 if s[-1] else 6) if tc else 0)
    n=realize(p,c);a=step(n);b=step(a);d=step(b)
    assert not pal(n) and not pal(a)
    for v,expected,expected_c in [(n,s,sc),(a,t,tc)]:
        q,center=fold(v)
        assert tuple(map(sign,q))==expected
        assert (center is None if expected_c is None else sign(center)==expected_c)
    assert len(str(n))==len(str(a))
    assert max(map(int,str(b)))<=4
    assert pal(d)
    return n,a,b,d

def main():
    count=0
    for m in range(2,8):
        for s in product((False,True),repeat=m):
            if s[0]:continue
            for t in product((False,True),repeat=m):
                for sc,tc in ((None,None),(False,False),(False,True),(True,False),(True,True)):
                    if not any(s) and not sc:continue
                    lift(s,t,sc,tc);count+=1
    assert count==53844
    print('ordered two-context exact integer controls',count)
    s=(False,True)+(False,)*12;t=(True,False)*7
    eligible=[i for i in range(1,len(s)-1) if int(s[i-1])+int(s[i+1])<=1]
    seen={}
    for j in range(9):
        path=lift(s,t,False,True,extra=eligible[:j])
        seen[path[0]%9]=path[1]%9
    assert len(seen)==9 and all(v==2*k%9 for k,v in seen.items())
    print('all residue lifts',sorted(seen.items()))
    path=[970004]
    for _ in range(9):path.append(step(path[-1]))
    assert all(not pal(x) for x in path[:-1]) and pal(path[-1])
    assert fold(path[1])==((4,11,7),0) and fold(path[2])==((9,2,15),0)
    assert path[-1]==5158778515
    print('G cone counterexample',path)

if __name__=='__main__':
    main()
