"""Exact inverse certificate for asymmetric P29 terminal source.
No width bound: arbitrary stock repeats handled by finite saturation.
State (l,h,d) is the unchanged carry port/delay, and center is actual digit.
"""
from itertools import product
from functools import lru_cache

P=(10,2,5,11,3,11,5,13,8,12,0,2,13,9,5,2,0,7,4,8,3,2,11,4,9,9,9,14,9)
B=(9,4,9,9,9,14,7,16,15,10,14,11,18,16,13,9,5,16,18,6,10,5,13,7,15,7,13,16,8)
C=(8,16,13,7,15,7,13,5,10,6,18,16,5,9,13,16,18,11,14,10,15,16,7,14,9,9,9,4,9)
D=(1,1,1,6)
F,G=0,1

def initial(g): return (0,g,1 if g else -1)

@lru_cache(None)
def inv(g,s,out,first):
    l,h,d=s
    ans=[]
    for q in range(int(first),19):
        low_next,lo=divmod(q+l,10)
        for high_next in range(2):
            high_out,hi=divmod(q+high_next,10)
            if high_out==h and lo+(d if g else hi)==out:
                ans.append((q,(low_next,high_next,hi if g else -1)))
    return tuple(ans)

@lru_cache(None)
def trans(calendar,s,out,first=False):
    if not calendar:return ((),)
    return tuple(t+(sn,) for q,sn in inv(calendar[-1],s[-1],out,first)
                 for t in trans(calendar[:-1],s[:-1],q,first))

def advance(cal,S,x,first=False):
    return frozenset(t for s in S for t in trans(cal,s,x,first))

def word(cal,S,W):
    for x in W:S=advance(cal,S,x)
    return S

def prefix(cal,W=P):
    S=advance(cal,{tuple(map(initial,cal))},W[0],True)
    return word(cal,S,W[1:])

def star(cal,S,W):
    rounds=0
    while True:
        T=S | word(cal,S,W)
        rounds+=1
        if T==S:return S,rounds
        S=T

def center_out(s):
    l,h,d=s[0]
    if l!=h:return None
    c=d
    for l,h,_ in s[1:]:
        h_out,c=divmod(2*c+l,10)
        if h_out!=h:return None
    return c

def main():
    prev=[()]
    for depth in range(1,5):
        allowed={cal:len(prefix(cal)) for cal in ((g,)+old for old in prev for g in (F,G))}
        print('depth',depth,allowed)
        prev=[cal for cal,n in allowed.items() if n]
    assert prev==[(G,F,F,F)]
    cal=prev[0];S=prefix(cal);assert len(S)==21
    S,k=star(cal,S,(9,));assert (len(S),k)==(130,8)
    S=word(cal,S,B);assert len(S)==3
    S,k=star(cal,S,(18,));assert (len(S),k)==(3,1)
    S=word(cal,S,C);assert len(S)==21
    S,k=star(cal,S,(9,));assert (len(S),k)==(130,8)
    S=word(cal,S,(15,));assert len(S)==98
    assert {center_out(s) for s in S}=={None,5}
    T=word(cal,S,D);assert len(T)==10
    assert all(center_out(s) is None for s in T)
    assert not word(cal,T,D)
    print('r=0: only possible center digit 5; r=1: no center; r>=2: empty even before terminal')
    U,k=star(cal,S,D);assert (len(U),k)==(108,2)
    assert not any(center_out(s)==1 for s in U)
    for u,v,w,r in product(range(2),range(2),range(2),range(22)):
        W=P+(9,)*u+B+(18,)*v+C+(9,)*w+(15,)+D*r
        mass=sum(W)+1
        alt=sum((-1)**i*x for i,x in enumerate(W))+(-1)**len(W)
        assert len(W)==88+u+v+w+4*r
        assert mass==860+9*u+18*v+9*w+9*r
        assert (alt%11==0)==(r%11==8)
    print('exact width, digit mass and mod11 return class checked')

if __name__=='__main__':main()
