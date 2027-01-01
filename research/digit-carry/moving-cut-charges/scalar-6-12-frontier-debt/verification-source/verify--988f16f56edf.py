#!/usr/bin/env python3
"""Independent spatial frontier formulas and actual decimal integer controls.
No fixed temporal clock is imposed. Not a proof of a Lychrel number."""
from itertools import product
from random import Random


def advance(p, b):
    B, H = 18-b, int(b >= 10)
    q = list(p) + [b, b, b]
    a = [0]
    for x in q:
        a.append((x+a[-1])//10)
    h = [0]*(len(q)+1)
    h[-1] = H
    for i in range(len(q)-1, -1, -1):
        h[i] = (q[i]+h[i+1])//10
    g = h[0]
    u = [(x+a[i])%10 for i,x in enumerate(q)]
    v = [(x+h[i+1])%10 for i,x in enumerate(q)]
    out = [x+y for x,y in zip(u, v if g==0 else [1]+v[:-1])]
    while out and out[-1]==B:
        out.pop()
    return tuple(out), B, g, a[len(p)], a[max(0,len(p)-1)]


def stock_word(p,b,k,odd):
    assert k>=len(p)
    return tuple(p)+(b,)*(k-len(p))+((b,) if odd else ())


def realize(p,b,k,odd):
    q=stock_word(p,b,k,odd)
    # Deliberately unequal split on every interior 6/12 pair.
    d=[min(9,x) for x in q[:k]]
    d+=([b//2] if odd else [])
    d += [max(0,x-9) for x in reversed(q[:k])]
    assert d and d[0]>0
    return int(''.join(map(str,d)))


def folded(n):
    d=list(map(int,str(n)))
    return tuple(d[i]+d[-1-i] for i in range((len(d)+1)//2))


def revadd(n):
    return n+int(str(n)[::-1])


def frontier_check(p,b):
    p1,B,g,exitcarry,incoming=advance(p,b)
    H=int(b>=10)
    r=len(p)
    e=max((i+1 for i,x in enumerate(p) if (x-b)%9),default=0)
    z=r-e
    if g:
        assert len(p1)==e+1,(p,b,p1)
        assert p1 and (p1[-1]-B)%9!=0
        D=B//2
        assert D-1<=p1[-1]<=D+10
    else:
        assert len(p1)==r+int(exitcarry!=H),(p,b,p1,exitcarry)
        if p1 and (p1[-1]-B)%9==0:
            assert p and len(p1)==len(p)
            assert (b,p[-1],incoming) in ((6,1,1),(12,17,0))
    # Exact alternating and mass charge identities, with real carry ports.
    q=list(p)+[b,b,b]; a=[0]; h=[0]*(len(q)+1); h[-1]=H
    for x in q:a.append((x+a[-1])//10)
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    P=sum((-1)**i*(x-b) for i,x in enumerate(p))
    P1=sum((-1)**i*(x-B) for i,x in enumerate(p1))
    L=sum((-1)**i*(x-H) for i,x in enumerate(a)); R=sum((-1)**i*(x-H) for i,x in enumerate(h))
    assert P1==(-B//2+11*(L+R+H) if g else 2*P+11*(L-R)+9*H)
    K=sum(x-H for x in a[1:])+sum(x-H for x in h[:-1])
    assert sum(x-B for x in p1)==2*sum(x-b for x in p)-9*K-g*(B//2)
    if g and 9 not in p:
        assert P1==-B//2
        w=list(p1)+[B,B,B]; f=[]; prev=0
        for x in w:
            prev=x-prev;f.append(prev)
        assert 1<=f[0]<=9 and all(0<=x<=9 for x in f)
        assert f[-2:]==[B//2,B//2]
        root=tuple([f[0]+9]+[x if x<9 else 18 for x in f[1:len(p1)]])
        while root and root[-1]==b:root=root[:-1]
        # The arbitrary alternative sharp representative must land in the same target.
        assert advance(root,b)[:3]==(p1,B,1)
    return p1,B,g,z,exitcarry


def integer_check(p,b,k,odd):
    n=realize(p,b,k,odd)
    p1,B,g,z,exitcarry=frontier_check(p,b)
    n1=revadd(n)
    N=2*k+odd
    N1=N+g
    k1=N1//2
    if (not odd and k==len(p) and exitcarry!=int(b>=10)) or k1<len(p1):
        return False
    assert len(str(n1))==N1,(p,b,k,odd,n,n1)
    assert folded(n1)==stock_word(p1,B,k1,N1%2),(p,b,k,odd,n,n1,p1)
    # For positive reserve, exact next-palindrome classification.
    if k>len(p):
        safe=(b==12 or g==1 or any(x>=10 for x in p))
        assert (str(n1)!=str(n1)[::-1])==safe
        assert str(n)!=str(n)[::-1]
    return True


def main():
    all_prefix=all_controls=matched_minimal=0
    for b in (6,12):
        for r in range(4):
            for p in product(range(19), repeat=r):
                if p and (p[0]==0 or p[-1]==b):
                    continue
                all_prefix+=1
                frontier_check(p,b)
                for odd in (0,1):
                    assert integer_check(p,b,r+1,odd)
                    all_controls+=1
                    if r>0 and integer_check(p,b,r,odd):
                        matched_minimal+=1
    rng=Random(196)
    count=0; erasures=0; exact_two_f=0; two_f_erasures=0
    for _ in range(500):
        b=rng.choice((6,12));p=(rng.randrange(1,19),)+tuple(rng.randrange(19) for _ in range(rng.randrange(0,13)))
        while p and p[-1]==b:p=p[:-1]
        since_g=None; history=[]
        for _ in range(100):
            p1,B,g,z,exitcarry=frontier_check(p,b)
            if g:
                if z:
                    erasures+=1
                    assert since_g is None or since_g>=2
                    if since_g==2:
                        two_f_erasures+=1
                        # history[-2] is the state immediately after the preceding growth.
                        old,oldb=history[-2]
                        old_step=advance(old,oldb)
                        mid,midb=history[-1]
                        mid_step=advance(mid,midb)
                        assert len(old)==len(mid)==len(p)
                        assert (oldb,old[-1],old_step[4],mid_step[4]) in ((6,8,1,0),(12,10,0,1))
                if since_g==2:exact_two_f+=1
                since_g=0
            elif since_g is not None:
                since_g+=1
            history.append((p,b))
            p,b=p1,B;count+=1
    print(f'exhaustive canonical prefixes (length 0..3): {all_prefix}')
    print(f'actual decimal integer checks with reserve (both parities): {all_controls}')
    print(f'additional matching zero-pair-reserve integer controls: {matched_minimal}')
    print(f'random deterministic trajectory edges: {count}; erasing growth edges: {erasures}')
    print(f'growth edges after exactly two F: {exact_two_f}; erasing: {two_f_erasures}')
    print('PASS: all assertions; finite controls only')

if __name__=='__main__':main()
