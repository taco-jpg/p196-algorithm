#!/usr/bin/env python3
"""Exact local scalar mod-9 front and FG erasure controls. Not a cap search."""
from itertools import product
from random import Random


def phase(r):
    k = int(2*r >= 10)
    return k, 2*r-9*k


def step(q,r,l0,g):
    k,rp = phase(r)
    q = list(q)+[2*r]*3
    L = [l0]
    for v in q:
        L.append((v+L[-1])//10)
    H = [0]*len(q)+[k]
    for i in range(len(q)-1,-1,-1):
        H[i] = (q[i]+H[i+1])//10
    a = [v+L[i]-10*L[i+1] for i,v in enumerate(q)]
    b = [v+H[i+1]-10*H[i] for i,v in enumerate(q)]
    y = [x+z for x,z in zip(a,([1]+b[:-1]) if g else b)]
    assert all(0<=v<=9 for v in a+b)
    return y,L,H,a,b


def degree(q,r,mod=False):
    return max((i for i,v in enumerate(q)
                if ((v-2*r)%9 if mod else v-2*r)),default=-1)


def fg_erase(r,bits,gleft):
    k,rp = phase(r)
    k1,rpp = phase(rp)
    mid = [rpp+9*b for b in bits]
    gl = [gleft]+list(bits)
    gh = list(bits)+[k1]
    n = len(bits)
    fl,fh = [None]*n+[k], [None]*n+[k]
    q = [None]*n
    for i in range(n-1,-1,-1):
        e = mid[i]
        fl[i] = fh[i+1]^(e%2)
        fh[i] = fl[i+1]
        q[i] = (e-fl[i]-fh[i+1])//2+10*fl[i+1]
        assert 0<=q[i]<=18
    for i in range(n):
        a=q[i]+fl[i]-10*fl[i+1]
        b=q[i]+fh[i+1]-10*fh[i]
        assert 0<=a<=9 and 0<=b<=9 and a+b==mid[i]
        a=mid[i]+gl[i]-10*gl[i+1]
        b=mid[i]+gh[i+1]-10*gh[i]
        assert a==rpp+gl[i]-gl[i+1]
        assert b==rpp+gh[i+1]-gl[i+1]
        assert 0<=a<=9 and 0<=b<=9
        p=rpp+gh[i]-gl[i]
        assert p+a==2*rpp
    assert bits[-1]==k1
    assert gl[-1]==gh[-1]==k1
    return (fl[0],fh[0],gl[0],gh[0]),q,mid


def reset_trace(r,limit=4):
    q=[r]
    trace=[]
    for _ in range(limit):
        _,rp=phase(r)
        _,L,H,a,b=step(q,r,0,0)
        g=H[0]
        y,L,H,a,b=step(q,r,0,g)
        pal=a==([1]+b[:-1] if g else b)
        while y and y[-1]==2*rp:
            y.pop()
        trace.append((r,q,g,rp,y,pal))
        if pal:
            break
        q,r=y,rp
    return trace


def main():
    rng=Random(196)
    checks=growth=flats=retreats=0
    for r in range(1,9):
        k,rp=phase(r)
        cases=[[],[2*r],[rp],[rp+9]]
        cases += [[rng.randrange(19) for _ in range(rng.randrange(1,50))]
                  for _ in range(2500)]
        for q in cases:
            for l0 in (0,1):
                m=degree(q,r)
                d=degree(q,r,True)
                for g in (0,1):
                    y,L,H,a,b=step(q,r,l0,g)
                    # Generic local strip check ignores the exterior column
                    # when the proposed growth head is not physical.
                    if g:
                        assert max(degree(y,rp),0)==max(d+1,0)
                        if l0==0 and H[0]==1:
                            assert degree(y,rp)==d+1
                            growth+=1
                            retreats+=degree(y,rp)<m
                    else:
                        assert degree(y,rp) in (m,m+1) if m>=0 else degree(y,rp)<=0
                        flats+=1
                    checks+=1
    ports=0
    for r in range(1,9):
        k,rp=phase(r)
        k1,rpp=phase(rp)
        found={}
        for b in product(range(2),repeat=3):
            for l in (0,1):
                key,q,mid=fg_erase(r,(*b,k1),l)
                assert key not in found
                found[key]=(q,mid)
        assert len(found)==16
        ports+=len(found)
    print('local checks:',checks,'physical-growth-head controls:',growth,
          'flat controls:',flats,'strict front retreats:',retreats)
    print('FG four-port witnesses:',ports,'(16 per scalar phase)')
    for r in range(1,9):
        t=reset_trace(r)
        assert t[-1][-1] == (r!=8)
        print('reset',r,t)


if __name__=='__main__':
    main()
