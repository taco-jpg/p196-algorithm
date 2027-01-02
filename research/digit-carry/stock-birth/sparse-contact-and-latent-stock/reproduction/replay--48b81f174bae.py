#!/usr/bin/env python3
"""Exact ordinary-decimal replay; symbolic insertion certificate; not all-time closure."""
from itertools import product
from random import Random
A=(16,16); P=(1,1,0,7,18,18)
CAL='GFGFGFFGFGFG'

def raw(q,c): return q+(() if c is None else (c,))+q[::-1]
def fold(w): return w[:len(w)//2],w[len(w)//2] if len(w)%2 else None
def carries(w):
    c=[0]
    for x in w: c.append((x+c[-1])//10)
    return c

def step(w):
    c=carries(w); d=[(x+c[i])%10 for i,x in enumerate(w)]
    if c[-1]: d.append(c[-1])
    assert d[-1]>0
    n=int(''.join(map(str,d[::-1])))
    return tuple(x+y for x,y in zip(d,d[::-1])),c[-1],n

def realize(q,c):
    l=tuple(min(9,x) for x in q); r=tuple(max(0,x-9) for x in q)
    return int(''.join(map(str,l+(() if c is None else (c//2,))+r[::-1])))
def rev(n): return int(str(n)[::-1])
def orbit(q,c,cal):
    w=raw(q,c); n=realize(q,c); assert n>0 and n!=rev(n)
    yield w,n
    for ch in cal:
        w,g,m=step(w); assert g==(ch=='G') and m==n+rev(n) and m!=rev(m)
        n=m; yield w,n

# Exact arbitrary-contact grammar. e_i = indicator of g_i=1, with missing neighbors false.
def join(ts,bs):
    out=ts[0]
    for b,t in zip(bs,ts[1:]): out+=b+t
    return out

def body(t,gs):
    r=len(gs)+1; e=(0,)+tuple(int(g==1) for g in gs)+(0,)
    if t<=2:
        tile=((16,16),(7,14,7),(15,8,15))[t]
        return join([tile]*r,[(0,)*(g-int(t>0)) for g in gs])
    if t==3:
        return (6,)+join([(14,14)]*r,[(12,) if g==1 else (6,)+(0,)*(g-2)+(6,) for g in gs])+(6,)
    if t==4:
        return (13,)+join([(9+e[i],9+e[i+1]) for i in range(r)],[(6,) if g==1 else (13,)+(0,)*(g-2)+(13,) for g in gs])+(13,)
    v=(4,8,16)[t-5]; m=(1,2,5)[t-5]
    bridges=[]
    for g in gs:
        if g==1: bridges.append(((7,7),(14,14),(9,9))[t-5])
        elif g==2: bridges.append(((4,8,4),(8,16,8),(17,12,17))[t-5])
        else: bridges.append((v,v)+(0,)*(g-3)+(v,v))
    return (v,v)+join([(m*(e[i]+e[i+1]),) for i in range(r)],bridges)+(v,v)

# Fixed terminal; entries: remaining zero-gap offset, folded suffix, true center.
TAIL=[(0,(4,4),0),(-1,(4,8,4),None),(-1,(8,16,8),None),(-2,(8,15,15),16),(-2,(17,11,12),14),(-3,(8,10,5,8),None),(-3,(17,0,11,16),None),(-4,(1,14,2,3,14),None),(-5,(1,6,7,5,8),10),(-6,(2,12,14,10,17),0),(-7,(2,5,8,6,9,8),None),(-7,(4,10,16,12,18,16),None),(-8,(4,5,8,10,12,16),14)]

def contact(gs,b):
    assert b>=6 and all(g>=1 for g in gs)
    for t,(w,n) in enumerate(orbit(body(0,gs)+(0,)*b+(4,4),0,CAL[:7])):
        j,s,c=TAIL[t]; assert w==raw(body(t,gs)+(0,)*(b+j)+s,c)
    return n

# Zero-gap separation leaves the exterior and actual terminal identical to the single-tile row.
HEAD=[body(t,()) for t in range(8)]+[(7,14,7,7,14,7),(15,8,15,15,8,15),(6,14,14,12,14,14,6),(13,9,10,6,10,9,13),(4,4,1,7,7,1,4,4)]
# Table (left edge, run symbol, run offset relative to 6*k, right edge, total block length offset).
LAT={9:((16,15,15,8,12,18,18,8),9,-9,(16,9,2,4,13,8),5),10:((7,13,12,14,11,12,18,17,18),9,-10,(6,6,12,6,8,12,8),6),11:((15,7,6,10,4,6,18,16,17),9,-10,(13,13,4,13,17,4,17),6),12:((6,13,13,7,5,10,15,16,15,8),0,-11,(4,8,8,8,12,12,12,8),7)}

def latent_block(t,k):
    l,x,d,r,L=LAT[t]; B=l+(x,)*(6*k+d)+r; assert len(B)==6*k+L; return B

def latent(a,ks,gs,b):
    assert len(gs)==len(ks)-1 and min(a,b,*gs)>=40 and min(ks)>=8
    q=A+(0,)*a+join([P*k for k in ks],[(0,)*g for g in gs])+(0,)*b+(4,4)
    for t,(w,n) in enumerate(orbit(q,0,CAL)):
        if t not in LAT: continue
        j,s,c=TAIL[t]; blocks=[latent_block(t,k) for k in ks]; D=LAT[t][-1]
        # The block starts at its original absolute index. Right terminal shifts as in the base row.
        # At these ages the last outer zero stock has an extra loss from the latent packet.
        rb={9:-6,10:-7,11:-7,12:-8}[t]
        left=A.__len__()+a-len(HEAD[t])
        expected=HEAD[t]+(0,)*left+join(blocks,[(0,)*(g-D) for g in gs])+(0,)*(b+rb)+s
        assert w==raw(expected,c),(t,fold(w),expected)
        if t in (9,10,11):
            N=len(w); cs=carries(w); i=2+a; L,x,d,R,D=LAT[t]
            for h,k in enumerate(ks):
                u=i+len(L); v=u+6*k+d
                expected_ports={9:(0,1),10:(1,0),11:(1,1)}[t]
                assert (cs[u],cs[N-u])==(cs[v],cs[N-v])==expected_ports
                if h<len(gs):i+=6*k+gs[h]
    return n

# Insertion at a fixed cut in the folded row. The two real carry streams agree at its
# two endpoints; the preceding and final backward-normalized digit agree too.
# This proves a period can be inserted any number of times, including its reflected copy.
def insertion_certificate():
    i=2+40+24; rows=list(orbit(A+(0,)*40+P*8+(0,)*40+(4,4),0,CAL))
    answer=[]
    for t,(w,n) in enumerate(rows):
        q,z=fold(w); N=len(w); cs=carries(w); W=q[i:i+6]; assert q[i-6:i]==W
        a,b=cs[i],cs[N-i]; assert (a,b)==(cs[i+6],cs[N-i-6])
        h=lambda j:(q[j]+cs[N-j-1])%10
        assert h(i-1)==h(i+5)
        answer.append((t,W,(a,b),h(i-1)))
        if t<len(CAL):
            q1,z1=fold(rows[t+1][0]); wi=raw(q[:i]+W+q[i:],z)
            y,g,_=step(wi); assert y==raw(q1[:i]+q1[i:i+6]+q1[i:],z1)
    return answer

def main():
    rng=Random(1114); nc=nl=0
    for r in range(1,6):
        for gs in product(range(1,6),repeat=r-1):contact(gs,8);nc+=1
    for _ in range(100):contact(tuple(rng.randrange(1,40) for _ in range(rng.randrange(0,16))),rng.randrange(6,60));nc+=1
    for _ in range(60):
        r=rng.randrange(1,5);latent(rng.randrange(40,61),tuple(rng.randrange(8,17) for _ in range(r)),tuple(rng.randrange(40,66) for _ in range(r-1)),rng.randrange(40,61));nl+=1
    print('PASS contact',nc,'families',nc*7,'clocks; latent',nl,'families',nl*12,'clocks')
    print('Insertion certificate: t, six-cell period, true cut ports, backward digit')
    for row in insertion_certificate():print(*row)
if __name__=='__main__':main()
