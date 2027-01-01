#!/usr/bin/env python3
"""Exact integer replay of the 14-clock cross-family packet macro.
No claim of all-time closure; the uniform proof is in README.md.
"""
from itertools import product
from random import Random

CLOCKS = 'GFFFGFFFGFFFFG'
# (prefix, outer gap symbol, outer gap offset, first packet, bulk packet,
#  right cap, true center); interpacket and right-gap exponents decrease
# by the actual cumulative number of G steps.
A = (16,16,2,2)
T = [
 ((10,14,18,14,5,14,7,4),9,0,A,A,(16,),None),
 ((1,6,14,14,10,10,12,11,14),9,-1,(6,14,9,4,12),(6,14,9,4,12),(6,),14),
 ((2,13,9,10,2,2,6,4),9,0,(14,8,9,10,4),(14,8,9,10,4),(14,),8),
 ((5,7,0,1,5,4,12),9,1,(8,18,9,0,10),(8,18,9,0,10),(8,),18),
 ((10,14,0,2,10,9,4),9,1,(18,16,9,2,0),(18,16,9,2,0),(18,),16),
 ((1,6,5,2,3,0,14,14),9,0,(8,16,6,12,2,10),(8,16,6,12,2,10),(8,16),None),
 ((2,12,10,4,6,1),9,2,(18,12,14,4,6,0),(18,12,14,4,6,0),(18,13),None),
 ((5,5,1,9,12,3),9,2,(17,6,9,9,12,1),(17,6,9,9,12,1),(17,8),None),
 ((10,10,3,9,4,8),9,2,(14,14,9,9,4,4),(14,14,9,9,4,4),(14,17),None),
 ((1,2,4,12,13,12,18),9,1,(4,10,4,9,14,8,14),(4,10,4,9,14,8,14),(4,13),16),
 ((2,4,9,5,8,6,17),9,1,(10,0,10,9,8,18,8),(10,0,10,9,8,18,8),(10,7),14),
 ((4,8,18,10,16,13,15),0,1,(1,2,0,9,18,16,18),(0,2,0,9,18,16,18),(0,16),8),
 ((8,17,17,2,14,8,11,1),0,0,(2,4,1,9,17,14,17),(1,4,1,9,17,14,17),(2,12),18),
 ((17,15,15,6,8,18,2,3),0,0,(4,8,3,9,15,10,15),(3,8,3,9,15,10,15),(6,5),18),
 ((8,14,12,12,14,17,11,5,3),0,-1,(4,12,11,13,5,7,7,5),(13,11,11,13,5,7,7,5),(16,11,14),None),
]

def rev(n):
    return int(str(n)[::-1])

def full(q,c):
    return q+(() if c is None else (c,))+q[::-1]

def raw_of(n):
    d=tuple(map(int,str(n)))
    return tuple(x+y for x,y in zip(d,d[::-1]))

def folded(t,a,gaps,b):
    p,x,shift,u,v,s,c=T[t]
    G=CLOCKS[:t].count('G')
    assert a+shift>=1 and b-G>=1
    q=p+(x,)*(a+shift)+u
    for g in gaps:
        assert g-G>=1
        q+=(9,)*(g-G)+v
    return q+(9,)*(b-G)+s,c

def realize(q,c):
    # Left (most significant) digit min(q,9), right remainder. This
    # produces the stated folded raw coefficients, not their normalization.
    l=tuple(min(x,9) for x in q)
    r=tuple(max(x-9,0) for x in q)
    middle=() if c is None else (c//2,)
    return int(''.join(map(str,l+middle+r[::-1])))

def carry_image(w):
    d=[]; carries=[0]
    for x in w:
        v=x+carries[-1]
        d.append(v%10); carries.append(v//10)
    if carries[-1]: d.append(carries[-1])
    assert d[-1]>0
    n=int(''.join(map(str,d[::-1])))
    return n,tuple(x+y for x,y in zip(d,d[::-1])),carries[-1],carries

def verify(a,gaps,b):
    assert a>=2 and b>=5 and all(g>=5 for g in gaps)
    q,c=folded(0,a,gaps,b);n=realize(q,c);seed=n
    assert n>0 and n!=rev(n) and raw_of(n)==full(q,c)
    N=[n]
    for t,ch in enumerate(CLOCKS):
        w=full(*folded(t,a,gaps,b));wp=full(*folded(t+1,a,gaps,b))
        assert raw_of(n)==w
        n1,w1,G,cs=carry_image(w)
        assert n1==n+rev(n) and w1==wp and G==(ch=='G')
        assert n1!=rev(n1)
        assert len(str(n1))==len(str(n))+G
        # The right gap is neutral with opposite carry ports, and has
        # >=2 cells before every G. Check the actual full carry indices.
        p,x,shift,u,v,s,c=T[t]
        k=len(folded(t,a,gaps,b)[0])-len(s)-(b-CLOCKS[:t].count('G'))
        e=k+b-CLOCKS[:t].count('G')
        assert e-k>=2 and all(w[i]==9 for i in range(k,e))
        assert cs[k]+cs[len(w)-k]==1 and cs[e]+cs[len(w)-e]==1
        n=n1;N.append(n)
    return seed,N[-1],N

def local_ports(w,growth):
    """Isolated packet with opposite 9 on both sides. No head inference."""
    a=[int(w[0]<9)]; b=[0]*len(w)+[int(w[-1]<9)]
    for x in w:a.append((x+a[-1])//10)
    for i in range(len(w)-1,-1,-1):b[i]=(w[i]+b[i+1])//10
    assert a[0]+b[0]==a[-1]+b[-1]==1
    l=[(x+a[i])%10 for i,x in enumerate(w)]
    h=[(x+b[i+1])%10 for i,x in enumerate(w)]
    y=tuple(x+z for x,z in zip(l,h)) if not growth else (l[0]+9*a[0],)+tuple(l[i]+h[i-1] for i in range(1,len(w)))+(9*(1-a[-1])+h[-1],)
    # Exact localized signed charge identities (untrimmed interval).
    D=sum(x-9 for x in w); M=sum(x-9 for x in y)
    assert M==2*D-9*sum(a[j]+b[j]-1 for j in range(1,len(w)))+(20 if growth else 11)*(a[0]-a[-1])
    alt=lambda v:sum((-1)**i*(x-9) for i,x in enumerate(v))
    if growth:
        assert alt(y)==11*sum((-1)**j*(a[j]+b[j]-1) for j in range(1,len(w)))
    else:
        assert (alt(y)-2*alt(w))%11==0
    return y

def main():
    # Deterministic literal controls; the arbitrary-exponent result follows
    # from block-local carry proof, not from this finite test range.
    count=0
    for a,b in product(range(2,7),range(5,9)):
        for gaps in [(),(5,),(6,),(5,7),(8,5),(5,6,9),(5,5,5,5)]:
            verify(a,gaps,b);count+=1
    rng=Random(1961114)
    for _ in range(120):
        verify(rng.randint(2,50),tuple(rng.randint(5,40) for _ in range(rng.randrange(0,8))),rng.randint(5,50));count+=1
    # Independently validate packet charge laws over varied mixed species.
    samples=0
    for _ in range(20000):
        w=tuple(rng.randrange(19) for _ in range(rng.randrange(1,18)))
        if w[0]==9 or w[-1]==9:continue
        for growth in [False,True]:local_ports(w,growth);samples+=1
    seed,end,orbit=verify(2,(),5)
    print('PASS',count,'full integer families;',count*14,'ordinary clocks;',samples,'local charge checks')
    print('clock',CLOCKS,'G',CLOCKS.count('G'),'T',len(CLOCKS))
    print('seed',seed,'final',end)
    print('orbit',orbit)

if __name__=='__main__':main()
