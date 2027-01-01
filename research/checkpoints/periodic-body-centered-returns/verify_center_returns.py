"""Exact arithmetic replay of periodic centered suffixes (not Lean-checked).

Source semantics: lean/P196/FoldedCarryTransducer/Definitions.lean.
F = flat (overflow 0); G = growth (overflow 1).
All records are conditional on a true exterior Walk meeting the required
phase-specific port. No complete decimal seed or existence proof is claimed.

For each phase, a ring block is an exact closed carry walk from its entry
state to itself. Its emitted block is the next ring block. The local suffix
has the same entry state and a true Terminal. Therefore prepending any
number of complete ring blocks is valid, by induction on the number of blocks.
The checked temporal return is a positive integer number of full ring blocks
plus the initial suffix and actual center. Safety follows from a full ring
containing a coefficient >9 and one outside {0,11}, in every phase.
The missing hypothesis is a genuine exterior with temporal closure.

Each record: body (A=0,...,S=18), center (- means none), half-width mod p,
suffix replacement (- means empty), T. Starts at a flat phase.
"""
from collections import Counter

DATA = """IJK - 1 G 12
IKJ 8 0 E 12
JIK 8 1 E 12
JKI - 0 G 12
KIJ - 2 G 12
KJI 8 2 E 12
NNQ - 1 - 12
NQN - 0 - 12
QNN 16 0 - 12
SSS - 0 - 12
CCQQ - 1 - 16
CJQJ 2 0 - 16
CQQC - 0 - 16
IIKK - 1 - 16
IJKJ 8 0 - 16
IKKI - 0 - 16
JCJQ 2 1 - 16
JIJK 8 1 - 16
JKJI 10 1 - 16
JQJC 16 1 - 16
KIIK - 0 - 16
KJIJ 10 0 - 16
KKII - 1 - 16
QCCQ - 0 - 16
QJCJ 16 0 - 16
QQCC - 1 - 16
SSSS - 0 - 16
JFBRN - 2 H 20
FJNRB - 3 L 20
CHKKH 2 0 - 20
DDGMG - 1 - 60
DDKQK - 1 - 20
DGMGD - 0 - 60
DKQKD - 0 - 20
BFJNR - 4 L 20
FBRNJ - 1 H 20
GDDGM - 2 - 60
GGIOI - 1 - 20
GIOIG - 0 - 20
GLQQL 6 0 - 20
GMGDD 12 1 - 60
HCHKK 2 1 - 20
HHJQJ - 1 - 60
HJQJH - 0 - 60
HKKHC - 2 - 20
IGGIO - 2 - 20
IIIIK - 2 - 20
IIIKI - 1 - 20
IIKII - 0 - 20
IIKMK - 1 - 60
IILQL - 1 - 20
IIPOP - 1 - 20
IKIII 10 1 - 20
IKMKI - 0 - 60
ILQLI - 0 - 20
IOIGG 14 1 - 20
IPOPI - 0 - 20
RBFJN - 0 L 20
JHHJQ - 2 - 60
BRNJF - 0 H 20
JQJHH 16 1 - 60
KDDKQ - 2 - 20
KHCHK - 0 - 20
KIIII 10 0 - 20
KIIKM - 2 - 60
KKHCH - 1 - 20
KMKII 12 1 - 60
KQKDD 16 1 - 20
LGLQQ 6 1 - 20
LIILQ - 2 - 20
LQLII 16 1 - 20
LQQLG - 2 - 20
MGDDG 12 0 - 60
MKIIK 12 0 - 60
NRBFJ - 1 L 20
RNJFB - 4 H 20
OIGGI 14 0 - 20
OPIIP 14 0 - 20
PIIPO - 2 - 20
POPII 14 1 - 20
QJHHJ 16 0 - 60
QKDDK 16 0 - 20
QLGLQ - 0 - 20
QLIIL 16 0 - 20
QQLGL - 1 - 20
NJFBR - 3 H 20
JNRBF - 2 L 20
SSSSS - 0 - 20"""

def ring(q,g):
    p=len(q)
    assert any(x!=9 for x in q)
    def low(i):
        j=(i-1)%p
        while q[j]==9:j=(j-1)%p
        return q[j]//10
    def high(i):
        j=i%p
        while q[j]==9:j=(j+1)%p
        return q[j]//10
    def state(i):return (low(i),high(i),((q[(i-1)%p]+high(i))%10 if g else -1))
    out=[]
    for i,x in enumerate(q):
        l,h,d=state(i);L,H,D=state(i+1)
        assert L==(x+l)//10 and h==(x+H)//10
        assert D==((x+H)%10 if g else -1)
        out.append((x+l)%10+(d if g else (x+H)%10))
    return tuple(out),state(0)

def local(q,c,g,entry):
    l0,h0,d0=entry
    low=[l0]
    for x in q:low.append((x+low[-1])//10)
    h=[0]*(len(q)+1)
    h[-1]=low[-1] if c is None else (c+low[-1])//10
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    assert h[0]==h0
    assert c is None or (0<=c<=18 and c%2==0)
    out=[];d=d0
    for i,x in enumerate(q):
        assert 0<=x<=18 and h[i]==(x+h[i+1])//10
        out.append((x+low[i])%10+(d if g else (x+h[i+1])%10))
        d=(x+h[i+1])%10 if g else -1
    if not g:cn=None if c is None else 2*((c+low[-1])%10)
    elif c is None:cn=2*d
    else:out.append((c+low[-1])%10+d);cn=None
    return tuple(out),cn

def check(b,c,m,cap,T):
    p=len(b);b0=b;c0=c;m0=2*p+m
    q0=tuple(b[i%p] for i in range(m0-len(cap)))+tuple(cap)
    q=q0
    for t in range(T):
        g=t%2;bn,s=ring(b,g)
        assert any(x>9 for x in b) and any(x not in (0,11) for x in b)
        out,cnew=local(q,c,g,s)
        assert local(b+q,c,g,s)==(bn+out,cnew)
        q,c,b=out,cnew,bn
    assert b==b0 and c==c0 and len(q)>len(q0)
    gain=len(q)-len(q0);assert gain%p==0 and q==b0*(gain//p)+q0
    return gain

def records():
    def decode(s):return () if s=="-" else tuple(ord(x)-65 for x in s)
    for ln in DATA.splitlines():
        b,c,m,cap,T=ln.split()
        yield decode(b),None if c=="-" else int(c),int(m),decode(cap),int(T)

if __name__=="__main__":
    counts=Counter()
    for b,c,m,cap,T in records():
        gain=check(b,c,m,cap,T)
        counts[len(b),T,gain]+=1
    assert counts=={(3,12,3):10,(4,16,4):17,(5,20,5):46,(5,60,15):15}
    print("exact conditional center-return certificates:",sum(counts.values()))
    for k,v in sorted(counts.items()):print(k,v)
