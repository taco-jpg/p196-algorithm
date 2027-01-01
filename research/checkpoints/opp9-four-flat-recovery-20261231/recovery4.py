"""Exact arithmetic audit for the seven-clock Opp9 return; no Lean claim."""
from itertools import product

MOTIF = [5, 3, 5, 4]
EXPECTED_CLOCK = [1,0,0,0,0,1,0]
# head, x-x0, y-y0, left tip, right tip, raw true center
EXPECTED = [(10,0,0,4,14,None),(1,1,0,14,4,16),
            (2,1,0,8,10,14),(4,1,0,18,0,10),
            (8,1,0,17,1,2),(16,1,0,14,4,6),
            (7,2,0,4,14,None),(15,1,1,14,4,None)]

def word(L,M):
    p=[10]+[0]*L+MOTIF
    return p+[9]*M+[18-z for z in p[::-1]]

def digits(q):
    hi=[min(9,z) for z in q]
    lo=[z-a for z,a in zip(q,hi)]
    return int(''.join(map(str,hi+lo[::-1])))

def fold(n):
    s=list(map(int,str(n)));m=len(s)//2
    return [s[i]+s[-1-i] for i in range(m)], 2*s[m] if len(s)%2 else None

def step(q,c):
    m=len(q);l=[0]*(m+1);h=[0]*(m+1);A=[];B=[0]*m
    for i,z in enumerate(q):
        l[i+1],a=divmod(z+l[i],10);A.append(a)
    if c is None:h[m]=l[m];C=None
    else:h[m],C=divmod(c+l[m],10)
    for i in range(m-1,-1,-1):h[i],B[i]=divmod(q[i]+h[i+1],10)
    g=h[0];D=[1]+B[:-1] if g else B
    o=[a+b for a,b in zip(A,D)]
    if not g:Cnew=None if C is None else 2*C
    elif C is None:Cnew=2*B[-1]
    else:o.append(C+B[-1]);Cnew=None
    return o,Cnew,g,l,h,A,B

def check_reference_loops():
    # Cuts are fixed in reference folded coordinates. At each source the
    # original (overflow,low,high,delay,started) state loops on its stock
    # symbol and emits precisely that symbol. Extra pair insertions preserve
    # parity and the entire true terminal path.
    L=M=24;q=word(L,M);c=None;x0=L+4;y0=x0+M+1
    cuts=[(13,0),(x0+1+M//2,9),(y0+4+L//2,18)]
    for t,g0 in enumerate(EXPECTED_CLOCK):
        o,cn,g,l,h,A,B=step(q,c);assert g==g0
        for i,z in cuts:
            assert q[i-1]==q[i]==z
            assert l[i+1]==l[i] and h[i+1]==h[i]
            if g:assert B[i]==B[i-1]
            assert o[i]==z
            # For the middle stock the two physical digits are distinct.
            if z==9:assert A[i]!=(B[i-1] if g else B[i])
        q,c=o,cn
    for i,z in cuts:assert q[i-1]==q[i]==z
    return len(cuts)*len(EXPECTED_CLOCK)

def audit(L,M):
    q=word(L,M);c=None;n=digits(q);x0=L+4;y0=x0+M+1;mid=x0+1+M//2
    for t,e in enumerate(EXPECTED):
        assert fold(n)==(q,c)
        assert str(n)!=str(n)[::-1]
        x=max(i for i in range(mid) if q[i]!=9)
        y=min(i for i in range(mid,len(q)) if q[i]!=9)
        assert (q[0],x-x0,y-y0,q[x],q[y],c)==e
        assert (q[x]<9<q[y]) or (q[y]<9<q[x])
        # normalized top [5,4] returns, while the next deeper cell changes.
        if t==0:assert q[x-2:x+1]==[3,5,4]
        if t==5:assert [18-z for z in q[x-1:x+1]]==[16,4]
        if t==7:
            assert [18-z for z in q[x-2:x+1]]==[11,5,4]
            break
        q,c,g,*_=step(q,c);assert g==EXPECTED_CLOCK[t]
        n+=int(str(n)[::-1])

def local_reset_lemma_audit():
    # Check the only local implication used in the proof: for a tip4 that
    # has just grown, the predecessor w is <=14, and a missed first flat
    # yields U<=9. Enumerate just the formula inputs, not caps or histories.
    def sign(q):return int(q>9)
    for p,l in product(range(19),range(2)):
        # G and complement at the low normalized tip4.
        # Actual low-in at tip = sign(p), or l through a nine.
        low=sign(p) if p!=9 else l
        w=18-(4+low)-(p%10 if p!=9 else 9)
        assert 4<=w<=14
        for a in range(2):
            if w+a<10:continue
            assert w>=9
            U=(w+a)%10+w%10
            assert 0<=U<=9
            # F2 tip is 0/1. If 1 then U=9 with both carries1, hence
            # predecessor becomes0 and F3 tip is3, not4.
            for b in range(2):
                L=int(U+b>=10)
                if L:assert U==9 and b==1 and (U+b)%10+(U+1)%10==0
    return 38

if __name__=='__main__':
    loops=check_reference_loops()
    for L,M in product(range(24,41),repeat=2):audit(L,M)
    local=local_reset_lemma_audit()
    print(f'OPP9_RECOVERY4_PASS: {loops} exact reference port loops; 289 finite seeds; 2023 integer steps; 2312 safe rows; {local} local G inputs')
