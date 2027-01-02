"""Representative exact checks for Run13's analytic two-lane gap lemma; no seed/grid search."""
from itertools import product

def val(a): return sum(d*10**i for i,d in enumerate(a))
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def raw(n):
    a=list(map(int,str(n)[::-1])); return [x+y for x,y in zip(a,a[::-1])]

minus={10*c-p for c,p in product(range(3),repeat=2) if 0<=10*c-p<=18}
plus={10*c-p for c,p in product(range(-1,2),repeat=2) if -9<=10*c-p<=9}
assert minus=={0,8,9,10,18}
assert plus=={-9,-1,0,1,9}
ms={a+b for a,b in product(minus,repeat=2)}
pd={a-b for a,b in product(plus,repeat=2)}
assert ms=={0,8,9,10,16,17,18,19,20,26,27,28,36}
assert pd=={0,1,-1,2,-2,8,-8,9,-9,10,-10,18,-18}
assert 29 not in ms and 25 not in ms and -7 not in pd and -11 not in pd
for s in (10,14,22,42,82):
    h=(3*s-2)//2
    p=[0]*(2*s-3)
    for j in range(s-3):
        if j%2: p[j]=9
        elif j==0: p[j]=4
        elif j==s-4: p[j]=5
        elif j<(s-4)//2: p[j]=1+(j*7+s)%8
        else: p[j]=9-p[s-4-j]
    for j in range(s-3,s): p[j]=9
    for j in range(s-3): p[s+j]=p[s-4-j]
    assert p==p[::-1]
    Y=(10**(s+1)+1)*val(p); Z=step(Y); L=3*s-2
    q=raw(Y)
    assert len(str(Y))==len(str(Z))==L and str(Z)[0]=='9' and Z%10==8
    assert q[s:s+2]==[11,7] and q[0]==8 and 2<=q[h-1]<=16 and q[h-1]%2==0
    assert q==q[::-1] and q[h-1]==q[h]
    # Selected boundary representatives of the two parity cases, not a stride search.
    for u in {s+2,s+3,h,h-1}:
        if u<s+2: continue
        j=s+(u%2); b=L-1-u-j; d=L-2*u
        assert 1<=j<u and 1<=b<u and min(j,b)>=d
        assert q[b]==18
        assert q[j]+q[b] not in ms and q[j]-q[b] not in pd
    assert L-(h+1)==h-1 and h<h+1
    assert q[h-1] not in {0,1,18}
    print(f's={s}: true width, exact boundary sums, parity witnesses, central gap PASS')
