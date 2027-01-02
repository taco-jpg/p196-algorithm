#!/usr/bin/env python3
"""Representative checks of short-overlap plus retention and first full spill; no census."""
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def val(d): return sum(v*10**i for i,v in enumerate(d))
def padded_rev(n,w): return int(str(n).zfill(w)[::-1])
def normal(r,H):
    a=list(map(int,str(H)[::-1])); h=len(a); raw=[0]*(h+r)
    for i,d in enumerate(a): raw[i]+=d; raw[i+r]+=d
    c=0; C=[]; d=[]
    for v in raw:
        c,o=divmod(v+c,10); C.append(c); d.append(o)
    if c: d.append(c); C.append(0)
    n=val(d); E=val(C[::-1])//10
    assert n==(10**r+1)*H and len(d)==len(str(n))
    assert step(n)==(10**r+1)*(H+10**(len(d)-len(raw))*rev(H))-99*E
    return n,C,E
for r in (3,4,7,12,31):
    R=10**r; M=R+1
    for h in (r+1,2*r-1,2*r):
        # Low constant tape: no carries. Dense all-nine tape: full spill at h=2r only.
        for H in (int('1'*h),10**h-1,int('8'+'9'*(h-2)+'7')):
            n,C,E=normal(r,H)
            special=h==2*r and H//R==R-1 and H%10!=0
            assert (step(n)%M==0)==(not any(C) or special)
            if special: assert E==(R*R-1)//9
    for B in (1,2, R//10+7, R-1, int('8'*r)):
        H=R*R-R+B; n,C,E=normal(r,H)
        assert n==R**3+(B-1)*R+B and E==(R*R-1)//9
        H1=R*R+(10*padded_rev(B,r)-2)*R+B+1
        w=step(n)
        assert w==M*H1 and len(str(H1)) in (2*r+1,2*r+2)
        assert w%(10*R-1)!=0 and w%(10*R+1)!=0
        assert (n==rev(n))==(B==1)
    print(f'r={r}: no-carry, short spill, full spill, exact quotient and +/-1 exclusion PASS')
    for B in (2,12,R//10+2,int('1'*(r-1)+'2'),int('8'*r),int('2'*(r-1)+'8')):
        n=M*(R*R-R+B); z=step(n); H1=z//M
        assert len(str(H1))==2*r+1
        n1,C1,E1=normal(r,H1); assert n1==z and len(str(z))==3*r+1
        b=list(map(int,str(B).zfill(r)[::-1])); v=r-len(str(B))
        criterion=all(b[i]+b[r-i]<=9 for i in range(1,r))
        assert (step(z)%M==0)==criterion==(z==rev(z))
        if criterion: assert E1==M*(R-10**(r-1-v))//9
    print(f'r={r}: safe second retention impossible on units 1..8 branch, six representatives PASS')
