#!/usr/bin/env python3
"""Selected exact original integer checks, not a seed search."""
def val(a): return sum(d*10**i for i,d in enumerate(a))
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def raw(n):
    a=list(map(int,str(n)[::-1])); return [x+y for x,y in zip(a,a[::-1])]
def check(s,mode):
    L=3*s-2; h=L//2
    p=[0]*(2*s-3)
    for j in range(s-3):
        b=s-4-j
        if j>b: continue
        if j%2: p[j]=p[b]=9
        else:
            p[j]=4 if j==0 else 1+(j+mode)%8
            p[b]=9-p[j]
    p[s-3:s]=[9]*3; p[s:]=p[:s-3][::-1]
    Y=(10**(s+1)+1)*val(p); Z=step(Y); V=step(Z)
    q=raw(Z); old=raw(Y)
    assert len(str(Y))==len(str(Z))==L and len(str(V))==L+1
    assert str(V)[0]=='1' and str(V)[-1]=='7'
    assert Y!=rev(Y) and Z!=rev(Z) and V!=rev(V)
    assert q[0]==17 and q[s]==3 and q[s+1] in (15,16)
    assert 1<=q[h-1]<=17 and old[h-1] in range(2,17,2)
    for j in range(1,s-4,2):
        assert q[j]==16+int(p[j-1]>=5)+int(p[j+1]>=5)
    for j in range(2,s-4,2):
        assert q[j]==2*((2*p[j]+1)%10) and q[j]%4==2
        if q[j]==2: assert p[j]==5
    for u in range(s+2,h+1):
        def mate(j):
            b=L-1-u-j
            assert L-2*u<=j<u and L-2*u<=b<u
            return b
        if u%2==0:
            b=mate(s); assert 19<=q[s]+q[b]<=21 and 13<=q[b]-q[s]<=15
        else:
            b=mate(s+1); assert 31<=q[s+1]+q[b]<=34
            b=mate(s); assert q[b]%4==2 and mate(s+1)==b-1
            assert abs(q[s]-q[b]) not in (0,1,8,9,10) or (q[b]==2 and q[b-1]>=17 and q[s+1]<=16)
    print(f's={s} mode={mode}: exact delayed raw geometry and all-stride witnesses PASS')
for s,mode in [(10,0),(14,3),(22,7),(42,2),(82,5)]: check(s,mode)
