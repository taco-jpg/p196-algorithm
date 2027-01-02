#!/usr/bin/env python3
"""Selected exact checks of the Run16 carry gate, not an existence proof."""
def val(a): return sum(x*10**i for i,x in enumerate(a))
def rev(n): return int(str(n)[::-1])
def T(n): return n+rev(n)
def carries(q):
    c=0; out=[]
    for x in q:
        c=(x+c)//10; out.append(c)
    return out

def fold(a,u): return [sum((-1)**k*x for k,x in enumerate(a[j::u])) for j in range(u)]

def inspect(s,a,expect_physical,expect_retention):
    u=s+1; L=3*s-2; h=(s-4)//2; M=10**u+1
    assert len(a)==s-3 and a[h]==8 and a[0]>=10
    assert all(a[j]+a[s-4-j]==(11 if j%2==0 else 16) for j in range(s-3))
    p=a+[7,11,7]+a[::-1];q=[0]*L
    for i,x in enumerate(p): q[i]+=x; q[i+u]+=x
    assert q==q[::-1] and all(0<=x<=18 for x in q)
    C=carries(q); E=val(C[::-1]); f=fold(C[::-1],u)
    Y=val(q);Z=T(Y)
    assert len(str(Y))==L+1 and C[0]==C[-1]==1
    assert Z==11*Y-99*E
    assert (Z%M==0)==(not any(f))==expect_retention
    e=[int(j%2==1 and j<=s-5) for j in range(s)]
    t=[9+10*e[j]-e[j-1] for j in range(s)]
    feasible=True
    for j in range(s):
        b=(L-1-j)%s; r=q[j::s]
        assert sum(r)==t[j]+t[b]
        feasible &= sum(max(0,x-9) for x in r)<=t[j]<=sum(min(9,x) for x in r)
    assert feasible==expect_physical
    if feasible:
        d=[None]*L
        for j in range(s):
            b=(L-1-j)%s
            if j>b: continue
            inds=list(range(j,L,s));lo=[max(0,q[i]-9) for i in inds];hi=[min(9,q[i]) for i in inds]
            for k in range(len(lo)): lo[k]+=min(t[j]-sum(lo),hi[k]-lo[k])
            assert sum(lo)==t[j]
            for i,x in zip(inds,lo): d[i]=x;d[L-1-i]=q[i]-x
        n=val(d);assert len(str(n))==L and n%(10**s-1)==0 and T(n)==Y
    else:
        assert sum(min(9,x) for x in q[h::s])==18<t[h]
    print(f's={s}: physical={feasible}, positive retention={Z%M==0}, exact recentered exit and folded gate PASS')

for s in (10,14,22,42,82):
    h=(s-4)//2
    a=[None]*(s-3)
    for j in range(h):
        a[j]=10 if j==0 else 9 if j==1 else 5 if j==2 else 8 if j%2 else 3+j%6
        a[-1-j]=(11 if j%2==0 else 16)-a[j]
    a[h]=8
    inspect(s,a,True,False)
    # All overlap pairs have exactly one coefficient 10. This is a
    # genuine positive-retaining integer Y, but no physical source with
    # the prescribed carry tape: the central odd residue has capacity18.
    a=[10]*h+[8]+[(11 if j%2==0 else 16)-10 for j in range(h+1,s-3)]
    inspect(s,a,False,True)
