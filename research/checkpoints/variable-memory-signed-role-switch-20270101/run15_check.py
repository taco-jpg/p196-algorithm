#!/usr/bin/env python3
"""Selected exact original-decimal checks, not a search or Lean proof."""

def val(a): return sum(x*10**i for i,x in enumerate(a))
def digs(n): return list(map(int,str(n)[::-1]))
def rev(n): return int(str(n)[::-1])
def T(n): return n+rev(n)
def norm(raw):
    d=[]; c=[]; v=0
    for x in raw:
        v,r=divmod(x+v,10); d.append(r); c.append(v)
    assert v==0
    return d,c

def transfer(H,r,eps):
    h=digs(H); L=len(h)+r; N=(10**r+eps)*H; l=len(digs(N)); K=max(L,l)
    raw=[0]*K
    for i,x in enumerate(h): raw[i]+=eps*x; raw[i+r]+=x
    d,c=norm(raw); assert val(d)==N and c[-1]==0
    E=val(c[::-1])//10
    S=10**(K-l)*H+eps*10**(K-L)*rev(H)
    assert 10**(K-l)*T(N)==(10**r+eps)*S-99*E
    return c,E,S

def instance(s,style):
    R=10**s; M=10*R+1; L=3*s-2; p=[None]*(2*s-3)
    for j in range(s-3):
        b=s-4-j
        if j>b: continue
        if j==0: a,c=10,1
        elif j==1: a,c=9,7
        elif j==2: a,c=5,6
        elif j%2: a,c=8,8
        else: a=3+(j+style)%6; c=11-a
        p[j]=p[-1-j]=a; p[b]=p[-1-b]=c
    p[s-3:s]=[7,11,7]
    q=[0]*L
    for i,a in enumerate(p): q[i]+=a; q[i+s+1]+=a
    assert q==q[::-1] and all(0<=x<=18 for x in q)
    e=[int(j%2==1 and j<=s-5) for j in range(s)]
    t=[9+10*e[j]-e[j-1] for j in range(s)]
    d=[None]*L
    for j in range(s):
        b=(L-1-j)%s
        if j>b: continue
        inds=list(range(j,L,s)); a=[max(0,q[i]-9) for i in inds]; hi=[min(9,q[i]) for i in inds]
        for k in range(len(a)): a[k]+=min(t[j]-sum(a),hi[k]-a[k])
        assert sum(a)==t[j]
        for i,x in zip(inds,a): d[i]=x; d[L-1-i]=q[i]-x
    assert [sum(d[j::s]) for j in range(s)]==t
    assert [d[i]+d[-1-i] for i in range(L)]==q
    n=val(d); d2=d[:]
    for i,delta in [(2,-1),(s+2,1),(L-3,1),(L-3-s,-1)]: d2[i]+=delta
    assert all(0<=x<=9 for x in d2)
    m=val(d2); Y=val(q); P=val(p); Z=T(Y)
    assert Y==M*P and len(str(Y))==L+1 and len(str(P))==2*s-2
    assert str(n).startswith('103') and str(m).startswith('104') and str(Y).startswith('1095')
    assert (m-n)//(R-1)==100+10**(2*s-5)
    assert n%(R-1)==m%(R-1)==0 and (m//(R-1)-n//(R-1))%9==2
    assert n%M or m%M
    for a in (n,m):
        H=a//(R-1); assert len(str(a))==L and len(str(H))==2*s-2 and P>H
        assert T(a)==Y and a!=rev(a)
        c,E,S=transfer(H,s,-1)
        assert c==[-1]*s+[-x for x in e[:s-2]]+[0]*(s-0)  # K=3s-2
        assert (99*10*E+11*S)%M==0
        assert Y%(R-1)!=0
    cs=[int(x>=10) for x in q]; _,C=norm(q+[0]); assert C[:-1]==[x+(i==1) for i,x in enumerate(cs)]
    W=val([x-9*c for x,c in zip(q,cs)]); assert W==rev(W)
    assert Z==11*W-99*10**(L-2)
    E=val(C[:-1][::-1]); assert (E+sum(10**i for i in range(1,s-6)))%M==0
    assert Z%M!=0 and len(str(Z))==L+1 and str(Z).startswith('11') and str(Z).endswith('01')
    transfer(P,s+1,1)
    assert all(x!=rev(x) for x in (Y,Z))
    print(f's={s}, style={style}: width {L}->{L+1}, both quotients grow strictly, {sum(e)} overlap spikes, mod9 alias and exact recentered exit PASS')

for s,style in [(10,0),(14,1),(22,4),(42,2),(82,5)]: instance(s,style)
