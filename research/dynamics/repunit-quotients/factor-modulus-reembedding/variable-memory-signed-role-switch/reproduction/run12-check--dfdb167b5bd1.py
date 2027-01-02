#!/usr/bin/env python3
"""Selected exact integer checks for the symbolic dense-spike sign switch."""
def val(a): return sum(x*10**i for i,x in enumerate(a))
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def norm(raw):
    c=0; d=[]; carries=[]
    for x in raw:
        c,y=divmod(x+c,10); d.append(y); carries.append(c)
    assert c==0
    return d,carries

def check(s,mode):
    assert s>=10 and s%4==2
    R=10**s; L=3*s-2; r=s+1; B=100*R; D=10**(s-4)
    p=[0]*(2*s-3)
    for j in range(s-3):
        b=s-4-j
        if j>b: continue
        if j%2: p[j]=p[b]=9
        else:
            assert j!=b
            p[j]=4 if j==0 else (1+(j+mode)%8)
            p[b]=9-p[j]
    p[s-3:s]=[9]*3; p[s:]=p[:s-3][::-1]
    assert p==p[::-1] and p[0]==4
    P=val(p)
    q=[(p[i] if i<len(p) else 0)+(p[i-r] if 0<=i-r<len(p) else 0) for i in range(L)]
    assert q==q[::-1] and max(q)<=18
    e=[int(j%2==1 and j<=s-5) for j in range(s)]
    t=[9+10*e[j]-e[j-1] for j in range(s)]
    a=[None]*L
    # Explicit endpoint allocation permits the mod-9 alias perturbation.
    for i,d in zip((0,s,2*s),(3,1,5)):
        a[i]=d; a[L-1-i]=q[i]-d
    for j in range(1,s):
        b=(L-1-j)%s
        if j>b: continue
        ix=list(range(j,L,s)); lo=[max(0,q[i]-9) for i in ix]; hi=[min(9,q[i]) for i in ix]
        assert sum(lo)<=t[j]<=sum(hi)
        extra=t[j]-sum(lo)
        for i,l,h in zip(ix,lo,hi):
            d=l+min(h-l,extra); extra-=d-l; a[i]=d; a[L-1-i]=q[i]-d
        assert extra==0
    alias=a.copy()
    for i,d in [(0,-1),(s,1),(L-1,1),(L-1-s,-1)]: alias[i]+=d
    n,m=val(a),val(alias); Y=(10*R+1)*P; Z=step(Y)
    assert all(0<=d<=9 for d in a+alias)
    assert all(len(str(x))==L for x in (n,m,Y,Z))
    assert all(x!=rev(x) for x in (n,m,Y,Z))
    assert step(n)==step(m)==Y==val(q)
    assert n%(R-1)==m%(R-1)==0 and Y%(R-1)!=0
    assert n%(10*R+1)!=0 or m%(10*R+1)!=0
    assert (m-n)//(R-1)==1+10**(L-1-s)
    assert (m//(R-1)-n//(R-1))%9==2
    for x,ds in [(n,a),(m,alias)]:
        H=x//(R-1); h=list(map(int,str(H)[::-1])); assert len(h)==2*s-2
        raw=[(h[i-s] if s<=i<len(h)+s else 0)-(h[i] if i<len(h) else 0) for i in range(L)]
        actual,c=norm(raw); assert actual==ds
        assert c==[-1]*s+[-v for v in e]+[0]*(s-2)
        E=val(c[::-1])//10; assert step(x)==(R-1)*(H-rev(H))-99*E
        assert (99*10*E+11*(H-rev(H)))%(10*R+1)==0
    d,c=norm(q); assert val(d)==Y
    assert c==[0]*r+[1]*(s-4)+[0]*(s+1)
    E=R*(D-1)//9
    assert E==val(c[::-1])//10 and Z==2*Y-99*E
    assert all(Z%f!=0 for f in (10*R+1,B-1,B+1))
    print(f's={s}, mode={mode}, spikes={sum(e)}, exact physical switch, aliases, three safe rows, next +/- increment excluded: PASS')

for s,mode in [(10,0),(14,3),(22,7),(42,2),(82,5)]: check(s,mode)
