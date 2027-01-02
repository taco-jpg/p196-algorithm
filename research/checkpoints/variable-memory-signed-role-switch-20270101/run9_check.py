#!/usr/bin/env python3
"""Representative checks of the symbolic run9 obstruction. No seed/candidate search."""
def rev(n):
    return int(str(n)[::-1])
def T(n):
    return n + rev(n)
def digits(n):
    return list(map(int, str(n)[::-1]))
def val(ds):
    return sum(x*10**i for i,x in enumerate(ds))
def raw(n):
    a=digits(n)
    return [x+y for x,y in zip(a,a[::-1])]
def carry(ds):
    c=0; out=[]
    for x in ds:
        c=(x+c)//10; out.append(c)
    return out

def mixed(w):
    l=len(w)//2; r=2*l+1; R=10**r; M=R+1; Q=10*R-1
    assert w[-1]==1 and all(0<=w[i]<=7 and w[i]+w[2*l-2-i]==7 for i in range(0,2*l,2))
    assert all(0<=w[i]<=2 and w[i]+w[2*l-2-i]==2 for i in range(1,2*l-1,2))
    W=val(w); v=rev(W); vpad=val(w[::-1]); assert v==vpad
    assert 11*(10*W+v)==19*(R//10-1)
    P=R**2+(10*v+7)*R+10*W+1
    n=M*(R*R-R+10*W+9); y=T(T(n)); assert y==11*M*P and y%Q==0
    a=digits(P); b=[0]*(len(a)+r+1)
    for i,d in enumerate(a):
        b[i]+=d;b[i+r]+=d
    s=[b[i]+(b[i-1] if i else 0) for i in range(len(b))]; assert s==s[::-1] and val(s)==y
    c=carry(s); assert all(c[i]==0 for i in range(len(c)) if not r+1<=i<=2*r+1)
    assert s[2*r+1]==9 and c[2*r+1]==c[2*r]
    mono=(w[0]>=1 and all(w[i]==1 for i in range(1,2*l,2)) and all(w[i]<=w[i+2] for i in range(0,2*l-2,2)))
    assert (T(y)%Q==0 and y!=rev(y))==mono
    assert (T(y)%Q==0)==(not any(c) or all(c[r+1:2*r+2]))

for l in (2,4,6,10,20,40):
    X=10**l;R=10*X*X;Q=10*R-1
    w=[(1 if i<l else 6) if i%2==0 else 1 for i in range(2*l)]
    W=val(w); n=(R+1)*(R**2-R+10*W+9)
    f=n
    for _ in range(4):
        f=T(f)
    assert f==Q*((4400*X**4+1010*X**3+781*X**2+101*X+44)//9)
    g=T(f); q=raw(g); L=6*l+5; h=3*l+2
    assert len(str(g))==L and q[h]==0 and q[h-1]==4 and q[0]==17
    assert all(13<=q[b]<=17 for b in range(l))
    assert str(T(g))[0]=='1' and T(g)%10==7 and len(str(T(g)))==L+1
    if l>=6:
        bs=lambda n: [str(n)[:-6*l]]+[str(n)[-k*l:-(k-1)*l or None] for k in range(6,0,-1)]
        assert bs(f)==['48888','8'*(l-6)+'900111','1'*(l-4)+'9300','0'*(l-4)+'1010','0'*(l-3)+'402','1'*(l-3)+'099','8'*(l-1)+'4']
        assert bs(rev(f))==['48888','8'*(l-5)+'99011','1'*(l-5)+'20400','0'*(l-4)+'1010','0'*(l-3)+'391','1'*(l-2)+'00','9'+'8'*(l-2)+'4']
        assert bs(g)==['97777','7'*(l-5)+'99122','2'*(l-5)+'39700','0'*(l-4)+'2020','0'*(l-3)+'793','2'*(l-2)+'00','8'+'7'*(l-3)+'68']
    # Witness the derived central residue identity at symbolic boundary and interior choices, not a candidate search.
    for s in set([2*l+3, h, (2*l+3+h)//2]):
        b=h-s
        assert 0<=b<l and q[b]==q[b+2*s] and q[b+s]==0
        assert q[b] not in {10*a-bb for a in range(3) for bb in range(3)}
        assert q[b] not in {10*a-bb for a in (-1,0,1) for bb in (-1,0,1)}
    s=h+1;j=h-1
    assert q[j]+q[j+s]==21 and q[j]-q[j+s]==-13
    for s in (h+2,L):
        assert L-s<=h-1<s and q[h-1]==4
    mixed(w)
    # One nonmonotone even stock and one nonconstant odd stock satisfying the same shifted sums.
    w2=w[:];w2[0]=6;w2[2*l-2]=1;mixed(w2)
    if l>=4:
        w3=w[:];w3[1]=0;w3[2*l-3]=2;mixed(w3)
    print(f'l={l}: exceptional physical exit, all-width witness formulas, selected shifted-payload tests PASS')
