#!/usr/bin/env python3
"""Selected symbolic witnesses, original integer reversal, no grid search."""
def rev(n): return int(str(n)[::-1])
def T(n): return n+rev(n)
def raw(n):
    a=list(map(int,str(n)[::-1])); return [x+y for x,y in zip(a,a[::-1])]
for l in (2,4,6,10,20,40):
    X=10**l
    f=(100*X**2-1)*(4400*X**4+1010*X**3+781*X**2+101*X+44)//9
    g=T(f);h=T(g);z=T(h);w=T(z);H=3*l+3;L=2*H
    assert len(str(z))==L and len(str(w))==L+1
    assert str(w)[0]=='1' and str(w)[-1]=='7'
    assert all(n!=rev(n) for n in (f,g,h,z,w))
    q=raw(z)
    if l>=6:
        zs='930'+'1'*(l-3)+'6037'+'8'*(l-5)+'91645'+'0'*(l-3)+'4444'+'0'*(l-3)+'6560'+'8'*(l-3)+'3962'+'1'*(l-4)+'028'
        assert zs==str(z), (l,zs,str(z))
        assert q[:l+1]==[17,5,0]+[2]*(l-4)+[3,12]
        assert q[H-1]==q[H-2]==8 and q[H-3]==0
    else:
        assert str(z)=={2:'935065494505559538',4:'930160381645044440656083962028'}[l]
    assert q[0]==17
    for d in sorted({1,2,min(3,l),max(1,l//2),l-1,l}):
        s=H-d
        j=d-1;b=d
        P=q[j]+q[j+s]+q[b];M=q[j]-q[j+s]+q[b]
        assert j+2*s<L and q[j+2*s]==q[b]
        assert M%10 in (3,4,5,6,7)
        if l>=4 and d==1:
            j=3; b=L-1-s-j
            assert 2*d<=j<s and 2*d<=b<s
            P=q[j]+q[j+s]
        elif l>=6 and d==3:
            j=1;b=4
            assert q[j+2*s]==q[b]
            P=q[j]+q[j+s]+q[b]
        assert P%10 in (1,2,3,4,5), (l,d,P)
    j=1 if l==2 else 0
    assert (q[j]+q[j+H])%10 in (1,2,3,4,5)
    assert q[0]!=q[H]
    if l==2:
        for s in (H+1,H+2,H+3):
            assert (q[0]+q[s])%10 not in (0,8,9)
        assert q[5]==10
    else: assert q[H-1]==8
    print(f'l={l}: physical growth, exact raw prefix, selected three/two/single-lane witnesses PASS')

# Constructive same-next stock, independent nonuniform physical borrow spikes.
def val(a): return sum(x*10**i for i,x in enumerate(a))
def normalize_minus(H,s):
    a=list(map(int,str(H)[::-1])); c=0;out=[];digits=[]
    for i in range(len(a)+s):
        x=(a[i-s] if s<=i<s+len(a) else 0)-(a[i] if i<len(a) else 0)+c
        c,d=divmod(x,10);out.append(c);digits.append(d)
    assert c==0
    return val(digits),out
for s in (8,12,20,40):
    R=10**s;L=3*s-2;b=s-3
    J=set(range(1,s-4,2));a=[0]*L
    for j in range(s):
        ds=[3,3,3] if j<s-2 else [4,5]
        if j in J: ds=[7,6,6]
        elif j-1 in J: ds=[3,3,2]
        if j==0: ds=[7,1,1]
        if j==b: ds=[0,2,7]
        for k,d in enumerate(ds):a[j+k*s]=d
    aa=a[:];aa[0]-=1;aa[s]+=1;aa[L-1]+=1;aa[L-1-s]-=1
    n,m=val(a),val(aa)
    assert len(str(n))==len(str(m))==L and raw(n)==raw(m) and T(n)==T(m)
    assert all(x!=rev(x) for x in (n,m,T(n)))
    for x in (n,m):
        H,rem=divmod(x,R-1);assert rem==0 and len(str(H))==2*s-2
        A=[x//R**k%R for k in range(3)]
        assert H==1+A[1]+(R+1)*A[2]
        assert H%9==(1+A[1]+2*A[2])%9
        y,c=normalize_minus(H,s);assert y==x
        assert c==[-1]*s+[-int(j in J) for j in range(s)]+[0]*(s-2)
        E=val(c[::-1])//10
        assert T(x)==(R-1)*(H-rev(H))-99*E
        assert T(x)%(R-1)!=0
    assert (m//(R-1)-n//(R-1))%9==2
    print(f's={s}: {len(J)} independent overlap borrow spikes; true same-next, changed quotient mod9, recentered transfer PASS')
