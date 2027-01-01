#!/usr/bin/env python3
"""Representative checks of analytic signed borrow-front identities; no search."""
def val(ds):
    return sum(x*10**i for i,x in enumerate(ds))
def rev(n):
    return int(str(n)[::-1])
def T(n):
    return n+rev(n)
def digits(n,k):
    return [(n//10**i)%10 for i in range(k)]
def rpad(n,k):
    return val(digits(n,k)[::-1])
def check(r,k,vs):
    assert k>=4 and r>=k+2 and len(vs)<=(k-2)//2
    assert all(0<=v<=3 for v in vs) and sorted(vs,reverse=True)==vs
    R=10**r; X=10**k; A=X//10; B=10*R; Q=A*R
    v=[0]+vs+[0]*k
    a=[4]*k; d=[4]*k
    a[0]=d[0]=d[-1]=8; a[-1]=7-v[1]
    for i in range(1,(k-1)//2+1):
        j=k-1-i
        if i==j:
            assert v[i]==v[i+1]==0
            continue
        a[i]=4+v[i]; d[i]=4+v[i+1]; a[j]=d[j]=4
    # Three explicitly permitted middle values; choose a witness avoiding
    # both already-present target factors (not a parameter grid).
    u=r-k; c=(u-1)//2
    middle_delta=10**c if c==u-1-c else 10**c+10**(u-1-c)
    Hs=[val(a)*R+X*middle_delta*i+val(d) for i in range(3)]
    assert sum((R-1)*H%(B+1)==0 for H in Hs)<=1
    assert sum((R-1)*H%(Q-1)==0 for H in Hs)<=1
    H=next(H for H in Hs if (R-1)*H%(B+1) and (R-1)*H%(Q-1))
    n=(R-1)*H
    hd=digits(H,r+k); c=0; tape=[]
    for i in range(2*r+k):
        raw=(hd[i-r] if r<=i<2*r+k else 0)-(hd[i] if i<r+k else 0)+c
        c=raw//10; tape.append(c)
    assert tape==[-1]*(r+k-1)+[0]*(r+1)
    V=sum(v[i]*(10**(k-i-1)-10**(i-1)) for i in range(1,len(vs)+1))
    assert V%9==0
    N=T(n); G=(A-V)*R+V-1
    assert N==(B+1)*G and N%(R-1)==11*(A-1)
    assert all(z!=rev(z) for z in (n,N,T(N)))
    if not V:
        W=T(N); Z=T(W)
        assert N%(Q-1)==0 and W==11*B*(Q-1) and Z==11*(B+9)*(Q-1)
        assert Z!=rev(Z)
        assert len(str(Z))==2*r+k+2
        print(f'r={r} k={k}: zero payload, simultaneous plus/minus gain; 4 safe actual rows PASS')
    else:
        D=V-1; ds=digits(D,k-1); c=0; mask=[]
        for j in range(k-2):
            c=int(ds[j]+9-ds[j+1]+c>=10);mask.append(c)
        E=val(mask[::-1]); assert E>0
        delta=rpad(D,k-1)-D
        S=(A-1+delta)*R+(A-1-delta)
        Z=T(N); assert Z==(B+1)*S-99*R*E
        assert Z%(B+1)!=0 and Z%(B-1)!=0 and Z%(100*R-1)!=0
        assert (10*Z- (2*(11*(A-1)-9*delta)-99*E))%(B-1)==0
        assert (1000*Z-11*(101*(A-1)-99*delta-90*E))%(100*R-1)==0
        print(f'r={r} k={k} v={vs}: nonzero payload, mask {"".join(map(str,mask))}, 3 safe rows and exclusions PASS')
for args in [(8,4,[]),(15,7,[]),(12,6,[3,1]),(25,9,[3,2,1]),(40,18,[3,3,2,2,1,1,0,0])]:
    check(*args)
