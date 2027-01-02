"""Run 18: selected original-integer regressions, not a finite seed search."""
def val(a): return sum(d*10**i for i,d in enumerate(a))
def digs(n): return list(map(int,str(n)[::-1]))
def T(n): return n+int(str(n)[::-1])
def carry(a):
    c=0; out=[]
    for x in a:
        c=(x+c)//10; out.append(c)
    return out

def check(s,pattern):
    h=(s-4)//2; u=s+1; L=3*s-2
    e=[int(j%2==1 and j<=s-5 and j not in (3,7,h,s-7,s-11)) for j in range(s)]
    a=[0]*(s-3)
    for j in range(h):
        a[j]=10; a[s-4-j]=9+9*e[j]+3*(-1)**j-10
    for j,x in [(1,8),(2,12),(3,6),(6,9),(7,6)]:
        a[j]=x; a[s-4-j]=9+9*e[j]+3*(-1)**j-x
    a[h]=3
    for j in range(10,h,2):
        if pattern==1 or (pattern==2 and j%4==0):
            a[j]=11; a[s-4-j]=1
    p=a+[6,12,6]+a[::-1]; raw=[0]*L
    for i,x in enumerate(p): raw[i]+=x; raw[i+u]+=x
    assert raw==raw[::-1] and all(0<=x<=18 for x in raw)
    t=[9+10*e[j]-e[j-1] for j in range(s)]; d=[0]*L
    for j in range(s):
        b=(L-1-j)%s
        if j>b: continue
        ix=list(range(j,L,s)); lo=[max(0,raw[i]-9) for i in ix]; hi=[min(9,raw[i]) for i in ix]
        left=t[j]-sum(lo); assert 0<=left<=sum(hi)-sum(lo)
        for i,l,r in zip(ix,lo,hi):
            x=l+min(left,r-l);left-=x-l;d[i]=x;d[L-1-i]=raw[i]-x
    dm=d[:]
    for i,k in [(4,-1),(s+4,1),(L-5,1),(L-5-s,-1)]: dm[i]+=k
    R=10**s; M=10**u+1; n=val(d); P=val(p); J=T(P); Y=T(n); Z=T(Y); V=T(Z)
    assert n%(R-1)==val(dm)%(R-1)==0 and T(val(dm))==Y
    assert ((val(dm)-n)//(R-1))%9==2 and P>max(n//(R-1),val(dm)//(R-1)) and J>P
    assert Y==M*P and Z==M*J and V%M!=0
    assert all(x!=int(str(x)[::-1]) for x in (n,Y,Z,V))
    z=digs(Z); j=digs(J); q=[x+y for x,y in zip(z,z[::-1])]; K=len(z); c=K//2
    assert K==3*s-1 and len(str(V))==K and str(V)[0]=='3' and len(j)==2*s-2
    assert q[0]==3 and q[s:s+3]==[17,1,14]
    assert q[s-10:s-4]==[6,16,14,4,0,14]
    assert all(x in (4,6,8,10,12,14) for x in q[h:s-9])
    assert q[h:h+2] in ([8,10],[10,8])
    assert q[h]==10 or q[h+2] in (4,12,14)
    if h>=11:
        assert q[h-1]==(6 if a[h-1]==11 else 4)
        assert q[c] in (0,16) and 14<=q[c-1]<=16
    else: assert q[c]==18 and q[c-1]==5
    minus={17,18,26,27,36}; plus={0,1,9,10}
    for r in range(s+2,c+1):
        b=2*s-3-r
        jm=s if r==s+6 else s+1
        bm=K-1-r-jm
        assert K-2*r<=min(jm,bm)<=max(jm,bm)<r and jm!=bm
        assert q[jm]+q[bm] not in minus
        jp=s+1
        if r==s+3: jp=s
        elif b==h and q[b]==10: jp=s+2
        elif b==h+1 and q[b]==10: jp=s
        bp=K-1-r-jp
        assert K-2*r<=min(jp,bp)<=max(jp,bp)<r and jp!=bp
        assert abs(q[jp]-q[bp]) not in plus
    for r in range(c+1,K):
        if r==c+1:
            assert q[c]!=18 or q[0]+q[c-1]!=18
            assert q[c]!=0 or q[0]!=q[c-1]
        else: assert q[c-1] not in (0,18)
    print(f's={s} pattern={pattern}: aliases, actual four rows, all-stride analytic witnesses PASS')

for s in (22,26,42,82):
    for pattern in (0,1,2): check(s,pattern)
