from random import Random
from central_stock import rev,step,raw,radius

def witness(q):
    W=len(q);d=[0]*W
    for i in range(W//2):
        d[i]=max(0,q[i]-9);d[W-1-i]=min(9,q[i])
    if W%2:
        assert q[W//2]%2==0;d[W//2]=q[W//2]//2
    assert d[-1]>0
    return sum(v*10**i for i,v in enumerate(d))

def halo_check(q,k):
    n=witness(q); assert raw(n)==q
    W=len(q);r=radius(q,k);s=W-2*r
    if r==0 or s<3:return
    c=0;carry=[0]
    for x in q:
        c=(x+c)//10;carry.append(c)
    g=c;b=0 if k<9 else (1 if k>9 else carry[r]);d=k-9*b
    f=step(n);assert len(str(f))==W+g
    q1=raw(f);r1=radius(q1,2*d)
    if not g:expected=r+int(carry[r]!=b)
    else:
        h=0
        if 1<=d<=8:
            for x in reversed(q[:r]):
                if x not in (d,d+9):break
                h+=1
        expected=r+1-h
    assert r1==expected,(q,k,g,b,r,r1,expected)
    assert q1[r1:len(q1)-r1]==[2*d]*(len(q1)-2*r1)
    return g,r1-r

def family(m,k,extra=()):
    assert m>=1 and k>=2
    R=k*m;W=9*R
    digits=[4]*W
    for p,l in [(0,m),*extra]:
        assert p>=0 and l%m==0 and p+l<=W//2
        for i in range(p,p+l):
            assert digits[i]==digits[W-1-i]==4
            digits[i]=8;digits[W-1-i]=9
    n=sum(v*10**i for i,v in enumerate(digits))
    a=step(n);b=step(a);P=10**R-1;M=10**m-1
    assert n%M==a%M==b%P==0
    assert raw(a)==[8]+[16]*(W-1)+[8]
    assert b==16*(10**(W+1)-1)//9-8*(1+10**W)
    assert len(str(n))==W and len(str(a))==len(str(b))==W+1
    assert all(x!=rev(x) for x in (n,a,b))
    if not extra:
        assert n%P!=0
        assert n%P==((10**m-1)//9)*(5*10**(R-m)+4)
        assert a%P==(10**m-10**(R-m))%P
        assert radius(raw(n),8)==m
        assert (len(raw(a))-2*radius(raw(a),16))-(W-2*m)==2*m-1
    return n,a,b

def test():
    rng=Random(967);counts={};ct=0
    for k in range(19):
        for _ in range(1000):
            r=rng.randrange(1,25);s=rng.randrange(3,40)
            if k%2 and s%2:s+=1
            cap=[rng.randrange(19) for _ in range(r)]
            cap[0]=rng.randrange(1,19)
            if k not in (0,9,18):
                d=k if k<9 else k-9
                h=rng.randrange(r+1)
                for i in range(r-h,r):cap[i]=rng.choice([d,d+9])
                if h==r and rng.randrange(2):cap[0]=d+9
            q=cap+[k]*s+cap[::-1]
            ans=halo_check(q,k)
            if ans is not None:ct+=1;counts[ans]=counts.get(ans,0)+1
    print('PASS',ct,'actual uniform-stock/halo edges;',sum(c for (g,j),c in counts.items() if g and j<0),'genuine retreats')
    ct=0
    for m in range(1,13):
        for k in range(2,11):
            n,a,b=family(m,k)
            n2,a2,b2=family(m,k,[(m+1,m),(3*m+2,2*m)])
            assert n2!=n and b2==b
            ct+=1
    print('PASS',ct,'rank/stock gain pairs and distinct-layout two-clock coalescences')
if __name__=='__main__':test()
