"""Independent exact-integer regression; not a formal proof or coefficient search."""
from math import gcd
from random import Random

def rev(n,w=None):
    return int((str(n).zfill(w) if w is not None else str(n))[::-1])
def step(n): return n+rev(n)
def digits(n,w):
    out=[]
    for _ in range(w):
        n,a=divmod(n,10);out.append(a)
    assert n==0
    return out
def signed_normalization(c,k,s):
    q=10**k;n=(q+s)*c
    L=max(len(str(n)),k+len(str(c)))
    d=digits(c,L);u=0;B=0
    for i in range(L):
        z=(d[i-k] if i>=k else 0)+s*d[i]+u
        u,r=divmod(z,10)
        assert u in (0,s)
        assert r==n//10**i%10
        if i<L-1: B+=s*u*10**(L-2-i)
    assert u==0
    e=L-len(str(n))
    assert 10**e*step(n)==(q+s)*(10**e*c+s*rev(c,L-k))-s*99*B
    assert gcd(q+s,step(n))==gcd(q+s,99*B)
    return L,e,B
def block_check(k,h,J,D,s):
    Q,P=10**k,10**h
    X=D+s*J
    assert 0<=X<Q
    C=J*Q+D+(s==-1)
    n=(Q+s)*C
    L,e,B=signed_normalization(C,k,s)
    assert len(str(n))==2*k+h
    jd,dd=digits(J,k),digits(D,k)
    u=0;b=0
    for i in range(k):
        u,r=divmod(dd[i]+s*jd[i]+u,10)
        assert u in (0,s)
        assert r==X//10**i%10
        if i<k-1:b+=s*u*10**(k-2-i)
    assert u==0
    a=C+P*rev(D,k)+rev(J,h) if s==1 else C+P*(Q-rev(D,k))-rev(J,h)
    assert step(n)==(Q+s)*a-s*99*P*b
    assert 0<=b<=(Q//10-1)//9
    expected_ret=(b==0 or (s==-1 and k%2==0 and b==(Q-1)//99))
    assert (step(n)%(Q+s)==0)==expected_ret
    if b:
        if s==-1 and expected_ret: assert step(n)%(Q*Q-1)!=0
        return 0
    U,V=divmod(X,P)
    antiV=V+rev(V,h)==P-1
    if s==1:
        antiU=(U+rev(U,k-h)==Q//P-1) if k>h else U==0
        productive=antiV and antiU
        assert (step(n)%(Q*Q-1)==0)==(X==Q-1 or productive)
        if productive:m=J-rev(J,h)+P-V
    else:
        palU=(U==rev(U,k-h)) if k>h else U==0
        productive=antiV and palU
        assert (step(n)%(Q*Q-1)==0)==productive
        if productive:m=J-rev(J,h)+V+1
    if productive:
        assert n%(Q*Q-1)!=0 and n!=rev(n)
        assert step(n)==(Q*Q-1)*m
        assert 10**(h-1)<m<P
        assert m-1+rev(m-1,h)==P-1
        assert step(n)==rev(step(n))
        return 1
    return 0
def make_target(k,h,s,rng):
    def anti(w):
        a=[rng.randrange(10) for _ in range(w//2)]
        return a+[9-v for v in a[::-1]]
    def val(a):return int(''.join(map(str,a))) if a else 0
    while True:
        v=anti(h)
        j=[rng.randrange((x if s==1 else 9-x)+1) for x in v]
        if j[0]:break
    u=anti(k-h) if s==1 else (lambda a:a+a[::-1])([rng.randrange(10) for _ in range((k-h)//2)]) if (k-h)%2==0 else (lambda a:a+[rng.randrange(10)]+a[::-1])([rng.randrange(10) for _ in range((k-h)//2)])
    J,X=val(j),val(u+v)
    D=X-s*J
    assert block_check(k,h,J,D,s)==1
def basic_checks():
    rng=Random(196)
    count=0
    for k in range(1,19):
        for _ in range(150):
            h=rng.randrange(1,3*k+4)
            c=rng.randrange(10**(h-1),10**h)
            for s in [-1,1]:
                signed_normalization(c,k,s);count+=1
    print('arbitrary-width signed identities / gcd:',count)
    tested=0; productive=0
    for k in range(1,13):
        Q=10**k
        for _ in range(250):
            h=rng.randrange(1,k+1);P=10**h;J=rng.randrange(P//10,P)
            for s in [-1,1]:
                D=rng.randrange(J,Q) if s==-1 else rng.randrange(Q-J)
                productive+=block_check(k,h,J,D,s);tested+=1
    print('block retention and switching:',tested,'productive random instances:',productive)
    productive=0
    for h in range(2,15,2):
        for k in range(h,h+13):
            for s in [-1,1]:
                if s==1 and k%2:continue
                for _ in range(12):make_target(k,h,s,rng);productive+=1
    print('constructive target checks:',productive)
def extra_checks():
    tested=0
    for k in range(2,31):
        Q=10**k
        for e in range(k+1,k+15):
            R=10**e
            n=(Q+1)*(11*R-2);target=(R-1)*(101*Q-9)
            assert rev(n)==90*Q*R-20*R-99*Q+11
            assert step(n)==target and n!=rev(n) and target!=rev(target)
            assert len(str(target))==len(str(n))+1
            if e>=k+2:
                n=(Q-1)*(12*R+3);target=92*(R+1)*(Q-1)
                assert step(n)==target and n!=rev(n) and target!=rev(target)
                assert step(target)==173*(R+1)*(Q-1)
                tested+=1
    print('asymmetric plus-to-minus cases:',29*14,'minus-to-plus and next-step cases:',tested)
    count=0
    for k in range(3,16):
        Q=10**k
        for h in range(2,k):
            H=10**(h-1)
            for e in (k+1,k+h,k+h+2):
                R=10**e
                u,v=1,1;b=u+v;a=u*H+v
                n=(Q+1)*(a*R-b)
                A=(11-v)*H+v;B=v*(H-1)
                assert step(n)==(R-1)*(A*Q-B)
                b=u+v+1;a=u*H+v+1
                n=(Q-1)*(a*R+b)
                A=(10-v)*H+v+1
                assert step(n)==(Q-1)*(R+1)*A
                count+=1
    print('variable internal-gap two-way identities:',count*2)
    count=0
    for g in range(1,10):
        P=10**g
        for a in range(1,12):
            R=P**(2*a);F=(P*R+1)//(P+1)
            D=int(('9'*g+'0'*g)*a)
            assert D-rev(D)==2*F-1-R
            n=(R-1)*(D+1)
            assert n==rev(n)
            assert step(n)==2*F*(R-1)
            assert step(n)%(P*R+1)==0
            count+=1
    print('cyclotomic forced-pal controls:',count)
def nested_checks():
    rng=Random(962964);count=0
    for _ in range(800):
        fs=[(rng.randrange(1,13),rng.choice((-1,1))) for _ in range(rng.randrange(2,6))]
        c=rng.randrange(1,10**rng.randrange(1,30));K=sum(k for k,s in fs)
        f=[1];F=1;sigma=1
        for k,s in fs:
            g=[0]*(len(f)+k)
            for i,a in enumerate(f):g[i]+=s*a;g[i+k]+=a
            f=g;F*=10**k+s;sigma*=s
        n=F*c;L=max(K+len(str(c)),len(str(n)));d=digits(c,L);B=0;u=0
        for i in range(L):
            u,r=divmod(sum(f[j]*d[i-j] for j in range(min(i+1,len(f))))+u,10)
            assert r==n//10**i%10
            if i<L-1:B+=u*10**(L-2-i)
        assert u==0
        pad=L-len(str(n))
        assert 10**pad*step(n)==F*(10**pad*c+sigma*rev(c,L-K))-99*B
        assert gcd(F,step(n))==gcd(F,99*B)
        count+=1
    print('signed multi-factor checks:',count)
    for k in range(2,30,2):
        j=sum(10**i for i in range(0,k,2));d=10*j
        block_check(k,k-1,j,d,-1)
        block_check(k,k,j+10**(k-1),d+10**(k-1),-1)
    print('alternating borrow forced controls:',28)
if __name__=='__main__':
    basic_checks()
    extra_checks()
    nested_checks()
