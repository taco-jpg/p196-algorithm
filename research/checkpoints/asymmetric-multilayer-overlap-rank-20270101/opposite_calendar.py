"""Replay the exact parametric diamond and signed overrun checkpoint.
Uses original integer reverse-add; not a Lean certificate or infinite proof."""
import sys
from random import Random
from fractions import Fraction
from symbolic import normalize, bound, reflect, evaluate
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

PRE=[(11,1,1,1,5,10),(9,0,0,9,14,9),(7,18,8,7,13,8),
     (8,17,8,9,3,18),(9,8,9,0,9,9)]
LOOP=(9,9,9,0,9,9)
MID=[(10,10,0,1,15,0),(10,0,1,0,4,0),(9,10,0,9,14,9),
     (8,8,9,9,13,18),(18,18,8,9,18,18)]
VLOOP=(18,18,9,9,18,18)
END=(18,18,9,8,18,18)
def val(d):return sum(x*10**i for i,x in enumerate(d))
def rev(n):return int(str(n)[::-1])
def step(n):return n+rev(n)
def qs(n):
    d=list(map(int,str(n)))
    return [a+b for a,b in zip(d,d[::-1])]
def witness(q):
    n=len(q);d=[0]*n
    for i in range(n//2):
        d[i]=max(0,q[i]-9);d[n-1-i]=min(9,q[i])
    if n%2:
        assert q[n//2]%2==0
        d[n//2]=q[n//2]//2
    assert d[-1]>0
    return val(d)

def family(u,v):
    P=PRE+[LOOP]*u+MID+[VLOOP]*v+[END]
    m=len(P);Q=10**m
    def fold(i,odd=True):
        p=[x[i] for x in P];a=p+[18-x for x in p]
        return a+(a[-2::-1] if odd else a[::-1])
    a,b,x,y=fold(0),fold(1,False),fold(4),fold(5)
    A=val([p[2] for p in P])
    B=int(''.join(map(str,[1]+[p[3] for p in P[:-1]])))
    X,Y,p=10989*10**(u+5)+1199,11979*10**(u+3)+11,2*m+v+3
    assert Q-A==X and B+1==Y*10**(v+3)
    n=(Q-1)*(X+Y*10**p)
    U,V=witness(x),witness(y)
    assert len(str(U))==len(str(V))==4*m-1
    f,g=step(U),step(V)
    assert len(str(f))==4*m-1 and len(str(g))==4*m
    assert qs(f)==a and qs(g)==b
    assert step(f)==step(g)==n and len(str(n))==4*m
    assert all(z!=rev(z) for z in [U,V,f,g,n])
    return n,m,X,Y,p

def digits_minus(a):return len(str(a-1)) if a>1 else 0
def star(a):
    r=digits_minus(a)
    return 10**r-int(str(a-1).zfill(r)[::-1]) if r else 1
def packetstep(m,x,y,p):
    r,s=digits_minus(x),digits_minus(y)
    assert max(r,s)<=m and p>=m+r
    d=min(0,s-r)
    return x+star(y),y*10**(-d)+star(x)*10**(s-r-d),p+d

def tape(a,b,m):
    c=K=0
    for i in range(m):
        c=(a%10+b%10+c)//10
        a//=10;b//=10
        if i<m-1:K+=c*10**(m-2-i)
    assert c==0
    return K
def defect(x,m):
    Q=10**m;a,b=divmod(x,Q)
    assert 1<=x<Q*Q
    if not a or not b:return 0,0,0
    if b>a:return 1,len(str(a)),tape(b-a-1,a,m)
    return -1,digits_minus(a),tape(b-1,a-b,m)

def seed_lanes():
    S=[(1,5,10989),(0,0,1199),(3,28,11979),(2,25,11)]
    return normalize([(i+1,o+11,a) for i,o,a in S]+[(i,o,-a) for i,o,a in S])

VECTORS=[
(-1199,1198989011,-10999989011,1099988021,11979),
(96712,-96712011979,978010011979,-97801022869,22869),
(83534,-83534022858,857120022858,-85712044638,44638),
(57178,-57178044616,615340044616,-61534088176,88176),
(14366,-14366088132,131780088132,-13178175351,175351),
(-932063,932062040558,-8549419040558,854941161239,838761),
(-764225,764223190016,-6099828190016,609981421478,1578522),
(1494526,-1494534910924,42890988910924,-4289105353852,7353852),
(-6921937,6921930069252,-24207022179252,2420700291207,13608793)]

def test():
    for u in range(10):
        for v in range(10):
            n,m,x,y,p=family(u,v)
            Q=10**m
            for t in range(v+2):
                assert n%(Q-1)==0 and n!=rev(n)
                if t<=v:
                    assert max(digits_minus(x),digits_minus(y))<m
                    x,y,p=packetstep(m,x,y,p);n=step(n)
                    assert n==(Q-1)*(x+y*10**p)
    print('PASS 100 independent-stock diamonds and protected paths')
    rng=Random(196)
    for m in range(2,7):
        Q=10**m
        for _ in range(2000):
            x=rng.randrange(1,Q*Q);sign,d,K=defect(x,m)
            assert (rev(x*(Q-1))-sign*99*10**d*K)%(Q-1)==0
    print('PASS 10000 signed overrun residues')
    for m in range(3,101):
        Q=10**m;n=(Q-1)*(Q+11+(11*Q+2)*10**(3*m))
        assert n!=rev(n) and step(n)!=rev(step(n))
        assert step(n)%(Q-1)==0
        assert str(n)[m]==str(n)[-m-1]=='9'
    print('PASS 98 compensated overrun edges')
    P=seed_lanes();G=1
    for t,C in enumerate(VECTORS):
        assert P==tuple((i,o,a) for i,(o,a) in enumerate(zip([0,5,16,28,39],C)))
        G=max(G,bound(P));R,W=reflect(P)
        D=normalize(list(P)+[(i,o,-a) for i,o,a in R])
        assert D
        G=max(G,bound(D))
        assert G<=4 and W==(4,[44,44,44,44,45,45,46,46,47][t])
        residue=sum(Fraction(a)*Fraction(10)**(o-i*11) for i,o,a in P)
        assert residue==(0 if t<8 else Fraction(10989,100))
        for u in [4,5,14]:
            n=family(u,0)[0]
            for _ in range(t):n=step(n)
            assert n==evaluate(P,u) and rev(n)==evaluate(R,u)
            assert n!=rev(n)
        P=normalize(list(P)+list(R))
    for u in range(4):
        n,m,*_=family(u,0);Q=10**m
        for t in range(8):
            assert n%(Q-1)==0 and n!=rev(n)
            n=step(n)
        assert n%(Q-1)==89*10**(m-2)+109 and n!=rev(n)
    print('PASS exact 8-clock symbolic vector table and small-u boundary controls')

if __name__=='__main__':test()
