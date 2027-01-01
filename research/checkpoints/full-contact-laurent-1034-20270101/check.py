"""Independent direct integer regression of the contact formulas; not a proof."""
from fractions import Fraction
from random import Random

def ev(w):
    n=0
    for d in w: n=10*n+d
    return n

def pad(n,k):
    assert 0<=n<10**k
    return tuple(map(int,str(n).zfill(k))) if k else ()

def sym(d): return tuple(x+y for x,y in zip(d,d[::-1]))
def raw(P,x,k,B): return P+(x,)*k+B+(x,)*k+P[::-1]

def coeff(P,x,B):
    Y,Z=10**len(P),10**len(B)
    return Y*Z*(9*ev(P)+x),Y*(9*ev(B)+x-x*Z),9*ev(P[::-1])-x*Y

def formula(P,x,k,B):
    A,D,C=coeff(P,x,B); X=Fraction(10)**k
    return (A*X*X+D*X+C)/9

def cap_step(P,x,k,B):
    a,h=len(P),len(B);Y,Z=10**a,10**h
    e,r=divmod(ev(P[::-1]),Y)
    if x==9:
        f,m=divmod(ev(B)+e,Z);H=ev(P)+f
        u,v=9*(1-f),9*(1-e)
    else:
        assert x in (0,18);s=x//18
        f,m=divmod(ev(B)+s,Z);H=ev(P)+s
        u,v=8*s+f,8*s+e
    g=int(H>=Y);Hdig=pad(H,a+g);L=pad(r,a);M=pad(m,h)
    P0=tuple(i+j for i,j in zip(Hdig[:a],L[::-1]))
    if x==9:
        if not g:return P0,u+v,k,sym(M)
        return P0+(Hdig[-1]+v,),u+v,k-1,sym((u,)+M)
    if g:return P0+(Hdig[-1]+v,),x,k-1,sym((u,)+M)
    p,q=9*s+v,9*s+u
    if k>=2:return P0+(p,),x,k-2,(q,)+sym(M)+(q,)
    y=p+q-x;F=P0+(p,);J=(q,)+sym(M)+(q,)
    assert formula(F,x,-1,J)==formula(P0,y,1,sym(M))
    assert coeff(P0,y,sym(M))[2]-coeff(F,x,J)[2]==(11*x-10*p-q)*Y
    return P0,y,1,sym(M)

def actual_step(P,x,k,B):
    return sym(tuple(map(int,str(ev(raw(P,x,k,B))))))

def bad(a):
    return max(a)<=9 or (a[0]==11 and set(a)<={0,11})

def check(P,x,k,B):
    assert formula(P,x,k,B)==ev(raw(P,x,k,B))
    A=cap_step(P,x,k,B)
    assert raw(*A)==actual_step(P,x,k,B)
    d=str(ev(raw(P,x,k,B)));assert bad(raw(P,x,k,B))==(d==d[::-1])
    return A

if __name__=='__main__':
    r=Random(196)
    for i in range(300):
        P=(r.randrange(1,19),)+tuple(r.randrange(19) for _ in range(r.randrange(5)))
        S=tuple(r.randrange(19) for _ in range(r.randrange(5)))
        B=S+((2*r.randrange(10),) if r.randrange(2) else ())+S[::-1]
        for x in [0,9,18]:
            for k in [1,2,5]:check(P,x,k,B)
    for k in [6,17,100]:
        state=((6,10),9,k,(8,12,12,8))
        for t in range(9):
            assert not bad(raw(*state));state=check(*state)
        assert state==((4,4,4,6,8,15),18,k-4,(16,14,14,14,14,14,14,16))
        initial=state[2];elapsed=0;spent=0
        while spent<initial:
            assert not bad(raw(*state))
            A=check(*state)
            g=len(raw(*A))-len(raw(*state));spent+=2-g;elapsed+=1
            state=A
        assert (initial+1)//2<=elapsed<=initial
        print('initial nine length',k,'extreme length',initial,'first contact clock',9+elapsed,'overshoot',spent-initial)
    assert 9090901+int(str(9090901)[::-1])==10181810
    assert 10181810+int(str(10181810)[::-1])==11999911
    assert str(11999911)==str(11999911)[::-1]
    print('PASS: 2700 deterministic regression cases and three contact examples; not a Lean kernel check')
