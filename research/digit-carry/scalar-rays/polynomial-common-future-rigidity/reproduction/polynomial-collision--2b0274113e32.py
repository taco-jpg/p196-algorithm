"""Exact eventual polynomial arithmetic under original decimal reversal.
Coefficients in ascending order, Fraction. Paper/computational result;
not a Lean certificate. Run: python3 polynomial_collision.py.
"""
from fractions import Fraction as F
from math import lcm, gcd

def trim(a):
    a = list(map(F, a))
    while len(a) > 1 and not a[-1]: a.pop()
    return a or [F(0)]

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])

def scale(a,s): return trim([x*s for x in a])

def evaluate(a,x):
    v=F(0)
    for c in reversed(a): v=v*x+c
    return v

def rep(B,k): return (B**k-1)//(B-1)

def reverse_poly(P,p):
    """Return (Q,K) such that rev10(P(B**k))=Q(B**k) for k>=K.
    Require eventual positive integrality, B=10**p, denominator | 10**s*(B-1).
    """
    P=trim(P); B=10**p; D=B-1
    if p<1 or P[-1]<=0: raise ValueError('positive family required')
    if len(P)==1:
        if P[0].denominator!=1: raise ValueError('noninteger constant')
        return [F(int(str(P[0].numerator)[::-1]))],1
    den=lcm(*(x.denominator for x in P))
    left=den//gcd(den,D); s=0
    while left>1 and left%2==0: left//=2; s+=1
    while left>1 and left%5==0: left//=5; s+=1
    if left!=1: raise ValueError('coefficient denominator unsupported')
    S=[int(x*10**s*D) for x in P]
    assert all(F(z,D*10**s)==x for z,x in zip(S,P))
    if sum(S)%D or S[0]%(10**s): raise ValueError('family not eventually integral')
    C=sum(S)//D
    aa=[sum(S[i+1:]) for i in range(len(S)-1)]
    K=1
    while p*K<s: K+=1
    carry=0; chunks=[]
    for i,a in enumerate(aa):
        b=carry+(C if i==0 else 0)
        q,r=divmod(a,D); t=b-q
        while rep(B,K)<=abs(t): K+=1
        if r==0 and t<0:
            carry=q-1; r=D; t+=1
        else: carry=q
        j=1
        while not 0<=r*rep(B,j)+t<B**j: j+=1
        K=max(K,j+1)
        chunks.append([(str(r).zfill(p),j),
                       (str(r*rep(B,j)+t).zfill(p*j),None)])
    if carry<0: raise ValueError('negative family eventually')
    pieces=([(str(carry),None)] if carry else [])
    for chunk in reversed(chunks): pieces.extend(chunk)
    # Remove leading zeros of the *original* canonical decimal word.
    while pieces:
        w,j=pieces[0]; v=w.lstrip('0')
        if not v: pieces.pop(0); continue
        if j is None: pieces[0]=(v,None)
        elif v!=w: pieces[0:1]=[(v,None),(w,j+1)]
        break
    if not pieces: raise ValueError('zero family')
    # A repeated piece (w,j) is repeated k-j times. Reverse both piece
    # order and digits of each block. Trailing zeros of M are harmless.
    out=[F(0)]
    for w,j in reversed(pieces):
        w=w[::-1]; value=int(w) if w else 0
        if j is None: out=add(scale(out,10**len(w)),[value])
        else:
            assert len(w)==p
            factor=F(1,B**j)
            out=add([0]+scale(out,factor),[-F(value,D),F(value,D)*factor])
    return trim(out),K

def trajectory(P,p,h):
    K=1; data=[]; P=trim(P)
    for _ in range(h+1):
        Q,k=reverse_poly(P,p); K=max(K,k)
        data.append((P,Q)); P=add(P,Q)
    return data,K

def shift(P,B,d): return trim([a*F(B**(d*i)) for i,a in enumerate(P)])

def nonzero_root_bound(P):
    P=trim(P)
    if not any(P): return None
    if len(P)==1: return 0
    v=1+max(abs(c/P[-1]) for c in P[:-1])
    return v.numerator//v.denominator+1

def certify(P,p,a,b,d):
    """Return K for an all-k safe collision; None if this test fails."""
    P=trim(P); B=10**p
    if len(P)<2 or d<=0: return None
    orbit,K=trajectory(P,p,max(a,b))
    if orbit[a][0]!=shift(orbit[b][0],B,d): return None
    for N,R in orbit:
        bound=nonzero_root_bound(add(N,scale(R,-1)))
        if bound is None: return None
        while B**K<=bound: K+=1
    return K

def self_test():
    import random
    rng=random.Random(196967); tests=0
    for _ in range(1200):
        p=rng.randint(1,4); B=10**p; D=B-1
        S=[rng.randint(-4*D,4*D) for _ in range(rng.randint(2,5))]
        S[-1]=rng.randint(1,4*D); S[0]-=sum(S)%D
        P=[F(x,D) for x in S]
        if rng.randrange(2):
            s=rng.randint(1,9)
            S[0]-=((10**s*S[0]+sum(S[1:]))*pow(10**s,-1,D))%D
            P=[F(S[0],D)]+[F(c,D*10**s) for c in S[1:]]
        Q,K=reverse_poly(P,p)
        for k in (K,K+1,K+4):
            n=evaluate(P,B**k); r=evaluate(Q,B**k)
            assert n.denominator==r.denominator==1 and n>0
            assert int(str(n.numerator)[::-1])==r
            tests+=1
    print('exact reversal checks:',tests)
    P=[F(-1089),F(1210000)]
    for k in (1,2,4):
        assert evaluate(P,100**k)==int('120'+'9'*(2*k)+'8911')

def check_example():
    B=100; P=[F(-1089),F(1210000)]; H=1000
    orbit,K=trajectory(P,2,H)
    L=lcm(*(n[1].denominator for n,r in orbit))
    C=max(abs(n[0]) for n,r in orbit)
    J=K
    while B**J<=2*L*C: J+=1
    seen=set(); e=0
    for n,r in orbit:
        bound=nonzero_root_bound(add(n,scale(r,-1)))
        assert bound is not None
        while B**J<=bound: J+=1
        while n[-1]>=B**(e+1): e+=1
        key=tuple(c/F(B**(e*i)) for i,c in enumerate(n))
        assert key not in seen
        seen.add(key)
    assert K==J==352 and len(seen)==1001
    print('example: stabilization/safety/no-collision threshold',J)
    print('example: 1001 distinct scaling-normalized polynomials')
    print('example: no common future at clocks <=1000 for k>=352, any stride d>=1')

if __name__=='__main__':
    self_test()
    check_example()
