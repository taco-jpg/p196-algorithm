"""Exact cofinal symbolic decimal reversal, independent affine cuts.
P: lambda -> Fraction, denoting sum P[lambda]*(10**p)**(k*lambda).
Thresholds explicit; no identity inferred from numerical samples.
"""
from fractions import Fraction as F
from random import Random

def clean(P):
    return {i:F(c) for i,c in sorted(P.items()) if c}

def add(P,Q):
    R=dict(P)
    for i,c in Q.items(): R[i]=R.get(i,0)+c
    return clean(R)

def pow10(e): return F(10)**e

def reverse(n,w):
    assert 0<=n<10**w
    z=0
    for _ in range(w): z=10*z+n%10; n//=10
    return z

def ceildiv(a,b): return -((-a)//b)

def shift(P,p,g):
    return clean({i:c*pow10(p*g*i) for i,c in P.items()})

def value(P,p,k):
    return sum(c*10**(p*k*i) for i,c in P.items())

def coeff_offset(c,M):
    z=F(c)*M; d=z.denominator
    for b in (2,5):
        while d%b==0: d//=b
    if d!=1: raise ValueError('denominator not supported')
    e=0
    while z.denominator!=1: z*=10; e-=1
    return int(z),e

def rev_poly(P,p=3):
    """Return reversal polynomial, k_min, true width offset, blocks."""
    P=clean(P); M=10**p-1
    if not P or max(P)==0 or min(P)<0 or P[max(P)]<=0:
        raise ValueError('need a positive growing polynomial')
    L=sorted(set(P)|{0}); d=len(L)-1
    ae=[coeff_offset(P.get(i,0),M) for i in L]
    a=[x[0] for x in ae]; e=[x[1] for x in ae]
    if e[0]!=0: raise ValueError('nonintegral 10-adic constant')
    q=[0]*d; q[-1]=a[-1]%M
    for i in range(d-1,0,-1):
        q[i-1]=(a[i]+q[i]*pow(10,(e[i+1]-e[i])%p,M))%M
    if (a[0]+q[0]*pow(10,e[1]%p,M))%M:
        raise ValueError('noninteger family')
    carry=0; blocks=[]; K=1
    for i in range(d):
        c=a[i]-(q[i-1] if i else 0)+M*carry
        outgoing=-1 if q[i]==0 and c<0 else 0
        Q=q[i]-M*outgoing
        t=(e[i+1]-e[i])%p
        while True:
            num=Q*10**t+c
            assert num%M==0
            C=num//M
            if 0<=C<10**t: break
            t+=p
        K=max(K,ceildiv(t+p-e[i+1]+e[i],p*(L[i+1]-L[i])))
        blocks.append((Q,t,C)); carry=outgoing
    H=(a[-1]-q[-1])//M+carry
    assert H>=0
    if H:
        h=len(str(H)); constant=reverse(H,h)
    else:
        Q=blocks[-1][0]; assert Q>0
        h=-(p-len(str(Q))); constant=0
    out={0:F(constant)}
    for i,(Q,t,C) in enumerate(blocks):
        r=F(reverse(Q,p),M)
        j=L[-1]-L[i]; k=L[-1]-L[i+1]
        out[j]=out.get(j,0)+(reverse(C,t)+r)*pow10(e[-1]-e[i]+h-t)
        out[k]=out.get(k,0)-r*pow10(e[-1]-e[i+1]+h)
    R=clean(out)
    assert set(R)<=set(L[-1]-i for i in L)
    return R,K,e[-1]+h,blocks

def safe_bound(P,R,p):
    D=add(P,{i:-v for i,v in R.items()})
    if not D: return None
    j=max(D); A=abs(D[j]); S=sum(abs(c) for i,c in D.items() if i<j)
    k=1
    while A*10**(p*k)<=S: k+=1
    return k

def macro(P,T,g,p=3):
    """Check exact return and uniform all-k avoidance; return seed if true."""
    if g<=0 or T<=0: return None
    Q=clean(P); K=1; phases=[]
    for _ in range(T):
        R,k,w,b=rev_poly(Q,p); s=safe_bound(Q,R,p)
        if s is None: return None
        K=max(K,k,s); phases.append((Q,R,k,s,w,b)); Q=add(Q,R)
    if Q!=shift(P,p,g): return None
    seed=value(P,p,K); assert seed.denominator==1 and seed>0
    return int(seed),K,phases

def make_family(L,stocks,caps,H,p=3):
    M=10**p-1; P={L[-1]:F(H)}
    for i,(q,c) in enumerate(zip(stocks,caps)):
        P[L[i+1]]=P.get(L[i+1],0)+F(q,M)
        P[L[i]]=P.get(L[i],0)+c-F(q,M)
    return clean(P)

def selftest():
    rng=Random(196); checks=0
    for p in (1,3):
        M=10**p-1
        for _ in range(150):
            L=[0,1,3,4] if rng.randrange(2) else [0,2,3,5]
            qs=[rng.randrange(M+1) for i in range(3)]
            cs=[rng.randrange(-25,26) for i in range(3)]
            P=make_family(L,qs,cs,rng.randrange(1,12),p)
            if rng.randrange(2): P=shift(P,p,-1)
            initial=set(P)|{0}; total=max(initial)
            universe=initial|{total-i for i in initial}
            for clock in range(12):
                R,K,W,_=rev_poly(P,p)
                for k in (K,K+1,K+4):
                    n=value(P,p,k); r=value(R,p,k)
                    assert n.denominator==r.denominator==1
                    n=int(n); assert n>0
                    assert r==int(str(n)[::-1])
                    assert len(str(n))==p*k*total+W
                    checks+=1
                assert set(P)|set(R)<=universe
                P=add(P,R)
    print('exact arithmetic regression checks:',checks,flush=True)

def scout(count=200,clocks=150):
    """Fixed p=3 actual full symbolic cap/center dynamics; discovery only."""
    rng=Random(1961022); M=999; transitions=0; terminated=0; cap_limit=0
    for j in range(count):
        L=([0,1,3,4],[0,1,2,5],[0,2,5,6])[j%3]
        qs=[rng.randrange(1,M) for _ in range(3)]
        if qs[0]+qs[-1]==M: qs[-1]=(qs[-1]+1)%M
        cs=[rng.randrange(-12,13) for _ in range(3)]
        P=make_family(L,qs,cs,rng.randrange(1,10)); seen={}; g=0
        for t in range(clocks):
            key=tuple(P.items())
            if key in seen:
                s,h=seen[key]; print('SYMBOLIC RETURN',j,s,t,g-h,key,flush=True)
                result=macro(P,t-s,g-h)
                print('macro certificate',result is not None,flush=True)
                if result: print('seed',result[0],flush=True);return
                break
            seen[key]=(t,g)
            R,K,W,_=rev_poly(P)
            if safe_bound(P,R,3) is None: terminated+=1;break
            P=add(P,R); transitions+=1
            while P[max(P)]>=10**(3*max(P)):
                P=shift(P,3,-1);g+=1
            if any(len(str(abs(c.numerator)))>180 or len(str(c.denominator))>180 for c in P.values()):
                cap_limit+=1;break
    print('scout',count,'families',transitions,'exact full-polynomial transitions;',terminated,'identically palindromic phases;',cap_limit,'coefficient cutoffs; no verified macro return',flush=True)

if __name__=='__main__':
    selftest(); scout()
