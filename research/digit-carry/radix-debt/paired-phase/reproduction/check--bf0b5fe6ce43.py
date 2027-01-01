"""Exact integer/Fraction controls for paired moving-cut debt identities.
Not an existence certificate or a Lean check.
"""
from fractions import Fraction as Q
from random import Random


def trace(q, inlet=0):
    low=[inlet]; digits=[]
    for z in q:
        c,d=divmod(z+low[-1],10)
        low.append(c); digits.append(d)
    return low,digits


def state(q, g, low, digits, i):
    n=len(q)
    return low[i],low[n-i],(g if i==0 else digits[n-i]) if g else 0


def weights(q,a,b):
    return sum((q[i]-9)*10**i for i in range(a,b)),sum((q[i]-9)*Q(1,10**(i+1)) for i in range(a,b))


def source(a,b,g,ports):
    l,h,d=zip(*ports)
    c=[x+y-1 for x,y in zip(l,h)]
    k=[x+10*y+z-10 for x,y,z in ports]
    j=[10*x+y-z-1 for x,y,z in ports]
    H=sum(10**i*(h[i+1]-h[i]) for i in range(a,b))
    L=sum(Q(l[i]-l[i+1],10**(i+1)) for i in range(a,b))
    if not g:
        return 11*H+10**a*c[a]-10**b*c[b],11*L+Q(c[b],10**b)-Q(c[a],10**a)
    return 110*H+10**a*k[a]-10**b*k[b],11*L+(Q(j[b],10**b)-Q(j[a],10**a))/10


def check(q,r,g,ports,a,b):
    x,y=weights(q,a,b); xx,yy=weights(r,a,b)
    u,v=source(a,b,g,ports)
    A,B=(11,Q(11,10)) if g else (2,Q(2))
    assert xx==A*x+u and yy==B*y+v
    if g and all(ports[i][0]+ports[i][1]==1 and ports[i][2]==9*ports[i][0] for i in (a,b)):
        assert (xx//10**a)%11==0 and (yy*10**b).denominator==1 and int(yy*10**b)%11==0
    return u,v


def controls():
    rng=Random(19620261231); steps=0; counts=[0,0]; intervals=0; opposite=0; parity=[0,0]
    for _ in range(4000):
        n=rng.randrange(4,61); z=rng.randrange(10**(n-1),10**n)
        ds=list(map(int,str(z)[::-1])); q=[x+y for x,y in zip(ds,ds[::-1])]
        low,d=trace(q); g=low[-1]; ext=d+([g] if g else [])
        actual=z+int(str(z)[::-1]); assert int(''.join(map(str,ext[::-1])))==actual
        r=[x+y for x,y in zip(ext,ext[::-1])]; h=n//2
        ports=[state(q,g,low,d,i) for i in range(h+1)]
        # Original Terminal / terminalExtra / terminalCenter, all four cases.
        l,H,p=ports[-1]; c=q[h] if n%2 else None
        if c is None: assert l==H
        else: assert c%2==0 and (c+l)//10==H
        if g and c is not None: assert r[h]==(c+l)%10+p
        if g and c is None: assert r[h]==2*p
        if not g and c is not None: assert r[h]==2*((c+l)%10)
        parity[n%2]+=1; counts[g]+=1; steps+=1
        for _ in range(5):
            a,b,c=sorted(rng.sample(range(h+1),3))
            u,v=check(q,r,g,ports,a,b); U,V=check(q,r,g,ports,b,c); w,W=check(q,r,g,ports,a,c)
            assert (u+U,v+V)==(w,W)
            intervals+=3
            if g and all(ports[i][0]+ports[i][1]==1 and ports[i][2]==9*ports[i][0] for i in (a,b)):opposite+=1
    print('actual integer controls',steps,'F/G',counts,'even/odd',parity,'intervals',intervals,'opposite-G',opposite)


def exterior_control():
    # Existing P29 exterior from P29NeutralOddRelay.lean A0; not a full center.
    P=[1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4]
    n=36; q=P+[9]*(n-len(P)); start=q[:]; inputs=[]; outputs=[]; caps=[]
    # Use two nested cuts within the same nine stock and check both ledgers.
    cuts=[32,36]; accum=[(Q(1),Q(1),Q(0),Q(0)) for _ in cuts]
    for _ in range(11):
        low,a=trace(q); L=low[-1]; high=[0]*(n+1); high[n]=1-L; b=[0]*n
        for i in range(n-1,-1,-1):high[i],b[i]=divmod(q[i]+high[i+1],10)
        g=high[0]; inputs.append(g); outputs.append(L)
        delay=[g]+b if g else [0]*(n+1)
        ports=list(zip(low,high,delay)); r=[a[i]+(delay[i] if g else b[i]) for i in range(n)]
        A,B=(11,Q(11,10)) if g else (2,Q(2))
        for k,c in enumerate(cuts):
            u,v=check(q,r,g,ports,0,c)
            M,N,U,V=accum[k]; accum[k]=(A*M,B*N,A*U+u,B*V+v)
        q=r
    assert q==start and inputs==list(map(int,'00001110001')) and outputs==list(map(int,'00111010011'))
    for c,(M,N,U,V) in zip(cuts,accum):
        x,y=weights(start,0,c)
        assert (x,y)==(-U/(M-1),-V/(N-1))
        caps.append((c,str(x),str(y)))
    print('P29 nested-cap exact reconstruction',caps)


if __name__=='__main__':
    controls(); exterior_control()
