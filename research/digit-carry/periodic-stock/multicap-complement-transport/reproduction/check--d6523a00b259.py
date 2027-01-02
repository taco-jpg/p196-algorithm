"""Independent integer checks of complement transport and actual carry cut identities.
No all-time or kernel certificate is claimed."""
import random
from itertools import product

rng = random.Random(96520270101)

def selector(q, closed=False, bounds=None):
    k=len(q)
    s=0; L=0; U=9
    for j,v in enumerate(q):
        lx,hx,ly,hy = bounds[j] if bounds else (0,9,0,9)
        L=max(L,lx-s,v-hy-s)
        U=min(U,hx-s,v-ly-s)
        s+=9-v
    if closed and s != 0: return []
    return list(range(L,U+1))

def brute(q,closed=False,bounds=None):
    k=len(q); out=[]
    for xs in product(range(10),repeat=k):
        ys=[v-x for x,v in zip(xs,q)]
        if not all((0<=y<=9) for y in ys): continue
        if bounds and not all(lx<=x<=hx and ly<=y<=hy for x,y,(lx,hx,ly,hy) in zip(xs,ys,bounds)):continue
        if any(ys[i]+xs[i+1]!=9 for i in range(k-1)): continue
        if closed and ys[-1]+xs[0]!=9: continue
        out.append(xs[0])
    return sorted(out)

nselectors=0
for k in range(1,5):
    for _ in range(160):
        q=[rng.randrange(19) for _ in range(k)]
        bounds=[(rng.randrange(2),9,rng.randrange(2),9) for _ in q]
        for closed in [False,True]:
            assert selector(q,closed,bounds)==brute(q,closed,bounds)
            nselectors+=1

def digits(n):return list(map(int,str(n)[::-1]))
def pairs(d):return [x+y for x,y in zip(d,d[::-1])]

def matching(d):
    """Pick arbitrary disjoint complement pairs of actual canonical digits."""
    rem=list(range(len(d)));rng.shuffle(rem); edges=[]; caps=[]
    while rem:
        i=rem.pop()
        if rng.random()<.18: caps.append(i);continue
        partner=next((j for j in rem if d[j]+d[i]==9),None)
        if partner is None:caps.append(i)
        else:rem.remove(partner);edges.append((i,partner))
    return edges,caps

def budget(d, m, a,b):
    N=len(d);q=pairs(d)
    S=set(range(a,b))|set(range(N-b,N-a))
    assert len(S)==2*(b-a)
    edges,caps=m
    inside=sum(i in S and j in S for i,j in edges)
    boundary=[d[i] for i,j in edges if i in S and j not in S]+[d[j] for i,j in edges if j in S and i not in S]+[d[i] for i in caps if i in S]
    K=len(boundary);Q=sum(q[a:b]);A=Q-9*(b-a)
    assert 2*(b-a)==2*inside+K
    assert Q==9*inside+sum(boundary)
    assert abs(2*A)<=9*K
    return A,K

flat=grow=0
for _ in range(1600):
    L=rng.randrange(4,100)
    n=rng.randrange(10**(L-1),10**L);d=digits(n);q=pairs(d)
    c=[0];r=[]
    for v in q:
        t=v+c[-1]; r.append(t%10);c.append(t//10)
    g=c[-1]
    if g:r.append(1)
    assert r==digits(n+int(str(n)[::-1]))
    q1=pairs(r); m0=matching(d);m1=matching(r)
    for _ in range(8):
        a=rng.randrange(1,L//2);b=rng.randrange(a+1,L//2+1);k=b-a
        A,K=budget(d,m0,a,b); B,K1=budget(r,m1,a,b)
        if g:
            T=sum(c[i+1]+c[L-i+1] for i in range(a,b))
            e=lambda i:q[i-1]+c[i]-c[L-i+1]
            delta=20;grow+=1
        else:
            T=sum(c[i+1]+c[L-i] for i in range(a,b))
            e=lambda i:c[i]-c[L-i]
            delta=2;flat+=1
        assert B==2*A+9*k-9*T+e(a)-e(b)
        assert abs(e(a)-e(b))<=delta
        assert 18*abs(k-T)<=18*K+9*K1+2*delta
        if T in (0,2*k):assert 18*k<=18*K+9*K1+2*delta
print(f'PASS: {nselectors} selector-vs-direct controls; {flat} flat and {grow} growth cut identities on actual reverse-add.')

macros=0
for _ in range(400):
    L=rng.randrange(4,100);n=rng.randrange(10**(L-1),10**L)
    a=rng.randrange(1,L//2);b=rng.randrange(a+1,L//2+1);k=b-a
    A0,K0=budget(digits(n),matching(digits(n)),a,b)
    m=rng.randrange(1,35); D=E=Delta=0
    for t in range(m):
        d=digits(n);L=len(d);q=pairs(d);c=[0]
        for v in q:c.append((v+c[-1])//10)
        if c[-1]:
            T=sum(c[i+1]+c[L-i+1] for i in range(a,b))
            e=lambda i:q[i-1]+c[i]-c[L-i+1];delta=20
        else:
            T=sum(c[i+1]+c[L-i] for i in range(a,b))
            e=lambda i:c[i]-c[L-i];delta=2
        D=2*D+k-T;E=2*E+e(a)-e(b);Delta=2*Delta+delta
        n+=int(str(n)[::-1])
    Am,Km=budget(digits(n),matching(digits(n)),a,b)
    assert Am==2**m*A0+9*D+E
    assert abs(18*D)<=9*(2**m*K0+Km)+2*Delta
    macros+=1
print(f'PASS: {macros} variable-time whole-integer macro identities.')
