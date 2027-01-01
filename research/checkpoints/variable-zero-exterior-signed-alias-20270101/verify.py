"""Exact decimal checks for variable zero-exterior returns and signed aliases.
Python stdlib only. Finite tests are not an existence proof.
"""
from itertools import product
from random import Random
from collections import Counter

def reverse(n): return int(str(n)[::-1])
def step(n): return n + reverse(n)
def R(n, L):
    assert 0 <= n < 10**L
    return int(str(n).zfill(L)[::-1])
def columns(n):
    s = list(map(int, str(n)))
    return [a+b for a,b in zip(s,s[::-1])]
def realize(q):
    N = len(q)
    assert q == q[::-1] and 0 < q[0] <= 18 and all(0 <= x <= 18 for x in q)
    d = [0]*N
    for i in range(N//2):
        d[-1-i] = min(9,q[i]); d[i] = q[i]-d[-1-i]
    if N%2:
        assert q[N//2]%2 == 0
        d[N//2] = q[N//2]//2
    n = sum(a*10**i for i,a in enumerate(d))
    assert columns(n) == q
    return n

def macro(K,L):
    Q=10**L; S=K+R(K,L)
    if S>=Q or S==R(S,L): return None
    T=S+R(S,L)
    if T>=Q:
        V=T-Q; U=V+R(V,L)
        if U>=Q or U==R(U,L): return None
        return 'A',U+R(U,L)+1,L+1
    if T==R(T,L): return None
    U=T+R(T,L)
    if U<Q: return None
    V=U-Q; Z=V+R(V,L)
    if Z<Q: return None
    W=Z-Q
    return 'B',W+10*R(W,L)+1,L+2

def check_macros(K,L,limit=100):
    n=10**(L+1)+10*K; word=''; rows=[n]
    for _ in range(limit):
        m=macro(K,L)
        if m is None: break
        kind,K,L=m; word+=kind
        for c in (4 if kind=='A' else 5)*'x':
            n=step(n); assert n!=reverse(n); rows.append(n)
        assert n==10**(L+1)+10*K
    return word,rows

def alias(b):
    """b includes endpoint zeros, and b[1]=b[N]=1."""
    N=len(b)-2
    assert b[0]==b[-1]==0 and b[1]==b[-2]==1
    assert all(x in (-1,0,1) for x in b)
    A=[0]
    for i in range(1,N+1): A.append(A[-1]+b[i]-b[N+1-i])
    q=[9*A[i]+10*b[i+1]+b[N-i] for i in range(N)]
    r=[9*A[i]+b[i]+b[N-i] for i in range(N+1)]
    if min(q+r)<0 or max(q+r)>18: return None
    if (N%2 and q[N//2]%2) or (N%2==0 and r[N//2]%2): return None
    assert q==q[::-1] and r==r[::-1]
    assert all(a in (0,1,2) for a in A)
    assert sum(x*10**i for i,x in enumerate(q))==sum(x*10**i for i,x in enumerate(r))
    return q,r,A

def recover_raw(y,N):
    """The unique admissible fixed-width symmetric raw word for y, if any."""
    q=[]
    while N>=2:
        base=10**(N-1)+1; v=y%10
        choices=[x for x in (v,v+10) if x<=18 and 0<=y-x*base<=2*(10**(N-1)-10)]
        if len(choices)!=1: return None
        x=choices[0];q.append(x);y=(y-x*base)//10;N-=2
    if N==0: return q+q[::-1] if y==0 else None
    if y<=18 and y%2==0: return q+[y]+q[::-1]
    return None

def check_alias(q,r):
    n=realize(r); m=realize(q)
    assert len(str(n))==len(str(m))+1 and str(n)[0]=='1' and str(n)[-1]=='0'
    assert step(n)==step(m)
    assert recover_raw(step(n),len(q))==q
    assert (step(n)!=reverse(step(n))) == (max(r)>=10)
    # Exact incompatible head waveform: first four steps flat, fifth grows.
    x=n; width=len(str(x)); heads=[]; growth=[]
    for i in range(5):
        heads.append(columns(x)[0]); x=step(x); growth.append(len(str(x))-width);width=len(str(x))
    assert heads[:4]==[1,2,4,8] and heads[4] in (16,17)
    assert growth==[0,0,0,0,1]
    assert macro(n//10-10**(len(r)-2),len(r)-2) is None
    return n,m

def block_lift(blocks, bits):
    """Any block list; each nonnegative m gives a height-two excursion,
    None gives one 2-loop. Full true even source width and odd target center.
    """
    uv=[(1,1)]
    residues=[1]
    for m in blocks:
        if m is None:
            uv.append((1,1));residues.append(1)
        else:
            assert m>=0
            uv.extend([(1,0),(0,-1),(-1,-1)]+[(-1,-1)]*m+[(-1,0),(0,1),(1,1)])
            residues.extend([0,9,8]+[8]*m+[9,0,1])
    k=len(uv);N=2*k
    b=[0]+[u for u,v in uv]+[v for u,v in uv[::-1]]+[0]
    q,r,A=alias(b)
    # r[0]=1, interior r[i]=residues[i]+residues[i-1], center=2.
    assert r[0]==1 and r[k]==2*residues[-1]
    assert all(r[i]==residues[i]+residues[i-1] for i in range(1,k))
    e=[1]+[0 if x==0 else 1 if x==9 else next(bits) for x in residues[1:]]
    source=[x+9*z for x,z in zip(residues,e)];source+=source[::-1]
    seed=realize(source); assert seed!=reverse(seed) # outer 9 vs 1
    n=step(seed);assert columns(n)==r and len(str(n))==N+1 and str(n)[0]=='1' and str(n)[-1]=='0'
    assert n!=reverse(n)
    short=realize(q)
    assert step(n)==step(short)
    if any(m is not None for m in blocks): assert step(n)!=reverse(step(n))
    return seed,n,short,step(n)

def main():
    seeds=[(675380,6),(794366445,10),(37489532912591614693,20),(98688491361352349294629379412498574224,40)]
    for K,L in seeds:
        w,rows=check_macros(K,L)
        print('mixed seed',rows[0],w,'clocks',len(rows)-1)
    counts=Counter()
    for N in range(2,15):
        for v in product((-1,0,1),repeat=N-2):
            a=alias([0,1,*v,1,0])
            if a is None: continue
            q,r,A=a;check_alias(q,r);counts['alias']+=1
            if max(r)>=10: counts['safe_next']+=1
    print('all signed debt words through short width 14:',dict(counts))
    rng=Random(1126)
    for j in range(200):
        blocks=[None if rng.randrange(3)==0 else rng.randrange(20) for _ in range(rng.randrange(1,20))]
        block_lift(blocks,(rng.randrange(2) for _ in iter(int,1)))
    x=block_lift([0,None,3,None,1],(0 for _ in iter(int,1)))
    print('nonuniform G/F alias example:',x)
    print('PASS 200 arbitrary-block finite checks; no all-time renewal asserted')

if __name__=='__main__': main()
