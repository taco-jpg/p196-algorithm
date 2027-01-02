import random,sys
from pathlib import Path
L=(1,0,0,1,0,1,0,1,1,0,1,0)
def decode(x,w,p):
    q=[]
    for _ in range(w):
        x,r=divmod(x,19);q.append(r)
    assert 0<=x<(10 if p else 1)
    return q+([2*x] if p else [])+q[::-1]
def encode(q):
    w=len(q)//2
    return sum(x*19**i for i,x in enumerate(q[:w]))+(q[w]//2*19**w if len(q)%2 else 0)
def step(q,t):
    w=len(q)//2;p=len(q)%2;l=L[t%12];g=int(t%4==0);h=1-l
    z=9*(1-l) if p else 9*l
    n=l+sum(x*10**i for i,x in enumerate(q)); c,d=divmod(n,10**len(q))
    if c!=h:return None
    D=[int(x) for x in str(d).zfill(len(q))[::-1]]
    if not g: a=D
    elif not p: a=D+[z]
    else:
        if D[0]!=z:return None
        a=D[1:]
    return [x+y for x,y in zip(a,a[::-1])]
checks=0
for w in range(6,10):
    for p in (0,1):
        f=Path(f'w{w}p{p}t48.txt');ls=f.read_text().splitlines();edges=[tuple(map(int,line.split()[1:])) for line in ls if line.startswith('EDGE ')]
        assert len(edges)==int(ls[0].split(' blocks=')[1].split()[0])
        rng=random.Random(20270102+2*w+p)
        for a,b in rng.sample(edges,min(len(edges),500)):
            q=decode(a,w,p)
            for t in range(24):
                q=step(q,t);assert q is not None;checks+=1
            assert encode(q)==b
            for t in range(24,48):
                q=step(q,t)
                if q is None:break
                checks+=1
            else:raise AssertionError('two blocks')
print('sampled whole-integer phase comparisons',checks)
