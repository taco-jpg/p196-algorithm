#!/usr/bin/env python3
"""Compact reference reproduction. No witness was found in the recorded run."""
from pathlib import Path
import itertools, random, json, sys
sys.set_int_max_str_digits(0)
table=Path("calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl")
a=list(map(int,table.read_text().split()))
p,b,m=a[:3]; G=a[3:3+p]
assert (p,b,m)==(8,39,20)
B=[bytes(a[3+p+i*b:3+p+(i+1)*b]) for i in range(p)]
W=[bytes(a[3+p+p*b+i*m:3+p+p*b+(i+1)*m]) for i in range(p)]
def norm(x,c=0):
    y=bytearray()
    for v in x:
        c,d=divmod(v+c,10); y.append(d)
    return bytes(y),c
def pair(x): return bytes(u+v for u,v in zip(x,x[::-1]))
def step(x):
    d,c=norm(x)
    if c: d+=bytes([c])
    else: d=d.rstrip(b"\x00")
    return pair(d)
def template(t,q,c):
    pre=B[t]+W[t]*q
    return pre+c+pre[::-1]
A=[norm(x)[1] for x in B]
L=[norm(W[t],A[t])[0] for t in range(p)]
R=[norm(W[t][::-1])[1] for t in range(p)]
M=[norm(B[t][::-1],R[t])[0][:1] if G[t] else b"" for t in range(p)]
def advance(t,c):
    d,h=norm(c,A[t]); e,_=norm(W[t][::-1],h)
    u=pair(L[t]+d+e+M[t]); j=(t+1)%p; k=0
    while len(u)>=2*m and u[:m]==W[j] and u[-m:]==W[j][::-1]:
        u=u[m:-m]; k+=1
    return j,u,k-1
def validate():
    rng=random.Random(8137); checks=0
    for t in range(p):
        for length in [0,1,2,3,4,7,19,20,39,40,41,100]:
            for symmetric in [False,True]:
                c=bytes(rng.randrange(19) for _ in range(length))
                if symmetric:
                    h=c[:length//2]
                    c=h+(bytes([2*rng.randrange(10)]) if length%2 else b"")+h[::-1]
                for q in [1,2,5]:
                    j,u,dq=advance(t,c)
                    assert step(template(t,q,c))==template(j,q+dq,u)
                    checks+=1
    return checks
def check_cycle(t,c,T,gain):
    assert T>0 and T%8==0 and gain>0 and T==80*gain
    z=template(t,T,c)
    for _ in range(T): z=step(z)
    assert z==template(t,T+gain,c)
    n=sum(v*10**i for i,v in enumerate(template(t,T,c)))
    for _ in range(T):
        s=str(n); assert s!=s[::-1]; n+=int(s[::-1])
    assert n==sum(v*10**i for i,v in enumerate(z))
    return dict(phase=t,centre=list(c),period=T,gain=gain,reference_reserve=T)
def walk(t,c,steps=1000,width=240):
    seen={}; r=0
    for i in range(steps+1):
        if len(c)>width: return ("width",i,None)
        key=(t,c)
        if key in seen:
            j,s=seen[key]; return ("cycle",i,check_cycle(t,c,i-j,r-s))
        seen[key]=(i,r)
        if i==steps: break
        t,c,d=advance(t,c); r+=d
    return ("horizon",steps,None)
def candidates():
    for t in range(8):
        for h in range(2):
            for u in itertools.product(range(19),repeat=h):
                x=bytes(u); yield t,x+x[::-1]
                for mid in range(0,19,2): yield t,x+bytes([mid])+x[::-1]
    rng=random.Random(902735)
    for _ in range(1000):
        t=rng.randrange(8); h=rng.randrange(41)
        x=bytes(rng.randrange(19) for _ in range(h))
        mid=bytes([2*rng.randrange(10)]) if rng.randrange(2) else b""
        yield t,x+mid+x[::-1]
if __name__=="__main__":
    print("independent one-step controls",validate(),flush=True)
    status={}; longest=0
    for t,c in candidates():
        why,i,cycle=walk(t,c)
        status[why]=status.get(why,0)+1; longest=max(longest,i)
        if cycle:
            print("WITNESS",json.dumps(cycle),flush=True); break
    print(json.dumps(dict(status=status,longest=longest)))
