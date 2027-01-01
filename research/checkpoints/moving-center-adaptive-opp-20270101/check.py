from itertools import product
from random import Random

P=(None,3,2,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0)
def fold(n):
    s=str(n)
    return [int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
def realize(q,c=None):
    hi=[min(x,9) for x in q];lo=[x-y for x,y in zip(q,hi)]
    return int(''.join(map(str,hi+([] if c is None else [c])+lo[::-1])))
def phase(x): return min(4,x.bit_length())
def phi(q,a,M,b):
    for j in range(a,len(q)):
        if q[j]!=b: return max(4,4*(M-j)+phase(abs(q[j]-b)))
    return 4
rows=checks=trajectories=0
for m in range(1,4):
    for q in product(range(19),repeat=m):
        if q[0]==0: continue
        for c in (None,*range(10)):
            n=realize(q,c);out=n+int(str(n)[::-1]);qq=fold(out)
            g=len(str(out))>len(str(n));rows+=1
            assert P[qq[0]]-P[q[0]] >= (1 if g else -1)
            for a in range(1,m+1):
                b=q[a-1]
                if b not in (0,18): continue
                for M in (m,m-1):
                    assert phi(qq,a,M,b)<=phi(q,a,M,b)+(not g)
                    checks+=1
rng=Random(196)
for _ in range(1000):
    b=rng.choice((0,18));a=rng.randrange(1,6);m=a+rng.randrange(1,40)
    q=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(a-1)]
    q[-1]=b
    if q[0]==0: continue
    q += [b]*(m-a)
    n=realize(q,rng.choice((None,*range(10))));F=0;trajectories+=1
    for t in range(100):
        q=fold(n)
        if q[a-1]!=b: break
        out=n+int(str(n)[::-1]);qq=fold(out)
        g=len(str(out))>len(str(n));F+=not g
        assert phi(qq,a,m,b)<=4+F
        n=out;checks+=1
print(rows,trajectories,checks)
assert (rows,trajectories,checks)==(75438,892,40488)

def rev(x,k): return int(str(x).zfill(k)[::-1])
def opp(x,k):
    S=x+rev(x,k);C=10**k-1
    assert S!=C
    return int(S<C)
def step(x,k,g):
    A=opp(x,k);B=1-A;Q=10**k
    return x+rev(x,k)+A-B*Q+g*(9-9*B)*Q,k+g
def last_pair(x,k):
    assert k%2==0
    s=str(x).zfill(k)
    return int(s[k//2-1])+int(s[k//2])
def local(z,c,a):
    b=(z+a)//10;h=(2*c+b)//10
    l=(z+a)%10;r=(z+h)%10;d=(2*c+b)%10
    return l+r,d,d+r
bad=0
for z,c,a in product(range(19),range(10),range(2)):
    zz,cc,Y=local(z,c,a)
    if Y in (4,14):
        bad+=1
        assert all(local(zz,cc,aa)[2] not in (4,14) for aa in (0,1))
assert bad==38
for c in range(10):
    y,k=step(c,1,1)
    if last_pair(y,k) in (4,14):
        z,k=step(c,1,0);y,k=step(z,k,1)
        assert last_pair(y,k) not in (4,14)
realchecks=0
for k in range(1,5):
    for x in range(10**k):
        if x+rev(x,k)==10**k-1: continue
        A=opp(x,k)
        for g in (0,1):
            q=[18 if g else 1,18 if A else 0,9]
            hi=[min(v,9) for v in q];lo=[v-w for v,w in zip(q,hi)]
            n=int(''.join(map(str,hi))+str(x).zfill(k)+''.join(map(str,lo[::-1])))
            out=n+int(str(n)[::-1]);s=str(out)
            y,kk=step(x,k,g)
            assert len(s)==k+6+g and len(s[3:-3])==kk and int(s[3:-3])==y
            assert not g or y+rev(y,kk)!=10**kk-1
            realchecks+=1
assert realchecks==22000
for c in range(10):
    x,k=c,1;f=g=0
    for cycle in range(100):
        x,k=step(x,k,0);f+=1
        y,kk=step(x,k,1)
        if last_pair(y,kk) in (4,14):
            x,k=step(x,k,0);f+=1
            y,kk=step(x,k,1)
        assert last_pair(y,kk) not in (4,14)
        x,k=y,kk;g+=1
        x,k=step(x,k,0);f+=1
        assert x+rev(x,k)!=10**k-1
        x,k=step(x,k,1);g+=1
        assert k%2==1 and g<=f
print("PASS 380 local port triples; 38 bad; 22000 physical one-step embeddings; 1000 controlled cycles")
