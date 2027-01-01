"""Exact arithmetic regression checks for chiral two-front interface identities.
Not an existence search or a Lean kernel proof. Python 3, standard library only.
Coordinates are low-digit-first; every local clock is complement-normalized.
"""
from collections import defaultdict
from itertools import product
from random import Random


def sc(s):
    assert s != 9 and 0 <= s <= 18
    return 18 - 2*s + 18*(s >= 10)


def clock(s, left, right, g):
    n = len(s)
    lo = [int(left >= 10)] + [0]*n
    hi = [0]*n + [int(right >= 10)]
    for i, v in enumerate(s):
        lo[i+1] = (v+lo[i])//10
    for i in range(n-1, -1, -1):
        hi[i] = (s[i]+hi[i+1])//10
    u = [v+lo[i]-10*lo[i+1] for i,v in enumerate(s)]
    v = [x+hi[i+1]-10*hi[i] for i,x in enumerate(s)]
    out = [18-u[i]-(v[i-g] if i >= g else left-9*(left>=10)) for i in range(n)]
    assert all(0 <= x <= 18 for x in out)
    return out,lo,hi,u,v


def poly(seq, ref, origin):
    return {i-origin:a-b for i,(a,b) in enumerate(zip(seq,ref)) if a!=b}


def add(out, p, shift=0, scale=1):
    for i,a in p.items():
        out[i+shift] += scale*a


def check(left,right,core,g,origin_delta=0):
    p = 5
    s = [left]*p + list(core) + [right]*p
    origin = p + origin_delta
    ref = [left if i < origin else right for i in range(len(s))]
    cref = [int(x>=10) for x in ref]
    out,lo,hi,u,v = clock(s,left,right,g)
    d = poly(s,ref,origin)
    l = poly(lo[1:],cref,origin)
    r = poly(hi[:-1],cref,origin)
    got = poly(out,[sc(x) for x in ref],origin)
    delta,dc = right-left,int(right>=10)-int(left>=10)
    want = defaultdict(int)
    add(want,d,0,-1);add(want,d,g,-1)
    add(want,l,1,-1);add(want,l,0,10)
    add(want,r,g-1,-1);add(want,r,g,10)
    want[0] += g*(delta-9*dc)+dc
    want[g-1] -= dc
    assert got == {i:a for i,a in want.items() if a}, (left,right,core,g,got,want)
    q, k = sum(d.values()), sum(l.values())+sum(r.values())
    assert sum(got.values()) == -2*q+9*k+g*(delta-9*dc)
    def alt(z): return sum(a*((-1)**(i%2)) for i,a in z.items())
    j = 2*alt(d)+delta
    jnew = 2*alt(got)+sc(right)-sc(left)
    assert (jnew-(-2*j if not g else 0))%11==0
    # Actual paired-digit mismatch flux; finite sum because both tails reset.
    if g:
        diff = sum(u[i]-(v[i-1] if i else left-9*(left>=10)) for i in range(len(s)))
        assert diff == delta-11*dc-9*(sum(l.values())-sum(r.values()))
        if left==6 and right!=6 and right in (0,2,4,8,10,14,16,18):
            assert diff != 0
    return out,lo,hi


def ends(s):
    I=[i for i,x in enumerate(s) if x!=6]
    return (I[0],I[-1]) if I else None


def front_check(core):
    p=5;s=[6]*p+list(core)+[6]*p
    E=ends(s)
    f,l,r,_,_=clock(s,6,6,0)
    z,*_=clock(s,6,6,1)
    if E is None:
        assert ends(f) is None and ends(z) is None
        return
    a,b=E
    assert ends(f)==(a-r[a],b+l[b+1])
    J=[i for i,x in enumerate(s) if x not in (6,15)]
    if not J: assert ends(z) is None
    else:
        i,j=ends(z)
        assert (i,j)==(J[0],J[-1]+1)
        assert 2<=z[i]<=13 and 2<=z[j]<=13
        assert z[i] not in (6,15) and z[j] not in (6,15)
    # Three flat clocks can expose a ghost front only via 5,8,1,15.
    Ehist=[E];shist=[s];rh=[]
    for _ in range(3):
        t,ll,rr,_,_=clock(shist[-1],6,6,0)
        # Width three exhaustive inputs and 5-cell guard suffice here.
        Ehist.append(ends(t));shist.append(t);rh.append(rr)
    a3=Ehist[-1][0]
    if shist[-1][a3]==15:
        assert [z[0] for z in Ehist]==[a]*4
        assert [z[a] for z in shist]==[5,8,1,15]
        assert [z[a+1] for z in rh]==[0,1,1]


def full_step(n):
    return n+int(str(n)[::-1])


def physical_check(rng):
    # Test every possible center parity and the actual overflow decision.
    for N in range(2,41):
        for _ in range(100):
            digits=[rng.randrange(10) for _ in range(N-1)]+[rng.randrange(1,10)]
            n=sum(x*10**i for i,x in enumerate(digits))
            s=[a+b for a,b in zip(digits,digits[::-1])]
            c=0;y=[]
            for x in s:
                c,z=divmod(x+c,10);y.append(z)
            if c:y.append(c)
            assert sum(x*10**i for i,x in enumerate(y))==full_step(n)
            # Scalar gap at true center: if both incoming carries reset, the new
            # center is precisely the ordinary constant scalar successor.
            if N>=12:
                b=rng.choice((6,12));m=N//2
                q=s[:2]+[b]*(m-2);s=q+([b] if N%2 else [])+q[::-1]
                low=[];high=[]
                for i,x in enumerate(q):
                    h=min(x,9);l=x-h;low.append(l);high.append(h)
                d=low+([b//2] if N%2 else [])+high[::-1]
                assert d[-1]>0
                n=sum(x*10**i for i,x in enumerate(d))
                y=list(map(int,str(full_step(n))[::-1]));s1=[a+b for a,b in zip(y,y[::-1])]
                assert s1[len(s1)//2] == (12 if b==6 else 6)


if __name__=='__main__':
    for core in product(range(19),repeat=3): front_check(core)
    rng=Random(196)
    for _ in range(12000):
        tails=[x for x in range(19) if x!=9]
        l,r=rng.choice(tails),rng.choice(tails)
        n=rng.randrange(1,16);core=[rng.randrange(19) for _ in range(n)]
        check(l,r,core,rng.randrange(2),rng.randrange(n+1))
    physical_check(rng)
    print('PASS: 6859 exhaustive width-3 endpoint profiles; 12000 exact Laurent/charge/flux checks; 3900 original integer steps plus true-center checks.')
