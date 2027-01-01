"""Independent numerical audit of the folded transducer and gap charges.
Finite tests, not an all-time existence certificate or a Lean proof.
"""
from itertools import product
from random import Random


def realize(q, c):
    hi = ''.join(str(min(9,x)) for x in q)
    lo = ''.join(str(x-min(9,x)) for x in reversed(q))
    return int(hi + ('' if c is None else str(c)) + lo)


def fold(n):
    w = list(map(int,str(n)))
    return tuple(w[i]+w[-1-i] for i in range(len(w)//2)), (w[len(w)//2] if len(w)%2 else None)


def alt(seq):
    return sum((-1)**i*x for i,x in enumerate(seq))


def cat(q):
    return 0 if q==0 else 1 if q==11 else 2 if q<=9 else 3


def mask(q):
    return sum(1<<x for x in set(map(cat,q)))


def walks(q,c,g):
    # Independent iterative physical state enumeration, storing full paths.
    rows=[(0,g,1 if g else 0,[],[(0,g,1 if g else 0)])]
    for x in q:
        out=[]
        for l,h,d,qs,ports in rows:
            ll,lo=divmod(x+l,10)
            for hh in (0,1):
                H,hi=divmod(x+hh,10)
                if H==h:
                    nxt=(ll,hh,hi if g else 0)
                    out.append((*nxt,qs+[lo+(d if g else hi)],ports+[nxt]))
        rows=out
    for l,h,d,qs,ports in rows:
        if c is None:
            if l==h:
                yield tuple(qs),d if g else None,ports
        else:
            H,mid=divmod(2*c+l,10)
            if H==h:
                yield tuple(qs+[mid+d] if g else qs),None if g else mid,ports


def check(q,c):
    n=realize(q,c)
    assert fold(n)==(tuple(q),c)
    p=n+int(str(n)[::-1]); g=len(str(p))-len(str(n))
    accepted=[(G,qq,cc,ports) for G in (0,1) for qq,cc,ports in walks(q,c,G)]
    assert len(accepted)==1,(q,c,accepted)
    G,qq,cc,ports=accepted[0]
    assert G==g and (qq,cc)==fold(p)
    assert (str(p)==str(p)[::-1]) == ((not g and all(x<=9 for x in [*q]+([] if c is None else [2*c]))) or (g and all(x in (0,11) for x in [*q]+([] if c is None else [2*c]))))
    assert (sum(qq)+(cc or 0)-2*(sum(q)+(c or 0)))%9==0
    if c is not None:
        assert n%11==alt([*q,c])%11
    if c is None or n%11==0:
        assert p%11==0
    # Audit all nonempty gaps, leaving at least one head and one centre pair.
    for a in range(1,len(q)-1):
        for b in range(a+1,len(q)):
            l,h,d=ports[a]; ll,hh,dd=ports[b]
            assert (sum(qq[a:b])-2*sum(q[a:b])-(l-ll+hh-h+d-dd))%9==0
            if c is not None:
                rhs=alt(q[:a])+(-1)**a*alt(q[a:b])+(-1)**b*alt([*q[b:],c])
                assert rhs%11==n%11
    if len(q)>=3:
        # A G/odd transition adds a pair at the centre, moving the old first
        # central output into the gap when its fixed centre length is retained.
        head=qq[:1]; middle=qq[1:-1]; center=qq[-1:]
        assert len(middle)==len(q)-2+(g and c is not None)
        assert mask(middle)==mask(qq[1:len(q)-1]) | (mask(qq[len(q)-1:len(q)]) if g and c is not None else 0)


def main():
    total=0
    for m in range(1,4):
        for q in product(range(19),repeat=m):
            if not q[0]:continue
            for c in [None,*range(10)]:
                check(q,c);total+=1
    rng=Random(196)
    for _ in range(2000):
        m=rng.randrange(3,21)
        q=[rng.randrange(1,19),*(rng.randrange(19) for _ in range(m-1))]
        check(q,rng.choice([None,*range(10)]));total+=1
    print(f'PASS: {total} actual numerical rows, both candidate growth bits, true centre, palindrome test, and all internal charge cuts')

if __name__=='__main__':main()
