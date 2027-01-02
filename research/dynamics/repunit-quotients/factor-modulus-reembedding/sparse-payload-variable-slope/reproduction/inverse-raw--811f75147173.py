"""Exact inverse relations for original decimal raw pair-sum dynamics.
Paper-level derivation and regression; not a Lean certificate."""
from itertools import product
from collections import defaultdict


def norm(q):
    c=0;d=[];bits=[]
    for x in q:
        c,y=divmod(x+c,10);bits.append(c);d.append(y)
    if c:d.append(c)
    assert d[-1]>0
    return d,bits


def raw(d):return tuple(x+y for x,y in zip(d,d[::-1]))
def valid(q):return bool(q) and q[0]>0 and tuple(q)==tuple(q[::-1]) and all(0<=x<=18 for x in q) and (len(q)%2==0 or q[len(q)//2]%2==0)
def step(q):return raw(norm(q)[0])


def predecessors(p,g,safe_only=True):
    """All valid raw q with normalization growth g and resulting raw p.
    g in {0,1}; tests actual output palindrome, not raw symmetry."""
    p=tuple(p);assert valid(p) and g in (0,1)
    n=len(p)-g
    if n<1:return
    half=[]
    def emit(center=None):
        q=tuple(half+([] if center is None else [center])+half[::-1])
        assert valid(q)
        d,c=norm(q);assert c[-1]==g and raw(d)==p
        if not safe_only or d!=d[::-1]:yield q
    # a is the incoming carry at the low source position; b is the outgoing
    # carry at the high source position; h is the previous high digit (or
    # the true new leading digit 1 for the first growing pair).
    def go(i,a,b,h):
        j=n-1-i
        if i>j:
            if a==b and (not g or p[i]==2*h):yield from emit()
            return
        if i==j:
            # For growth, the center source digit pairs with the previous
            # high digit. For flat, it pairs with itself.
            if not g and p[i]%2:return
            d=p[i]-h if g else p[i]//2
            x=d-a+10*b
            if 0<=d<=9 and 0<=x<=18 and (i>0 or x>0) and x%2==0:
                yield from emit(x)
            return
        for alpha,beta in product((0,1),repeat=2):
            if g:
                d=p[i]-h
                x=d-a+10*alpha
            else:
                k=p[i]-a-beta+10*(alpha+b)
                if k%2:continue
                x=k//2;d=x+a-10*alpha
            H=x+beta-10*b
            if not (0<=x<=18 and 0<=d<=9 and 0<=H<=9 and (i>0 or x>0)):continue
            half.append(x)
            yield from go(i+1,alpha,beta,H)
            half.pop()
    yield from go(0,0,g,1 if g else 0)


def reduce_growth(p):
    """Unique bounded deconvolution P=(1+z)R, if it exists."""
    if len(p)<3 or len(p)%2==0 or not 1<=p[0]<=9:return None
    r=[p[0]]
    for x in p[1:-1]:
        d=x-r[-1]
        if not 0<=d<=9:return None
        r.append(d)
    if r[-1]!=p[-1] or r!=r[::-1]:return None
    return tuple(r)


def image(r):return (r[0],)+tuple(a+b for a,b in zip(r,r[1:]))+(r[-1],)
def balanced(r):return r is not None and len(r)%4==0 and all(sum(r[j::len(r)//4])==18 for j in range(len(r)//4))


def mask_predecessors(r):
    """All even-width growth predecessors of a bounded image; use paper
    theorem that outgoing carries MUST be symmetric, not only sufficient."""
    n=len(r);assert n%2==0 and r==r[::-1] and 1<=r[0]<=9
    for left in product((0,1),repeat=n//2-1):
        left=(1,)+left;b=left+left[::-1]
        q=tuple(x+9*c for x,c in zip(r,b))
        if any(x==9 and (b[i]!=(b[i-1] if i else 0)) for i,x in enumerate(q)):continue
        d,c=norm(q)
        assert tuple(c)==b and raw(d)==image(r)
        yield q


def integer(d):return int(''.join(map(str,d[::-1])))
def lift_high(r):
    """All-high mask, rank-retained predecessor for any balanced R.
    Its physical digit-column sums are 27, unlike the earlier mass-18 lift."""
    assert balanced(r);e=len(r)//4;n=4*e;q=tuple(x+9 for x in r)
    d=[None]*n
    for j in range(e):
        k=e-1-j
        if j>k:continue
        inds=list(range(j,n,e))
        if j==k:
            for i in inds:
                h=n-1-i
                if i<h:d[i]=q[i]-9;d[h]=9
        else:
            slack=27-sum(q[i]-9 for i in inds)
            for i in inds:
                lo=q[i]-9;v=min(slack,9-lo);slack-=v
                d[i]=lo+v;d[n-1-i]=q[i]-d[i]
            assert slack==0
    assert d[-1]>0 and raw(d)==q and all(sum(d[j::e])==27 for j in range(e))
    N=integer(d);M=N+int(str(N)[::-1]);T=M+int(str(M)[::-1])
    D,c=norm(q);assert integer(D)==M and raw(D)==image(r)
    assert M!=int(str(M)[::-1]);assert all(x%(10**e-1)==0 for x in (N,M,T))
    return N,M


def test_inverse():
    total=targets=0
    for n in range(1,6):
        by=defaultdict(set)
        for h in product(range(19),repeat=(n+1)//2):
            q=h+h[:n//2][::-1]
            if not valid(q):continue
            d,c=norm(q);p=raw(d);g=c[-1]
            by[p,g].add(q);total+=1
            if g and n%2==0:
                r=reduce_growth(p)
                assert (r is not None)==(c==c[::-1])
                if r is not None:assert r==tuple(x-9*y for x,y in zip(q,c))
        for (p,g),expected in by.items():
            got=set(predecessors(p,g,False));assert got==expected,(p,g,got,expected)
            safe={q for q in expected if norm(q)[0]!=norm(q)[0][::-1]}
            assert set(predecessors(p,g,True))==safe
            if g and n%2==0 and (r:=reduce_growth(p)) is not None:assert set(mask_predecessors(r))==expected
            targets+=1
    print('complete inverse regression',total,'source tapes',targets,'target-growth pairs')


def check_returns():
    # Actual small double-rank renewal and long jump examples. All start
    # from explicit high-mask M, not a hypothetical substitution mid-orbit.
    examples={'16388361':[(12,3),(21,4)],'16833861':[(12,3),(21,4)],'55444455':[(10,3),(19,4)],'407790097704':[(10,4),(23,5)],'2308678228768032':[(11,5),(20,6)],'5418549009458145':[(12,5),(22,6)],'6695112662115966':[(9,5),(17,6)],'6160383993830616':[(10,5),(18,6)],'831663366138':[(39,7)],'86222268':[(24,5)],'814482284418':[(28,6)]}
    for s,expected in examples.items():
        r=tuple(map(int,s));e=len(r)//4;N,M=lift_high(r);seed=M;q=image(r);cal='';hits=[];x=M
        for t in range(1,expected[-1][0]+1):
            d,c=norm(q);p=raw(d);y=x+int(str(x)[::-1]);assert y==integer(d) and y!=int(str(y)[::-1]);x=y;cal+='G' if c[-1] else 'F'
            E=(len(p)-1)//4
            if E>e and len(p)==4*E+1 and balanced(R:=reduce_growth(p)):
                hits.append((t,E));e=E
                nxt=x+int(str(x)[::-1]);assert nxt%(10**e-1)==0 and nxt!=int(str(nxt)[::-1])
                h=[sum(c[j::e]) for j in range(e)]
                if c[-1]:assert (x%(10**e-1)==0)==(len(set(h))==1)
                print('entry',t,E,'retained',x%(10**e-1)==0,'carryfold',h)
                # For a growing arrival the unique inverse reduced word
                # and symmetric bit mask agree with actual predecessor.
                if c[-1]:assert c==c[::-1] and R==tuple(a-9*b for a,b in zip(q,c))
            q=p
        assert hits==expected,(s,hits,expected)
        print('seed',seed,'R',s,'calendar',cal,'returns',hits,'last',x)

def rank_carries(r,b):
    """All feasible cyclic rank carries for a balanced growth preimage.
    At most five initial values; no assumption of retained rank in M."""
    assert balanced(r) and r==r[::-1] and b==b[::-1] and b[0]==1
    e=len(r)//4
    h=[sum(b[j::e]) for j in range(e)]
    L=[sum(x*y for x,y in zip(r[j::e],b[j::e])) for j in range(e)]
    for k0 in range(5):
        k=[k0]
        for j in range(1,e):k.append(h[j]+2-k[-1])
        if k[0]+k[-1]!=h[0]+2 or any(not 0<=x<=4 for x in k):continue
        t=[10*k[j]-k[j-1] for j in range(e)]
        if all(L[j]<=t[j]<=18+9*h[j]-L[j] for j in range(e)):
            yield tuple(k)


def check_rank_carries():
    from random import Random
    rng=Random(615);count=0
    for e in range(2,7):
        for _ in range(80):
            A=[rng.randrange(1,9) for _ in range(e)];B=[9-x for x in A]
            r=tuple(A+B+B[::-1]+A[::-1]);h0=[1]+[rng.randrange(2) for _ in range(2*e-1)];b=tuple(h0+h0[::-1])
            Q=[sum(x+9*y for x,y in zip(r[j::e],b[j::e])) for j in range(e)]
            L=[sum(x*y for x,y in zip(r[j::e],b[j::e])) for j in range(e)]
            expected=set()
            for k in product(range(5),repeat=e):
                t=[10*k[j]-k[j-1] for j in range(e)]
                if all(L[j]<=t[j]<=Q[j]-L[j] and t[j]+t[e-1-j]==Q[j] for j in range(e)):expected.add(k)
            assert set(rank_carries(r,b))==expected
            count+=1
    print('first-order rank-carry equivalence regressions',count)


def factor_loss_lift(r,k):
    """Interior balanced R; cyclic k is any reflected word in {1,2} with
    k[0]=k[-1]=2 and at least one 1. Exact factor loss then same-rank recovery."""
    r=tuple(r);e=len(r)//4;w=4*e
    assert balanced(r) and r==r[::-1] and all(1<=x<=8 for x in r)
    assert len(k)==e and k[0]==k[-1]==2 and set(k)=={1,2}
    assert all(k[j]==k[(e-2-j)%e] for j in range(e))
    h=[k[j]+k[(j-1)%e]-2 for j in range(e)]
    t=[10*k[j]-k[(j-1)%e] for j in range(e)]
    b=[None]*w
    for j in range(e):
        jj=e-1-j
        if j>jj:continue
        inds=list(range(j,w,e))
        if j==jj:
            assert h[j] in (0,2)
            for i in inds:b[i]=0
            if h[j]:b[inds[0]]=b[inds[-1]]=1
        else:
            chosen=set(inds[:h[j]])
            for i in inds:b[i]=b[w-1-i]=int(i in chosen)
    assert b[0]==1 and b==b[::-1] and all(sum(b[j::e])==h[j] for j in range(e))
    q=tuple(x+9*y for x,y in zip(r,b))
    d=[None]*w
    for j in range(e):
        jj=e-1-j
        if j>jj:continue
        inds=list(range(j,w,e))
        if j==jj:
            for i in inds:
                ii=w-1-i
                if i<ii:d[i]=max(0,q[i]-9);d[ii]=q[i]-d[i]
        else:
            lo=[max(0,q[i]-9) for i in inds];hi=[min(9,q[i]) for i in inds]
            if j==0:lo[0]=hi[0]=9
            slack=t[j]-sum(lo)
            assert 0<=slack<=sum(y-x for x,y in zip(lo,hi))
            for i,l,u in zip(inds,lo,hi):
                v=min(slack,u-l);slack-=v;d[i]=l+v;d[w-1-i]=q[i]-d[i]
            assert slack==0
    assert d[-1]==r[0] and d[0]==9 and raw(d)==q
    assert [sum(d[j::e]) for j in range(e)]==t
    N=integer(d);M=N+int(str(N)[::-1]);T=M+int(str(M)[::-1]);D,c=norm(q)
    assert M==integer(D) and tuple(c)==tuple(b) and raw(D)==image(r)
    mod=10**e-1
    assert N%mod==0 and M%mod!=0 and T%mod==0
    assert T==11*integer(r)
    assert N!=int(str(N)[::-1]) and M!=int(str(M)[::-1])
    assert (T!=int(str(T)[::-1]))==any(x+y>=10 for x,y in zip(r,r[1:]))
    return N,M,T


def check_factor_loss():
    from random import Random
    rng=Random(1115);count=0
    for e in range(4,81):
        for trial in range(20):
            # Interior balanced R, including nonzero antisymmetric defects.
            a=[0]*e;b=[0]*e
            for j in range((e+1)//2):
                jj=e-1-j;S=9 if j==jj else rng.randrange(2,17)
                a[j]=rng.randrange(max(1,S-8),min(8,S-1)+1);b[j]=S-a[j]
                if j!=jj:
                    S=18-S;a[jj]=rng.randrange(max(1,S-8),min(8,S-1)+1);b[jj]=S-a[jj]
            r=tuple(a+b+b[::-1]+a[::-1]);k=[None]*e
            for j in range(e):
                jj=(e-2-j)%e
                if k[j] is None:k[j]=k[jj]=rng.randrange(1,3)
            k[0]=k[-1]=k[-2]=2
            if 1 not in k:k[1]=k[(e-3)%e]=1
            factor_loss_lift(r,k);count+=1
    r=tuple([4]*4+[5]*8+[4]*4);print('explicit loss/recovery e=4',factor_loss_lift(r,[2,1,2,2]))
    print('factor-loss lift regressions',count)

if __name__=='__main__':
    test_inverse();check_returns();check_factor_loss();check_rank_carries()
