"""Exact variable-width quotient99 predecessor selector, fixed borrow ledger.
Standalone integer arithmetic; no cap or period assumption. Not an existence proof.
"""
from itertools import product

def rev(n):
    return int(str(n)[::-1])

def step(k):
    return (99*k + rev(99*k))//99

def digits(k,m):
    return [(k//10**i)%10 for i in range(m)]

def value(q):
    return sum(x*10**i for i,x in enumerate(q))

def ledger(k):
    m=len(str(k)); q=digits(k,m)+[0,0]; b=[0]
    for i in range(m+2):
        b.append(int(q[i]+b[-1]>(q[i-2] if i>=2 else 0)))
    assert b[-1]==0
    e=m+2-len(str(99*k))
    return m,e,tuple(b)

def Bval(b):
    return value(b[1:-1][::-1])

def anti_decode(A,L):
    """Unique signed antisymmetric coefficients in [-9,9], or None."""
    if L<=1:
        return [0]*L if A==0 else None
    r=A%10; opts=[r] if r==0 else [r,r-10]
    bound=10**(L-2)-1
    for a in opts:
        v=A-a*(1-10**(L-1))
        if v%10==0 and abs(v//10)<=bound:
            inner=anti_decode(v//10,L-2)
            if inner is not None:
                return [a]+inner+[-a]
    return None

def extrema(m,edges):
    """Each edge (u,v,c) means q_v-q_u <= c. Node m is zero."""
    n=m+1; z=m
    def shortest(reverse):
        d=[None]*n; d[z]=0
        for _ in range(n-1):
            changed=False
            for u,v,c in edges:
                if reverse: u,v=v,u
                if d[u] is not None and (d[v] is None or d[v]>d[u]+c):
                    d[v]=d[u]+c; changed=True
            if not changed: break
        for u,v,c in edges:
            if reverse: u,v=v,u
            if d[u] is not None and (d[v] is None or d[v]>d[u]+c):
                return None
        return d
    hi=shortest(False)
    if hi is None: return None
    lo=shortest(True)
    assert lo is not None and hi[z]==lo[z]==0
    return [-x for x in lo[:m]],hi[:m]

def constraints(T,m,e,b):
    if m<1 or e not in (0,1) or len(b)!=m+3 or b[0]!=0 or b[-1]!=0 or any(x not in (0,1) for x in b):
        return None
    A=10**e*T-Bval(b); L=m+e
    a=anti_decode(A,L)
    if a is None: return None
    z=m; edges=[]
    def var(i): return i if 0<=i<m else z
    def le(i,j,c): edges.append((var(j),var(i),c))
    for i in range(m):
        le(i,z,9); le(z,i,0)
    le(z,m-1,-1)
    for i in range(L):
        j=L-1-i
        le(i-e,j-e,a[i]); le(j-e,i-e,-a[i])
    for i in range(m+2):
        if b[i+1]: le(i-2,i,b[i]-1)
        else: le(i,i-2,-b[i])
    return edges

def select(T,m,e,b,safe=True):
    """Return an actual predecessor or None, complete for fixed m,e,b."""
    edges=constraints(T,m,e,b)
    if edges is None: return None
    C=(10**(m+1)+98)//99
    def preferred(extra):
        ex=extrema(m,edges+extra)
        if ex is None: return None
        q=ex[0 if e else 1]; k=value(q)
        if (k<C)!=bool(e): return None
        return q,k
    p=preferred([])
    if p is None: return None
    q,k=p
    if not safe or 2*k!=T: return k
    for i,d in enumerate(q):
        extra=[(i,m,-d-1)] if e else [(m,i,d-1)]
        alt=preferred(extra)
        if alt is not None:
            assert 2*alt[1]!=T
            return alt[1]
    return None

def check(limit=5000):
    from collections import defaultdict
    fibres=defaultdict(list)
    for k in range(1,limit+1):
        m,e,b=ledger(k); T=step(k)
        assert (99*k+rev(99*k))%99==0
        assert 10**e*(T-k)==Bval(b)-rev(k)
        fibres[T,m,e,b].append(k)
    checked=0; safe_checked=0; pal_preferred=0
    # Complete all ledgers and targets at m<=2; actual quotient width bounded only for testing.
    for m in range(1,3):
        for e in (0,1):
            for inner in product((0,1),repeat=m+1):
                b=(0,*inner,0)
                for T in range(1,2*10**m):
                    f=fibres.get((T,m,e,b),[])
                    for safe in (False,True):
                        expected=[k for k in f if not safe or 2*k!=T]
                        s=select(T,m,e,b,safe)
                        assert (s is None)==(not expected),(T,m,e,b,safe,s,expected)
                        assert s is None or s in expected
                        checked+=1
    for (T,m,e,b),ks in fibres.items():
        for safe in (False,True):
            s=select(T,m,e,b,safe)
            if s is not None:
                assert ledger(s)==(m,e,b) and step(s)==T and (not safe or 2*s!=T)
            if any(not safe or 2*k!=T for k in ks): assert s is not None
            safe_checked+=1
        s=select(T,m,e,b,False)
        if s is not None and 2*s==T and select(T,m,e,b,True) is not None:
            pal_preferred+=1
    print(f'checked {limit} actual steps, {checked} exhaustive fixed-ledger query cases, {safe_checked} observed-fibre queries; {pal_preferred} successful palindrome-extreme exclusions')
    print('PASS (Python only; no Lean verification)')

if __name__=='__main__': check()

# Independent second-layer compatibility check. Here K is the middle quotient,
# prior is its actual predecessor; g is the actual width increase into 99*K.
def check_second_layer(limit=5000):
    counts={0:0,1:0}; pads={0:0,1:0}
    for prior in range(1,limit+1):
        K=step(prior); T=step(K)
        m,e,b=ledger(K); w=m+2-e; L=m+e
        q=digits(K,m)
        def Q(i): return q[i] if 0<=i<m else 0
        aa=anti_decode(10**e*T-Bval(b),L)
        assert aa is not None
        def A(i): return aa[i+e] if 0<=i+e<L else 0
        assert all(A(i)==Q(i)-Q(m-e-1-i) for i in range(-3,m+3))
        N=99*prior; v=len(str(N)); g=w-v; assert g in (0,1)
        pd=digits(N,v); d=digits(99*K,w); c=[0]
        for i in range(v):
            a=pd[i]+pd[v-1-i]+c[-1]; assert a%10==d[i]; c.append(a//10)
        assert c[-1]==g
        for i in range(v):
            j=v-1-i
            bc=b[j]-b[i]+10*(b[i+1]-b[j+1])
            if g==0: rhs=2*(Q(i-2)-Q(i))+A(i)-A(i-2)+bc
            else: rhs=Q(i-2)+Q(i-1)-Q(i)-Q(i+1)+A(i+1)-A(i-1)+bc
            assert d[i]-d[j]==rhs
            assert rhs+10*(c[i+1]-c[j+1])-c[i]+c[j]==0
        counts[g]+=1; pads[e]+=1
    print(f'second-layer checks: {counts}; middle padding counts: {pads}; PASS')

if __name__=='__main__': check_second_layer()


def middle_from_two_ledgers(T,m,e,b,g,c):
    """Unique middle quotient compatible with both ledgers, if any.
    This checks the middle and pair sums, not sector/safety of earlier source.
    """
    if m<1 or e not in (0,1) or g not in (0,1): return None
    if len(b)!=m+3 or b[0]!=0 or b[-1]!=0 or any(x not in (0,1) for x in b):return None
    w=m+2-e; v=w-g; L=m+e
    if len(c)!=v+1 or c[0]!=0 or c[-1]!=g or any(x not in (0,1) for x in c):return None
    a=anti_decode(10**e*T-Bval(b),L)
    if a is None: return None
    def A(i): return a[i+e] if 0<=i+e<L else 0
    def E(i):
        j=v-1-i
        z=b[j]-b[i]+10*(b[i+1]-b[j+1])+10*(c[i+1]-c[j+1])-c[i]+c[j]
        return z+(A(i)-A(i-2) if g==0 else A(i+1)-A(i-1))
    if g==0:
        q=[]
        for i in range(m):
            x=E(i)
            if x%2:return None
            q.append((q[i-2] if i>=2 else 0)+x//2)
    else:
        def rec(x):
            q=[x]
            for i in range(m):
                q.append((q[i-2] if i>=2 else 0)+(q[i-1] if i>=1 else 0)-q[i]+E(i))
            return q
        f=rec(0); coeff=(-1)**m*(m//2+1)
        assert rec(1)[m]-f[m]==coeff
        if (-f[m])%coeff:return None
        q=rec(-f[m]//coeff)[:-1]
    if not q or not 1<=q[-1]<=9 or any(not 0<=x<=9 for x in q): return None
    k=value(q)
    if ledger(k)!=(m,e,b) or step(k)!=T:return None
    d=digits(99*k,w)
    if g and d[v]!=1:return None
    s=[d[i]+10*c[i+1]-c[i] for i in range(v)]
    if s!=s[::-1] or s[0]<1 or any(not 0<=x<=18 for x in s) or (v%2 and s[v//2]%2):return None
    return k

def check_two_ledger_rigidity(limit=5000):
    counts={0:0,1:0}
    for prior in range(1,limit+1):
        K=step(prior); T=step(K); m,e,b=ledger(K)
        N=99*prior; v=len(str(N)); w=len(str(99*K)); g=w-v
        pd=digits(N,v); c=[0]
        for i in range(v):c.append((pd[i]+pd[v-1-i]+c[-1])//10)
        assert middle_from_two_ledgers(T,m,e,b,g,c)==K
        counts[g]+=1
    assert middle_from_two_ledgers(65,2,0,(0,1,1,0,0),0,[0,0,1,1,0])==38
    print('two-ledger rigidity reconstruction:',counts,'PASS')

if __name__=='__main__':check_two_ledger_rigidity()
