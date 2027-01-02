"""Exact flat inverse and arbitrary-rank information-preserving factor-loss recovery.
Paper-level, not Lean verified. Low digit first, canonical integer reversal.
"""
from itertools import product
from random import Random

def raw(d):return [a+b for a,b in zip(d,d[::-1])]
def norm(q):
    d=[];b=[];c=0
    for x in q:
        c,y=divmod(x+c,10);b.append(c);d.append(y)
    if c:d.append(c)
    assert d[-1]>0
    return d,b

def integer(d):return sum(x*10**i for i,x in enumerate(d))
def rev(n):return int(str(n)[::-1])
def fold(d,e):return [sum(d[j::e]) for j in range(e)]

def flat_options(p,a,b):
    """Exact outside-in flat inverse pair moves (x,alpha,beta)."""
    m=p//2;beta=a^(p%2)
    x=m-(a if p%2==0 else 0)+10*b
    if 0<=x<=18:yield x,b,beta
    if p==9 and a!=b:yield 9,a,b

def check_local():
    count=0
    for p,a,b in product(range(19),range(2),range(2)):
        expected=set()
        for x,alpha,beta in product(range(19),range(2),range(2)):
            d=x+a-10*alpha;H=x+beta-10*b
            if 0<=d<=9 and 0<=H<=9 and d+H==p:expected.add((x,alpha,beta))
        got=set(flat_options(p,a,b));assert got==expected,(p,a,b,got,expected)
        count+=1
    return count

def lift(e,v):
    assert e>=4 and e%2==0 and len(v)==e and set(v)<={0,1}
    assert all(v[j]==v[-j%e] for j in range(e))
    assert any(v[j]!=v[(j+2)%e] for j in range(e))
    w=4*e+1
    b=[0]*w
    for i in range(e,2*e):b[i]=b[w-1-i]=v[i%e]
    H=fold(b,e);assert H==[2*x for x in v]
    # Choose interior reduced digits with fixed parity, exact column mass,
    # and outer R0=6,R1=4 to force a carry in the following ordinary step.
    R=[None]*(w-1)
    for j in range(e//2):
        inds=list(range(j,w-1,e));opts=[]
        for i in inds:
            p=b[i]^b[i+1]
            opts.append([6] if i==0 else [4] if i==1 else [x for x in range(1,9) if x%2==p])
        r=next(x for x in product(*opts) if sum(x)==18)
        for i,x in zip(inds,r):R[i]=R[w-2-i]=x
    assert R==R[::-1] and fold(R,e)==[18]*e
    assert all(x%2==b[i]^b[i+1] for i,x in enumerate(R))
    return construct(e,R,b)

def construct(e,R,b):
    w=4*e+1;H=fold(b,e)
    P=[R[0]]+[x+y for x,y in zip(R,R[1:])]+[R[-1]]
    assert P[0]==6 and P[1]==10 and fold(P,e)==[36]*e
    Q=[];D=[]
    for i,p in enumerate(P):
        a=b[i-1] if i else 0;h=b[i+1] if i+1<w else 0
        assert (p-a-h)%2==0
        Q.append((p-a-h)//2+10*b[i]);D.append((p+a-h)//2)
    assert Q[0]==3 and Q==Q[::-1] and Q[w//2]%2==0
    assert all(0<=x<=18 for x in Q) and norm(Q)==(D,b) and raw(D)==P
    k=[1+h//2 for h in H];t=[10*k[j]-k[j-1] for j in range(e)]
    N=[None]*w
    for j in range(e):
        jj=-j%e
        if j>jj:continue
        inds=list(range(j,w,e));lo=[max(0,Q[i]-9) for i in inds];hi=[min(9,Q[i]) for i in inds]
        if j==jj:
            for i in inds:
                h=w-1-i
                if i>h:continue
                if i==h:N[i]=Q[i]//2
                else:N[i]=max(0,Q[i]-9);N[h]=Q[i]-N[i]
        else:
            slack=t[j]-sum(lo);assert 0<=slack<=sum(y-x for x,y in zip(lo,hi))
            for i,a,c in zip(inds,lo,hi):
                x=min(slack,c-a);slack-=x;N[i]=a+x;N[w-1-i]=Q[i]-N[i]
            assert slack==0
    assert N[0]==0 and N[-1]==3 and raw(N)==Q and fold(N,e)==t
    n=integer(N);m=n+rev(n);T=m+rev(m);mod=10**e-1
    assert m==integer(D) and T==11*integer(R)
    assert all(x!=rev(x) for x in (n,m,T))
    assert n%mod==T%mod==0 and m%mod!=0
    assert fold(D,e)==[18+(H[j-1]-H[(j+1)%e])//2 for j in range(e)]
    # Recover all mask bits from actual output T (not from original source).
    rr=T//11;digits=list(map(int,str(rr)[::-1]));assert digits==R
    bb=[0]
    for x in digits:bb.append(bb[-1]^(x%2))
    assert bb==b
    return n,m,T

def doubling(e, bits):
    assert e>=4 and e%2==0 and len(bits)==e//2-1
    w=4*e+1;b=[0]*w;b[e]=b[3*e]=1
    odd=[0]+list(bits)
    for i,x in zip(range(1,e,2),odd):
        b[i]=b[w-1-i]=x
        b[2*e-i]=b[2*e+i]=1-x
    assert b==b[::-1] and b[0]==b[2*e]==0
    assert all((b[i]^b[i+2*e])==i%2 for i in range(2*e+1))
    A=[6,4]+[4+(b[i]^b[i+1]) for i in range(2,e)]
    R=A+[9-x for x in A[::-1]]+[9-x for x in A]+A[::-1]
    assert all(x%2==b[i]^b[i+1] for i,x in enumerate(R))
    assert R==R[::-1] and fold(R,e)==[18]*e and fold(R,2*e)==[9]*(2*e)
    H=fold(b,e);assert all(h in (0,2) for h in H) and H[0]==2 and H[2]==0
    n,m,T=construct(e,R,b)
    mod=10**(2*e)-1
    assert n%mod!=0 and m%mod!=0 and T%mod==0
    J=fold(b,2*e);assert J[0]==0 and J[e]==2
    assert T//11==integer(R)
    # The next actual clock grows, is safe, and loses both moduli.
    P=[R[0]]+[a+b for a,b in zip(R,R[1:])]+[R[-1]]
    D,C=norm(P);f=2*e
    assert integer(D)==T and fold(C,f)==[0]+[1]*(f-1)
    U=T+rev(T);assert len(str(U))==w+1 and U!=rev(U)
    assert U%mod==(10-10**(f-1))%mod
    assert U%(10**e-1)!=0
    return n,m,T

def run():
    print('complete local cases',check_local())
    rng=Random(1115);total=0
    for e in range(4,82,2):
        for _ in range(40):
            v=[0]*e
            for j in range(e//2+1):v[j]=v[-j%e]=rng.randrange(2)
            if all(v[j]==v[(j+2)%e] for j in range(e)):v[0]^=1
            n,m,T=lift(e,v);total+=1
    print('flat loss recovery + exact payload decoding',total)
    print('example e4',lift(4,[1,0,0,0]))
    count=0
    for e in range(4,82,2):
        for _ in range(40):
            doubling(e,[rng.randrange(2) for j in range(e//2-1)]);count+=1
    print('actual rank-doubling regressions',count,'example',doubling(4,[1]))
if __name__=='__main__':run()
