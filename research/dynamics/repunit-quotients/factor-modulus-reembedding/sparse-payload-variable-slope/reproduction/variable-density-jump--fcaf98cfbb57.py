"""Arbitrary multiplicative rank jump, exact decimal arithmetic.
Paper-level construction, no infinite-trajectory or Lean verification claim.
Digits are indexed from units, including padded reversal within each tape.
"""
from random import Random

def value(a):
    return int(''.join(map(str,a[::-1])))
def reverse(n): return int(str(n)[::-1])
def step(n): return n+reverse(n)
def fold(a,e): return [sum(a[j::e]) for j in range(e)]
def construct(e,k,bits):
    f=e*k; w=2*f+1
    assert e>=3 and k>=2 and k%2==0 and f%4==0
    assert len(bits)==f//4-1 and all(x in (0,1) for x in bits)
    b=[0]*w
    for i,x in zip(range(1,f//2,2),[0]+list(bits)):
        b[i]=x; b[f-i]=1-x
    b[f//2]=1
    for i in range(f): b[2*f-i]=b[i]
    assert b==b[::-1] and b[0]==b[1]==b[f]==0
    assert all(b[i]^b[f+i]==i%2 for i in range(f+1))
    R=[0]*(2*f)
    for i in range(f//2):
        r=6 if i==0 else 4+(b[i]^b[i+1])
        R[i]=r;R[f-1-i]=9-r
    for i in range(f): R[2*f-1-i]=R[i]
    assert R==R[::-1] and all(1<=x<=8 for x in R)
    assert all(R[i]%2==b[i]^b[i+1] for i in range(2*f))
    assert fold(R,f)==[9]*f
    P=[R[0]]+[x+y for x,y in zip(R,R[1:])]+[R[-1]]
    ext=[0]+b+[0];Q=[];D=[]
    for i,p in enumerate(P):
        l,r=ext[i],ext[i+2]
        assert (p-l-r)%2==0
        Q.append((p-l-r)//2+10*b[i]);D.append((p+l-r)//2)
    assert Q==Q[::-1] and all(0<=x<=18 for x in Q) and all(0<=x<=9 for x in D)
    assert Q[0]==3 and Q[f]==2
    assert all(Q[i]+ext[i]==D[i]+10*b[i] for i in range(w))
    H=fold(b,e)
    expected=[k*int(j%2==1) if e%2==0 else k//2 for j in range(e)]
    expected[0]+=2
    assert H==expected and all(x%2==0 and x<=k for x in H)
    c=[(k+x)//2 for x in H]
    t=[10*c[j]-c[(j-1)%e] for j in range(e)]
    F=fold(Q,e);d=[None]*w
    for j in range(e):
        jj=(-j)%e
        assert t[j]+t[jj]==F[j]
        inds=list(range(j,w,e));lo=sum(max(0,Q[i]-9) for i in inds);hi=sum(min(9,Q[i]) for i in inds)
        assert lo<=t[j]<=hi
        if j>jj:continue
        if j==jj:
            for i in inds:
                h=w-1-i
                if i<h:d[i]=max(0,Q[i]-9);d[h]=Q[i]-d[i]
                elif i==h:d[i]=Q[i]//2
        else:
            slack=t[j]-lo
            for i in inds:
                a=max(0,Q[i]-9);z=min(slack,min(9,Q[i])-a);slack-=z
                d[i]=a+z;d[w-1-i]=Q[i]-d[i]
            assert slack==0
    assert d[0]==0 and d[-1]==3 and fold(d,e)==t
    assert all(d[i]+d[-1-i]==Q[i] for i in range(w))
    N=value(d);M=step(N);T=step(M);U=step(T)
    assert M==value(D) and T==11*value(R)
    assert len(str(N))==len(str(M))==len(str(T))==w and len(str(U))==w+1
    assert all(n!=reverse(n) for n in (N,M,T,U))
    q=10**e-1;z=10**f-1
    assert N%q==T%z==0 and M%q==(10-10**(e-1))%q
    assert N%z!=0 and M%z!=0 and U%z==(10-10**(f-1))%z
    assert sum(map(int,str(N)))==9*(3*f//4+1)
    assert sum(map(int,str(T)))==9*(f+1)
    # T cannot have a larger rank: the only candidate from its mass is f+1,
    # whose two-block complement forces center 9.
    assert str(T)[f] in '67'
    # Exact recovery of the entire chosen carry payload.
    dec=[0]
    for x in map(int,str(T//11)[::-1]):dec.append(dec[-1]^(x%2))
    assert dec==b
    return N,M,T,U

def main():
    rng=Random(20270101);count=0
    for e in range(3,34):
        for k in (2,4,6,8,10,12,20,40):
            f=e*k
            if f%4:continue
            for _ in range(8):
                construct(e,k,[rng.randrange(2) for _ in range(f//4-1)]);count+=1
    from itertools import product
    for e,k in ((3,4),(4,2),(4,4),(5,4),(6,2),(8,2)):
        vals=set()
        for bits in product((0,1),repeat=e*k//4-1):
            N,M,T,U=construct(e,k,bits);vals.add(T);count+=1
        assert len(vals)==2**(e*k//4-1)
    print('exact constructed trajectories passed:',count)
    print('nonlinear jump e=3 k=4:',construct(3,4,[1,0]))
    print('nonlinear jump e=4 k=8:',construct(4,8,[0]*7))
if __name__=='__main__':main()
