"""Exact integer replay for the asymmetric multi-contact paper checkpoint.
No Lean verification; no all-time certificate."""
from random import Random

def rev(x,w):
    assert 0 <= x < 10**w
    y=0
    for _ in range(w):
        y=10*y+x%10; x//=10
    return y

def value(P): return sum(a*10**p for p,a in P)

def reflect(P):
    assert P and P[-1][1]>0
    b=0; rows=[]
    for i,(p,a) in enumerate(P):
        v=a-b
        if i+1<len(P):
            r=max(1,len(str(v if v>=0 else -v-1)))
            assert r<P[i+1][0]-p
            out=int(v<0)
        else:
            assert v>=0
            r=len(str(v)) if v else 0; out=0
        C=rev(v%10**r,r)+out-b*10**r
        rows.append((p,r,C)); b=out
    W=P[-1][0]+rows[-1][1]
    return W,[(W-p-r,C) for p,r,C in reversed(rows) if C]

def ivalue(I): return sum(B*(10**l-1)*10**p for p,l,B in I)

def naive_reflect(I,r):
    H=I[-1][0]+I[-1][1]
    return sum((10**r-rev(B-1,r))*(10**l-1)*10**(H-p-l) for p,l,B in I)

def carry_tape(x,y,r):
    assert x>=0 and y>=0 and x+y<10**r
    c=K=0
    for i in range(r):
        c=(x%10+y%10+c)//10
        x//=10; y//=10
        if i+1<r: K+=c*10**(r-2-i)
    assert c==0
    return K

def overlap_reflect(I,r):
    H=I[-1][0]+I[-1][1]
    assert all(l>r and 1<=B<=10**r for p,l,B in I)
    assert I[-1][2]-1>=10**(r-1)
    D=0; tapes=[]
    for (p,l,A),(s,k,B) in zip(I,I[1:]):
        g=s-p-l
        assert g>=0 and A<=B*10**g
        q=(A-1)//10**g
        K=carry_tape(q,B-1-q,r)
        D+=99*K*10**(H-s)
        tapes.append(K)
    return naive_reflect(I,r)-D,tapes

def rank_family(m):
    assert m>=3
    Q=10**m; r=m+1; delta=10**(m-1)+10
    A=Q+2; B=A+delta
    return [(p*m,3*m,b) for p,b in [(0,Q),(3,Q+1),(9,Q),(12,Q+1),(17,A),(22,B)]],r

def test():
    rng=Random(196); vanished=0
    for t in range(20000):
        k=rng.randrange(1,10); p=rng.randrange(0,4); P=[]
        for i in range(k):
            a=rng.choice([-1,1])*rng.randrange(1,1000)
            if i==k-1: a=1 if t%7==0 else abs(a)
            P.append((p,a)); p+=rng.randrange(5,12)
        n=value(P); W,R=reflect(P)
        assert W==len(str(n)) and value(R)==int(str(n)[::-1])
        vanished+=int(k>1 and P[-1][1]==1 and P[-2][1]<0)
    print('PASS 20000 exact signed-packet reflections; collapsed top:',vanished)
    for t in range(2000):
        r=rng.randrange(1,6); C=10**r
        k=rng.randrange(1,8); p=0; I=[]
        for i in range(k):
            l=rng.randrange(r+1,r+10); B=rng.randrange(1,C+1)
            if i==k-1: B=rng.randrange(10**(r-1)+1,C+1)
            I.append((p,l,B)); p+=l+rng.randrange(r+1,r+10)
        n=ivalue(I)
        assert naive_reflect(I,r)==int(str(n)[::-1])
    print('PASS 2000 independent-amplitude separated interval reflections')
    rng=Random(967)
    for t in range(15000):
        r=rng.randrange(1,7); C=10**r
        k=rng.randrange(2,10); p=rng.randrange(0,4); I=[]; B=rng.randrange(1,C+1)
        for i in range(k):
            l=rng.randrange(r+1,r+10)
            if i==k-1: B=max(B,10**(r-1)+1)
            I.append((p,l,B)); g=rng.randrange(0,r+5)
            B=rng.randrange((B+10**g-1)//10**g,C+1)
            p+=l+g
        n=ivalue(I); R,K=overlap_reflect(I,r)
        assert R==int(str(n)[::-1]),(I,r,R,n,K)
    print('PASS 15000 nonuniform overlap reflections')
    for m in range(3,101):
        I,r=rank_family(m); n=ivalue(I); Q=10**m
        R,K=overlap_reflect(I,r)
        assert R==int(str(n)[::-1])
        assert K==[(Q-1)//9,0,(Q-1)//9,0,0]
        f=n+R
        assert len(str(n))==26*m+1
        assert (n//(Q-1))%(Q+1)==10**(m-1)+10
        assert n%(Q-1)==0 and n%(Q*Q-1)!=0 and f%(Q*Q-1)==0
        assert n!=R and str(f)!=str(f)[::-1]
        ds=str(n); assert ds[m+1]==ds[-m-2]=='9'
    print('PASS 98 actual rank-doubling cases m=3..100; source and target nonpalindromic')

if __name__=='__main__': test()
