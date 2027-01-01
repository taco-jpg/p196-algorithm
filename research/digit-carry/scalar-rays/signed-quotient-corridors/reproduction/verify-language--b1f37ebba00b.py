"""Independent exact integer check of completed automata, no Lean claim."""
from array import array
from pathlib import Path
import random,sys

def read(path):
    v=array('I');v.frombytes(path.read_bytes());n,r=v[:2];assert len(v)==2+101*n
    return v,n,r

def accepts(d,K):
    v,n,s=d
    m=len(str(11*K))-1
    a=str(K).zfill(m)
    for i in range(m//2):
        x=10*int(a[-1-i])+int(a[i]);s=v[2+101*s+1+x]
    bit=int(a[m//2])+1 if m%2 else 0
    return bool(v[2+101*s]>>bit&1)

def arithmetic(K):
    N=11*K;M=len(str(N))-1;a=[int(x) for x in str(K).zfill(M)[::-1]]
    c=[0]
    for i in range(M+1):
        c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
    assert 1<=a[-1]+c[M]<=9 and c[M+1]==0
    K1=(N+int(str(N)[::-1]))//11
    assert (N+int(str(N)[::-1]))%11==0
    H=int(str(N)[::-1])//11
    # Independent ordinary binary carry interval, not signed normalization.
    B=[]
    for i in range(M+1):
        u=int(K%10**i+H%10**i>=10**i)
        B.append(u-(c[M-i+1] if i else 0))
    T=[x+y for x,y in zip(B,B[::-1])]
    return K1,all(t>=0 for t in T),any(c)

def expected(K,depth):
    for _ in range(depth):
        K,good,charge=arithmetic(K)
        if not(good and charge):return False
    return arithmetic(K)[2]

if __name__=='__main__':
    p=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    ds=[read(f) for f in sorted(p.glob('L*.bin'))]
    rng=random.Random(20270101)
    cases=list(range(1,100000))
    cases += [rng.randrange(10**(m-1),10**m) for m in (5,10,20,40,80) for _ in range(2000)]
    for depth,d in enumerate(ds):
        yes=0
        for K in cases:
            a=accepts(d,K);b=expected(K,depth)
            if a!=b:raise AssertionError((depth,K,a,b))
            yes+=a
        print('L',depth,'cases',len(cases),'accepted',yes,'disagreements 0',flush=True)
