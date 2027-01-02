"""Paper-certificate regressions for nested raw-nine FGF rank renewal."""
from random import Random
from itertools import product
from math import gcd

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def raw(n):
    d=list(map(int,str(n)[::-1])); return [a+b for a,b in zip(d,d[::-1])]
def stock(q):
    h=0
    while h<(len(q)+1)//2 and q[(len(q)-1)//2-h]==18:
        h+=1
    return max(0,2*h-len(q)%2)
def seed(word):
    half=[5,13,14]+word+[4]
    d=[max(0,x-9) for x in half]+[min(9,x) for x in half[::-1]]
    return int(''.join(map(str,d[::-1])))
def check(word):
    s=len(word); e=2*s+6; w=2*s+8; k=2*s+3
    R=10**e-1
    n=seed(word); h=[5,13,14]+word+[4]
    q0=h+h[::-1]; q1=[11,7]+[9]*(2*s+4)+[7,11]
    q2=[2,9,16]+[18]*k+[16,9,2]
    q3=[5,9,13]+[18]*k+[13,9,5]
    a=[n]
    for _ in range(3): a.append(step(a[-1]))
    assert list(map(raw,a))==[q0,q1,q2,q3]
    assert all(x!=rev(x) for x in a)
    assert [len(str(x)) for x in a]==[w,w,w+1,w+1]
    assert [stock(raw(x)) for x in a]==[0,0,k,k]
    assert a[2]==118*10**e-19
    assert a[3]==308*R
    assert [sum(map(int,str(x))) for x in a]==[9*(s+4),9*(s+4),9*e,9*e]
    assert a[2]%R!=0
    # Scalar evolution until first exact width 2e; no finite test is a proof.
    z=a[3]; clocks=0
    while len(str(z))<2*e:
        assert z%R==0 and z!=rev(z)
        D=z//R; h=len(str(z))-e
        A=D-1
        reflected=int(str(A).zfill(h)[::-1]) if h else 0
        nz=step(z)
        assert nz==(10**h+1+A-reflected)*R
        assert nz//R%9==2 and nz!=rev(nz)
        z=nz; clocks+=1
        assert clocks<=5*k
    assert len(str(z))==2*e and clocks>=k
    return clocks

def main():
    cases=clocks=0
    for b in range(9):
        for choices in product((0,1),repeat=b):
            word=sum(([9]*4 if x==0 else [4,4,14,14] for x in choices),[])
            clocks+=check(word); cases+=1
    rng=Random(19620270102)
    for _ in range(200):
        word=[]
        for _ in range(rng.randrange(1,70)):
            word+=rng.choice(([9],[4,4,14,14]))
        clocks+=check(word);cases+=1
    print('families',cases,'post-entry physical clocks',clocks,'failures 0')
if __name__=='__main__': main()
