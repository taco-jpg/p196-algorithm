"""Integer regression for the uniform trailing-zero second-clock cap obstruction.
Paper derivation is separate; finite tests are not a proof.
"""
from random import Random

def rev(n): return int(str(n)[::-1])
def ds(n): return sum(map(int,str(n)))

def check(d,h,t):
    P=10**h; J=10**t; f=h+2*t; Q=10**f
    assert 0<d<P and d%10
    r=int(str(d).zfill(h)[::-1]); k=10*r-d
    assert 0<k<10*P and k%10
    b=J*d; E=Q*Q+b*Q-b-1
    Y=E+rev(E); Z=Y+rev(Y)
    assert Y==11*Q*Q-Q*J*k+J*k-11*Q//J
    w=2*f+2
    assert len(str(Y))==len(str(Z))==w
    q=[int(a)+int(b) for a,b in zip(str(Y),str(Y)[::-1])]
    assert q[0]==1
    mass=f+t-(k>=P)
    assert ds(Y)==9*mass
    if t>=2:
        assert q[f]==q[f+1]==18 and q[1]==0
        if k<P:
            e=f+t; j=w-1-e
            assert q[j]==17-k%10<17
        elif t>=3:
            e=f+t-1; j=w-1-e
            assert q[j]==18
    elif k>=P:
        assert q[1]==k%10 and q[f]==18-k%10
    else:
        assert k%10==9 and q[1]==9 and q[f]==8
    for e in range(f+1,w+1):
        assert Z%(10**e-1)!=0,(d,h,t,e,Y,Z)

def main():
    cases=0
    # A stronger superset than genuine antisymmetric differences: every d
    # with nonzero terminal digit. The derivation never uses d=cap-rev(cap).
    for h in (2,3,4):
        for d in range(1,10**h):
            if d%10:
                for t in range(1,5):
                    check(d,h,t);cases+=1
    rng=Random(1115)
    for _ in range(3000):
        h=rng.randint(2,45);t=rng.randint(1,35);d=rng.randrange(1,10**h)
        if d%10:
            check(d,h,t);cases+=1
    print('all passed',cases)
if __name__=='__main__':main()
