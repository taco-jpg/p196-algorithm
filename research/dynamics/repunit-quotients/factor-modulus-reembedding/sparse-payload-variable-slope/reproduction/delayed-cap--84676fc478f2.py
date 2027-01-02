"""Exact regression for nested two-clock cap resets. Paper-level, not Lean evidence."""
from itertools import product
from random import Random

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def value(d): return sum(x*10**i for i,x in enumerate(d))

def tiled_cap(tiles, odd=0):
    lo,hi,p,u=[5,9],[4,9],[-5,0],[0,0]
    for k in tiles:
        if k==0:
            lo += [9]; hi += [9]; p += [0]; u += [0]
        else:
            assert k>=1
            lo += [4]+[0]*k+[5,9]
            hi += [5]+[0]*k+[4,9]
            p += [5]+[0]*k+[-5,0]
            u += [1]*(k+1)+[0,0]
    B=lo+[9]*odd+hi[::-1]; f=len(B); Q=10**f
    p=p+[0]*odd+[-x for x in p[::-1]]
    a=value([max(0,x) for x in p]); b=value(B)
    assert len(str(a))==f and b==a-rev(a)>0
    N=(Q-1)*(a+1); E=step(N); Y=step(E); Z=step(Y)
    assert E==Q*Q+b*Q-b-1
    assert all(n!=rev(n) for n in [N,E,Y,Z])
    assert all(n%(Q-1)==0 for n in [N,E,Y])
    assert all(n%(10*Q-1)!=0 for n in [N,E,Y])
    assert Z==(10*Q-1)*(11*Q//10)
    q=[int(x)+int(y) for x,y in zip(str(Y),str(Y)[::-1])]
    assert q==[10]+[9]*(f-2)+[8,18,8]+[9]*(f-2)+[10]
    a2=Z//(10*Q-1)-1
    for expected in [11*Q//10+98,22*Q//10+87,44*Q//10+65,88*Q//10+21]:
        a2=a2+10**len(str(a2))-rev(a2); assert a2==expected
    assert a2-rev(a2)==76*Q//10-67
    return f,b,N,Z

def exhaustive_two_clock():
    cases=hits=0
    for f in range(4,9):
        Q=10**f; cs=[10**(f-1-i)-10**i for i in range(f//2)]
        for ds in product(range(-9,10),repeat=f//2):
            b=sum(x*y for x,y in zip(ds,cs))
            if b<=0 or b%10==0: continue
            cases+=1
            E=Q*Q+b*Q-b-1; Y=step(E); Z=step(Y)
            mass=sum(map(int,str(Z)))
            if mass%9: continue
            e=mass//9
            if e>f and len(str(Z))<=2*e and Z%(10**e-1)==0 and Z!=rev(Z):
                hits+=1; assert e==f+1 and Z==(10*Q-1)*(11*Q//10),(f,b,e,Z)
    return cases,hits

if __name__=='__main__':
    rng=Random(20270101); count=0
    for r in range(9):
        seen=set()
        for mask in product((0,1),repeat=r):
            tiles=[k for bit in mask for k in ([1] if bit else [0]*4)]
            f,b,N,Z=tiled_cap(tiles); assert b not in seen; seen.add(b);count+=1
        assert len(seen)==2**r
    for _ in range(1000):
        tiles=[rng.randrange(0,8) for _ in range(rng.randrange(0,12))]
        tiled_cap(tiles,rng.randrange(2));count+=1
    cases,hits=exhaustive_two_clock()
    print('nested tile cases:',count,'signed difference cases:',cases,'higher cap resets:',hits)
