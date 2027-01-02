"""Exact regression for two-block cap and one-clock exit classification."""
from itertools import product
from random import Random

def rev(n): return int(str(n)[::-1])
def revw(n, w): return int(str(n).zfill(w)[::-1])
def step(n): return n + rev(n)
def ds(n): return sum(map(int,str(n)))
def ranks_above(n,f): return [e for e in range(f+1,len(str(n))+1) if n%(10**e-1)==0]

def cap(f,a):
    Q=10**f
    assert 1<=a<Q
    h=len(str(a)); ap=a+10**h-rev(a)
    n=(Q-1)*(a+1); y=step(n)
    assert y==(Q-1)*(ap+1) and len(str(n))==f+h
    assert ds(n)==9*f and ap%9==1
    assert (n==rev(n)) == (a+rev(a)==10**h-1)
    if ap<Q:
        assert y!=rev(y) and not ranks_above(y,f)
    elif ap==Q:
        assert y==Q*Q-1 and y==rev(y)
    else:
        assert h==f and y!=rev(y) and not ranks_above(y,f)
        check_exit(f,ap-Q)

def check_exit(f,b):
    Q=10**f
    assert 0<b<Q and b%9==0
    t=0
    while b%10**(t+1)==0:t+=1
    assert b<10**(f-t)
    n=(Q-1)*(Q+b+1)
    assert len(str(n))==2*f+1 and n!=rev(n) and ds(n)==9*(f+t)
    assert not ranks_above(n,f)
    r=revw(b,f); C=b-10*r; y=step(n)
    assert y==11*Q*Q+(Q-1)*C-11*10**(f-t)
    assert ranks_above(y,f)==([4] if f==3 and b==495 else [])
    if f==3 and b==495: assert y==5549445 and y!=rev(y)

def main():
    count=0; exits=0
    for f in range(2,10):
        for delta in product(range(-9,10),repeat=f//2):
            b=sum(d*(10**(f-1-i)-10**i) for i,d in enumerate(delta))
            if b<=0:continue
            check_exit(f,b); exits+=1
    rng=Random(20270101)
    for f in range(2,101):
        for _ in range(40):
            h=rng.randrange(1,f+1);a=rng.randrange(10**(h-1),10**h)
            cap(f,a);count+=1
    assert [step(601398),step(1494504)]==[1494504,5549445]
    a=1; strict=tie=0
    while len(str(a))<=100:
        h=len(str(a)); ap=a+10**h-rev(a)
        if ap>=10**h:
            if ap==10**h:tie+=1
            else:strict+=1
        a=ap
    print('strict exit difference cases',exits,'cap checks',count,'cap seed1 growth strict/tie',strict,tie)
if __name__=='__main__':main()
