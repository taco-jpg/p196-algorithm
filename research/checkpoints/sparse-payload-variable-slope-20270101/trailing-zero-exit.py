"""Two-clock strict-exit obstruction with trailing-zero signed differences.
Exact integer regression of the paper argument; no kernel validation.
"""
from random import Random

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def ds(n): return sum(map(int,str(n)))
def raw(n):
    a=list(map(int,str(n)[::-1])); return [x+y for x,y in zip(a,a[::-1])]
def fold(q,e):
    r=[0]*e
    for i,x in enumerate(q): r[i%e]+=x
    return r
def check(l,t,d):
    assert l>=2 and t>=1 and 0<d<10**l and d%10 and d%9==0
    f=l+2*t; Q=10**f; b=10**t*d
    r=int(str(d).zfill(l)[::-1]); c=10*r-d; k=11*10**l-c
    assert 0<c<10**(l+1) and 10**l<k<11*10**l
    E=Q*Q+b*Q-b-1; Y=step(E); Z=step(Y)
    assert Y==11*Q*Q-10**t*c*Q-10**t*k
    assert len(str(Y))==len(str(Z))==2*f+2
    assert Y%10**t==0 and Y%10**(t+1)!=0
    q=raw(Y); assert q[0]==1 and q[1]==(c%10 if t==1 else 0)
    if t==1:
        if c>=10**l:
            assert ds(Y)==9*f and q[f]==18-c%10
            assert q[f-1]==8+c//10**l-(c//10)%10
        else:
            assert d%10==1 and c%10==9
            assert ds(Y)==9*(f+1) and q[f]==8
    else:
        assert ds(Y)==9*(f+t-(c>=10**l))
        assert q[f]==18
        assert all(x==18 for x in q[f-t+2:f+t])
        j=f-t+1
        assert q[j]==18-c%10-(k-1)//10**(l+1)<18
        assert q[j-1]==18-(c//10)%10-((k-1)//10**l)%10
    for e in range(f+1,len(str(Z))+1):
        assert Z%(10**e-1)!=0,(l,t,d,e)
    return int(c<10**l)

if __name__=='__main__':
    rng=Random(19620270102); n=0; small=0
    for l in range(2,6):
        for d in range(9,10**l,9):
            if d%10:
                for t in range(1,4): small+=check(l,t,d);n+=1
    for l in range(6,101):
        for _ in range(12):
            d=9*rng.randrange(1,10**l//9)
            if d%10==0: continue
            for t in (1,2,3,7,19): small+=check(l,t,d);n+=1
    print('exact cases',n,'small-c cases',small,'failures 0')
