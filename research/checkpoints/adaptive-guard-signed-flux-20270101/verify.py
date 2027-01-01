"""Literal checks of exact formulas; not an all-time existence certificate."""
from random import Random

def rev(n): return int(str(n)[::-1])
def data(n):
    d=list(map(int,str(n)[::-1])); L=len(d)
    q=[d[i]+d[L-1-i] for i in range(L)]
    c=[0]; e=[]
    for x in q:
        z=x+c[-1]; e.append(z%10); c.append(z//10)
    g=c[-1]
    if g:e.append(g)
    assert int(''.join(map(str,e[::-1])))==n+rev(n)
    p=[e[i]+e[-1-i] for i in range(len(e))]
    u=[c[i+1]+c[L-i] for i in range(L)]
    h=[c[i+1]-c[L-i] for i in range(L)]
    r=[2*x-9*y for x,y in zip(q,u)]
    return q,c,e,p,u,h,r,g

def check(n):
    q,c,e,p,u,h,r,g=data(n); L=len(q)
    at=lambda a,i:a[i] if 0<=i<len(a) else 0
    assert (e==e[::-1]) == (max(q)<=9 or (q[0]==11 and all(x in (0,11) for x in q)))
    assert sum(h)==0
    assert h==[-x for x in h[::-1]]
    assert all(x==0 or y==9 for x,y in zip(h,q))
    if g:
        for i in range(L+1):
            assert 2*p[i]==at(r,i)+at(r,i-1)+11*(at(h,i-1)-at(h,i))
        D=0; E=[]
        for i in range(L):
            if i:D+=h[i-1]
            E.append(q[i]-10*c[i+1]-c[L-i]-9*D)
        assert all(E[i]==sum(e[j]-e[-1-j] for j in range(i+1)) for i in range(L))
        assert (e==e[::-1])==all(x==0 for x in E)
        assert not (p[0]==11)
    else:
        for i in range(L):
            assert 2*p[i]==2*r[i]+at(u,i-1)-2*u[i]+at(u,i+1)+at(h,i-1)-at(h,i+1)
    return g

if __name__=='__main__':
    count=[0,0]
    for n in range(1,100000):count[check(n)]+=1
    rng=Random(9621136)
    for _ in range(3000):
        L=rng.randrange(1,110); n=rng.randrange(10**(L-1),10**L)
        count[check(n)]+=1
    print('Exact literal checks passed:',sum(count),'flat/growth:',count)
