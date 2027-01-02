"""Exact regression; not an all-time proof."""
from itertools import product
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def tape(n): return [int(a)+int(b) for a,b in zip(str(n),str(n)[::-1])]
def alias(e,a,b,c,free):
    Q=10**e; Y=20*Q**3+80*Q**2+8*Q-9; q=tape(Y)
    w=3*e+2; d=[None]*w
    assert 0<=a<=2 and 6<=b<=9 and 0<=c<=9 and a+b+c==19
    def put(i,v):
        assert d[i] in (None,v) and d[w-1-i] in (None,q[i]-v)
        d[i]=v; d[w-1-i]=q[i]-v
    for i,v in zip((0,e,2*e,3*e),(a,b,0,c)): put(i,v)
    js=[j for j in range(2,e) if j<e+1-j]
    assert len(js)==len(free)==e//2-1
    for j,x in zip(js,free):
        assert 0<=x<=9
        for i,v in zip((j,j+e,j+2*e),(x,0,9-x)): put(i,v)
    n=int(''.join(map(str,d[::-1])))
    assert len(str(n))==w and n%(Q-1)==0 and tape(n)==q
    assert step(n)==step(Y)
    return n
def main():
    cases=aliases=0
    edges=[(a,b,c) for a in range(3) for b in range(6,10) for c in range(10) if a+b+c==19]
    assert len(edges)==3
    for e in range(4,202,2):
        Q=10**e; R=Q-1; D=R//99
        n=(10*D+1)*(10*Q+1)*R
        T=R*(120*Q**2+101*Q+10)//11
        Y=20*Q**3+80*Q**2+8*Q-9
        Z=40*Q**3+50*Q**2+16*Q-7
        H=80*Q**3+Q**2+21*Q-3
        J=160*Q**3-97*Q**2+31*Q+5
        orbit=[n,T,Y,Z,H,J]
        assert all(step(a)==b for a,b in zip(orbit,orbit[1:]))
        assert all(a!=rev(a) for a in orbit)
        assert all(a%R==99 for a in orbit[2:])
        for a,m in [(Y,18*Q**3+60*Q**2+10*Q-88),(Z,13*Q**3+11*Q**2+10*Q-34),(H,67*Q**3+3*Q**2+Q-71)]:
            assert m%R==0 and step(m)==step(a) and len(str(m))==len(str(a))
        q=tape(Y)
        assert q==[3]+[9]*(e-1)+[15]+[0]*e+[15]+[9]*(e-1)+[3]
        assert sum(q)==18*(e+1)
        assert sum(q[0::e+1])==12
        for edge in edges:
            for free in ([0]*(e//2-1),[9]*(e//2-1),[i%10 for i in range(e//2-1)]):
                alias(e,*edge,free); aliases+=1
        cases+=1
    for e in (4,6):
        got={alias(e,*edge,free) for edge in edges for free in product(range(10),repeat=e//2-1)}
        assert len(got)==3*10**(e//2-1)
        aliases+=len(got)
    print('parametric ranks',cases,'alias constructions',aliases,'all assertions passed')
if __name__=='__main__': main()
