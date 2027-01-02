"""Literal diagnostics for packet boundary flux. Finite tests do not prove P196."""
from random import Random
RNG=Random(1131)

def qword(n):
    a=list(map(int,str(n)[::-1]));return [x+y for x,y in zip(a,a[::-1])]
def real(q):
    assert q==q[::-1] and q[0]>0 and all(0<=x<=18 for x in q)
    L=len(q);d=[0]*L
    for i in range(L//2):d[i]=max(0,q[i]-9);d[L-1-i]=min(9,q[i])
    if L%2:
        assert q[L//2]%2==0;d[L//2]=q[L//2]//2
    if L==1:assert d[0]>0
    n=sum(x*10**i for i,x in enumerate(d));assert qword(n)==q
    return n
def step(n):return n+int(str(n)[::-1])
def carries(q):
    c=[0]
    for x in q:c.append((x+c[-1])//10)
    return c
def check(n):
    q=qword(n);L=len(q);c=carries(q);g=c[-1];p=qword(step(n));assert len(p)==L+g
    l=c;h=c[::-1]
    if not g:
        e=[l[i]+h[i]-1 for i in range(L+1)]
        for i in range(L):
            assert p[i]==2*q[i]+l[i]+h[i+1]-10*(l[i+1]+h[i])
            assert (p[i]-9-2*(q[i]-9)-e[i]-e[i+1])%11==0
        if all(l[i+1]==h[i] for i in range(L)):
            b=l[1:];u=[q[i]-9*b[i] for i in range(L)];bp=[0]+b+[0]
            assert all(0<=x<=9 for x in u)
            assert p==[2*u[i]-2*bp[i+1]+bp[i]+bp[i+2] for i in range(L)]
            H={i for i in range(L) if len(set(bp[i:i+3]))>1}
            assert H=={i for i in range(L) if (p[i]-2*q[i])%3}
            D={i for i in range(L) if q[i]%3 or p[i]%3}
            assert H<=D
    else:
        J=[1]+[q[i]+l[i+1]+h[i]-10 for i in range(L)]+[1]
        for i in range(L+1):assert (p[i]-9-J[i]-J[i+1])%11==0
        for i in range(L):
            assert (J[i+1]==0)==(q[i]==9 and l[i+1]!=h[i])
        for i in range(1,L):
            assert p[i]==q[i]+q[i-1]+l[i]+h[i]-10*(l[i+1]+h[i-1])
            if p[i]==9 and J[i]!=0:
                assert q[i-1]!=q[i]
        assert J[(L+1)//2]!=0
        if all(l[i+1]==h[i] for i in range(L)):
            u=[q[i]-9*l[i+1] for i in range(L)];assert all(0<=x<=9 for x in u)
            assert p==[u[0]]+[u[i]+u[i-1] for i in range(1,L)]+[u[-1]]
    return g
def front_test(x):
    k=7
    for _ in range(400):
        # q0=17 guarantees actual G then F. Mirror entire word, both possible center parities.
        half=[17,1,12,12,12,12,12,x]+[RNG.randrange(19) for _ in range(RNG.randrange(0,15))]
        q=half+([2*RNG.randrange(10)] if RNG.randrange(2) else [])+half[::-1]
        n=real(q);g=step(n);assert len(str(g))==len(str(n))+1
        f=step(g);assert len(str(f))==len(str(g))
        r=qword(f);assert r[4:6]==[12,12]
        if x==13: assert r[k-1]==12 and r[k] in (14,15)
        elif x==14: assert r[k-1]==12 and r[k] in (16,17)
        elif x==15: assert (r[k-1]==13) or (r[k-1]==12 and r[k]==18)
        else: assert r[k-1]==13
def main():
    f=g=0
    for n in range(1,20001):
        d=check(n);g+=d;f+=1-d
    for _ in range(5000):
        L=RNG.randrange(2,150);n=RNG.randrange(10**(L-1),10**L)
        d=check(n);g+=d;f+=1-d
    for x in (13,14,15,16,17,18):front_test(x)
    print(f'PASS: {f} literal flat and {g} literal growth inputs; 2400 physical GF front cases (both center parities). Diagnostic only.')
if __name__=='__main__':main()
