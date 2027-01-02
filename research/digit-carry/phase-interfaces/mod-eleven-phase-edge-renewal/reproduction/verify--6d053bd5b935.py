"""Independent exact controls for issue #506 comment 8288358104.
Not an orbit-horizon search or an all-time certificate.
"""
from itertools import product
import random

def phase(a):
    h=[0]
    for x in a: h.append((x-h[-1])%11)
    return h

def value(a): return sum(x*10**i for i,x in enumerate(a))
def digits(n): return list(map(int,str(n)[::-1]))
def edges(h): return [(x-y)%11 for x,y in zip(h,h[1:])]

def physical(a):
    s=[x+y for x,y in zip(a,a[::-1])]
    c=[0]; out=[]
    for x in s:
        z=x+c[-1]; out.append(z%10); c.append(z//10)
    if c[-1]: out.append(c[-1])
    return out,c

def local(a,b,r,u,v):
    A=6*a%11; B=6*b%11; d=(A-B)%11
    if (r-A-B)%11 or (a!=9 and u!=a//10) or (b!=9 and v!=b//10):
        return None
    U=(r+u)//10; V=(r+v)//10; UU=(b+U)//10; VV=(a+V)//10
    x=(d+u-U)%11; y=(U-UU)%11; z=(-d+v-V)%11; w=(V-VV)%11
    good=(bool(x)==bool(w) and bool(y)==bool(z) and not(x and y) and not(z and w))
    if good: assert (x,y,z,w)==(0,0,0,0)
    return good

def root(params,gaps):
    p=[0,5,10]; q=[0,7,0]; starts=[]
    for t,(B,C) in enumerate(params):
        p.extend([p[-1]]*gaps[t]); q.extend([q[-1]]*gaps[t])
        starts.append(len(p)-1)
        if t%2==0:
            assert (p[-1],q[-1])==(10,0)
            p.extend([B,0,0]); q.extend([0,C,10])
        else:
            assert (p[-1],q[-1])==(0,10)
            p.extend([B,10,10]); q.extend([10,C,0])
    p.extend([p[-1]]*gaps[-1]); q.extend([q[-1]]*gaps[-1])
    d=2 if len(params)%2==0 else 7
    p.append(d); q.append(d)
    h=p+q[-2::-1]; a=[(x+y)%11 for x,y in zip(h,h[1:])]
    assert len(a)%2==0 and max(a)<=9 and a[-1]==7 and a[0]==5
    n=value(a); assert n%11==0 and phase(a)==h
    b,c=physical(a); assert c[-1]==1 and b[-1]==1 and b[0]==2
    assert value(b)==n+int(str(n)[::-1]); s=[x+y for x,y in zip(b,b[::-1])]
    for t,((B,C),i) in enumerate(zip(params,starts)):
        if t%2==0:
            m=int(B+C>=10); v=[B+9,2*B+C-1-9*m,B+2*C-1-9*m,C+9]
        else:
            m=int(B+C>=11); v=[B-1,2*B+C-2-9*m,B+2*C-2-9*m,C-1]
        assert s[i:i+4]==v
    d,c=physical(b); assert c[-1]==0 and d!=d[::-1]
    assert value(d)==value(b)+int(str(value(b))[::-1])
    assert a!=a[::-1] and b!=b[::-1]
    return n,value(b),value(d)

def main():
    S=list(range(0,19,2))+[9]; cases=accepted=0
    for a,b,r,u,v in product(S,S,range(19),range(2),range(2)):
        z=local(a,b,r,u,v)
        if z is not None: cases+=1; accepted+=z
    assert (cases,accepted)==(248,14)
    rng=random.Random(196)
    for _ in range(10000):
        n=11*rng.randrange(1,10**rng.randrange(1,70))
        a=digits(n); out,c=physical(a); L=len(a)
        assert value(out)==n+int(str(n)[::-1])
        h=phase(a); hh=phase(out)
        assert h[0]==h[-1]==hh[0]==hh[-1]==0
        assert all(hh[i]==(h[i]+h[L-i]+c[i])%11 for i in range(L+1))
        e=edges(h); ee=edges(hh)
        assert all(ee[i]==(e[i]-e[L-1-i]+c[i]-c[i+1])%11 for i in range(L))
        if c[-1]: assert ee[-1]==1
        assert (a==a[::-1])==all((e[i]+e[-1-i])%11==0 for i in range(L))
        for t in ([0]*(L+1),[0]+[rng.randint(-5,5) for _ in range(L-1)]+[0]):
            H=[x+11*y for x,y in zip(h,t)]
            K=[0]+[(H[i]+H[i+1]-a[i])//11 for i in range(L)]
            D=[H[i+1]-K[i+1] for i in range(L)]
            assert D[-1]+K[-1]==0 and 11*value(D)==n
            assert all(a[i]==D[i]+(D[i-1] if i else 0)+K[i]-10*K[i+1] for i in range(L))
    rng=random.Random(196)
    for _ in range(2000):
        k=rng.randrange(1,12)
        root([(rng.randint(1,9),rng.randint(1,9)) for i in range(k)],
             [rng.randint(3,15) for i in range(k+1)])
    print("248 local cases; 14 aligned/separated erased; 10000 physical gauge checks; 2000 packet roots PASS")
    print(root([(3,7),(1,8)],[3,4,3]))

if __name__=="__main__": main()
