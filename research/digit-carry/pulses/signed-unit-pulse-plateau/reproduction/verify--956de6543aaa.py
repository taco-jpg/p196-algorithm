"""Independent original-integer replay. The all-width proof is in README."""
from itertools import product

def rev(n):
    return int(str(n)[::-1])

def step(n):
    return n + rev(n)

def tape(n):
    return list(map(int, str(n)[::-1]))

def raw(n):
    t=tape(n)
    return [a+b for a,b in zip(t,t[::-1])]

def eval10(a):
    return sum(x*10**i for i,x in enumerate(a))

def carries(q):
    out=[0]
    for v in q:
        out.append((v+out[-1])//10)
    return out

def sd(n):
    return sum(tape(n))

def plateau(L,p):
    q=L-2-p
    r=[0]*L
    if p==q:
        r[p]=r[p+1]=1
    elif p<q:
        r[p]=r[q+1]=1
        for i in range(p+1,q+1): r[i]=-9
    elif p==q+1:
        r[p]=11
    else:
        r[q+1]+=10; r[p]+=10
        for i in range(q+2,p): r[i]=9
    return r

def numeral(q):
    L=len(q); d=[0]*L
    assert q==q[::-1]
    for i in range(L//2):
        j=L-1-i
        d[j]=min(9,q[i]); d[i]=q[i]-d[j]
        assert 0<=d[i]<=9
    if L%2:
        assert q[L//2]%2==0
        d[L//2]=q[L//2]//2
    assert d[-1]>0
    n=eval10(d)
    assert len(str(n))==L and raw(n)==q
    return n

def construct(L,p,g):
    q=L-2-p; lo,hi=sorted((p,q))
    assert L%2==0 and lo>=3 and hi-lo>=2
    B=[9]*L
    for i,v in [(0,18 if g else 3),(1,8 if g else 10),(2,9 if g else 8)]:
        B[i]=B[L-1-i]=v
    r=plateau(L,p)
    if p>q:
        for i in (lo,lo+1,hi,hi+1): B[i]=8
        rn=B; rc=[x+y for x,y in zip(B,r)]
    else:
        rc=B; rn=[x-y for x,y in zip(B,r)]
    C,N=numeral(rc),numeral(rn)
    A,M=step(C),step(N)
    assert A-M==11*10**p
    assert len(str(A))==len(str(M))==L+g
    assert all(x!=rev(x) for x in (C,N,A,M))
    diff=[a-b for a,b in zip(tape(A),tape(M))]
    assert diff==[int(p<=i<=p+1) for i in range(L+g)]
    ec=[x-y for x,y in zip(carries(rc),carries(rn))]
    sign=1 if p>q else -1
    assert ec==[sign*int(lo+2<=i<=hi+1) for i in range(L+1)]
    assert sum(ec)==p-q
    assert sd(C)-sd(N)==1+9*(p-q)//2
    return C,N,A,M

checks=0; examples=[]
for L in range(2,101):
    for p in range(L-1):
        q=L-2-p; r=plateau(L,p)
        assert r==r[::-1] and eval10(r)==11*10**p
        assert sum(r)==2+9*(p-q)
        if L%2:
            assert abs(r[L//2])>18 or r[L//2]%2
        if L%2==0 and min(p,q)>=3 and abs(p-q)>=2:
            for g in (0,1):
                C,N,A,M=construct(L,p,g)
                checks+=1
                if L==14 and p in (3,9): examples.append((L,p,g,C,N,A,M))
print('physical flat/growth signed plateau pairs:', checks)
for x in examples: print('example',*x)

for L in (2,3):
    qs={}
    for n in range(10**(L-1),10**L): qs.setdefault(step(n), raw(n))
    for y,r0 in qs.items():
        for p in range(L-1):
            z=y+11*10**p
            if z in qs:
                assert [a-b for a,b in zip(qs[z],r0)]==plateau(L,p)
                assert L%2==0
    print('exhaustive forward image width',L,'distinct outputs',len(qs))

for a,b in product(range(4,35),repeat=2):
    if abs(a-b)<5: continue
    L=a+b+2; C=10**L-1; N=C-11*10**b
    for t in range(5):
        D=11*10**b if t==0 else 11**t*(10**a+10**b)
        assert C-N==D
        assert sd(C)-sd(N)==2**(t+1)
        if t<4:
            assert sum(carries(raw(C)))==sum(carries(raw(N)))
        C,N=step(C),step(N)
print('four-clock symbolic prefix controls PASS')
