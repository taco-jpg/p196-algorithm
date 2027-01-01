"""Supplementary arithmetic diagnostics for the all-width paper proofs."""
from itertools import product

def physical(q):
    c=[0]
    d=[]
    for x in q:
        y=x+c[-1]
        d.append(y%10); c.append(y//10)
    if c[-1]: d.append(c[-1])
    return d,c

def parity_count_formula(q):
    L=len(q)
    non=[i for i,x in enumerate(q) if x!=9]
    assert non
    H=lambda x:int(x>=10)
    chi=lambda x:(x+H(x))%2
    p=lambda x:x%2
    start,end=non[0],non[-1]
    if start==0:
        assert q[0]>=10
        out=2*chi(q[0])
    else:
        assert H(q[start])==1 and end==L-1-start
        out=2*(start-1+p(q[start]))
    for a,b in zip(non,non[1:]):
        r=b-a-1; x,y=q[a],q[b]
        if r==0:
            out+=chi(x)^chi(y)
        else:
            delta=H(x)^H(y)
            out+=(r-1)*delta+(p(x)^1^delta)+(p(y)^1^delta)
    assert out%2==0
    return out//2

def count(d): return sum((d[i]+d[-1-i])%2 for i in range(len(d)//2))
def coeffs(d): return [x+y for x,y in zip(d,d[::-1])]
def reverse_add(n): return n+int(str(n)[::-1])

checked=0
for L in range(1,9):
    for half in product(range(19),repeat=L//2):
        for middle in (range(0,19,2) if L%2 else [None]):
            q=list(half)+([] if middle is None else [middle])+list(half[::-1])
            if q[0]==0: continue
            d,c=physical(q)
            if c[-1]:
                assert count(d)==parity_count_formula(q),(q,d,c)
            else:
                assert (count(d)==0)==(d==d[::-1]),(q,d,c)
            checked+=1
print('symmetric raw width <=8 diagnostics:',checked,'PASS')
for k in range(1,101):
    n=int('222999'*k+'444000'*k)
    m=reverse_add(n); p=reverse_add(m)
    d=list(map(int,str(m)))
    q=coeffs(list(map(int,str(n))))
    assert set(q)=={2,13} and q[0]==2
    assert str(n)!=str(n)[::-1] and str(m)!=str(m)[::-1] and str(p)==str(p)[::-1]
    assert len(str(n))==len(str(m))==len(str(p))==12*k
    assert count(d)==4*k-2
    r=coeffs(d)[:len(d)//2]
    assert sum((a-b)%2 for a,b in zip(r,r[1:]))==4*k-2
    assert count(list(map(int,str(p))))==0
print('explicit F,F creation/erasure family controls k=1..100 PASS')

def seed(q):
    L=len(q); d=[0]*L
    for i in range(L//2):
        d[-1-i]=min(9,q[i]); d[i]=q[i]-d[-1-i]
    if L%2:d[L//2]=q[L//2]//2
    assert d[-1]>0 and coeffs(d)==q
    return int(''.join(map(str,d[::-1])))

def grow_profile(W,r):
    L=W-1; u=0; v=[]
    for i,x in enumerate(r):
        u^=x
        v.append(13-u if i==0 else (2+10*u if 2*i+1==L else 2+u))
    return v+v[:L//2][::-1]

def flat_profile(W,r):
    l=h=0; v=[]
    ones=[i for i,x in enumerate(r) if x]
    j=ones[1] if W%2==0 and len(ones)%2 else -1
    for i,x in enumerate(r):
        if i==j:
            assert l^h==x==1
            v.append(9)
        else:
            v.append(2+11*h)
            l,h=h,l^x
    if W%2:v.append(2+10*h)
    else:assert l==h
    return v+v[:W//2][::-1]

def verify(W,r,q,g):
    n=seed(q); m=reverse_add(n); p=reverse_add(m)
    d=list(map(int,str(m)))
    assert len(str(n))==W-g and len(d)==W
    assert tuple(x%2 for x in coeffs(d)[:W//2])==r
    assert str(p)==str(p)[::-1]
    if g or any(r):assert str(m)!=str(m)[::-1]

ng=nf=0
for W in range(3,21):
    for r in product(range(2),repeat=W//2):
        verify(W,r,grow_profile(W,r),1);ng+=1
        if W%2 or sum(r)!=1:
            verify(W,r,flat_profile(W,r),0);nf+=1
print('constructive parity saturation controls:',ng,'G;',nf,'F PASS')
