from collections import defaultdict
from itertools import product
from functools import lru_cache
PORTS = tuple(product(range(2), repeat=2))
W = '00110110010'
E = defaultdict(list)
for u,v in PORTS:
    for x,b in product(range(19),range(2)):
        a=(x+u)//10
        if (x+b)//10==v:
            E[(u,v),(x+u)%10+(x+b)%10].append(((a,b),x))
@lru_cache(None)
def ff(s,bit):
    p,z=s
    return frozenset((r,t) for t,x in E[z,11*bit] for r,y in E[p,x])
@lru_cache(None)
def gf(s,bit):
    (u,v),h,z=s
    return frozenset(((a,b),(q+b)%10,t)
        for t,x in E[z,11*bit]
        for q,b in product(range(19),range(2))
        for a in [(q+u)//10]
        if (q+b)//10==v and (q+u)%10+h==x)
A=frozenset(product(PORTS,repeat=2))
B=frozenset(product(PORTS,range(10),PORTS))
trace=[]
for bit in map(int,W):
    A=frozenset(r for s in A for r in ff(s,bit))
    B=frozenset(r for s in B for r in gf(s,bit))
    trace.append((len(A),len(B)))
assert trace==[(11,84),(6,44),(6,22),(6,6),(5,3),(5,4),(5,1),(4,1),(4,1),(4,0),(0,0)]
print('all-port trace',trace)
weights=dict(zip(PORTS,[1000000,754878,569840,754878]))
weighted=[]
for p in PORTS:
    total=0
    for bits in product('01',repeat=13):
        if W in ''.join(bits):continue
        s=p
        for bit in bits:
            e=E[s,11*int(bit)]
            if not e:break
            assert len(e)==1
            s,_=e[0]
        else:total+=weights[s]
    weighted.append(total)
    assert total*100000**13 <= weights[p]*175482**13
assert weighted==[1493631330,1129448848,851456030,1129448848]
print('weighted totals',weighted)
def rev(n):return int(str(n)[::-1])
def f(n):return n+rev(n)
def ispal(n):return n==rev(n)
def mask(y,L):
    assert y%11==0
    w=str(y//11)
    assert len(w)==L and w==w[::-1] and set(w)<=set('01')
    if L%2:assert w[L//2]=='0'
    return w[:L//2]
def verify_path(x,k):
    q=x;steps=[];widths=[]
    for _ in range(k):
        z=f(q);steps.append('G' if len(str(z))>len(str(q)) else 'F');widths.append(len(str(q)));q=z
    return q,''.join(steps),widths
hits=defaultdict(int)
for x in range(1,300001):
    y,cal,L=verify_path(x,3)
    if cal[-1]=='G' and ispal(y):
        assert cal in ('FFG','GFG')
        w=mask(y,L[-1]);assert W not in w
        A=(frozenset([((0,0),(0,0))]) if cal=='FFG' else frozenset([((0,1),1,(0,0))]))
        step=ff if cal=='FFG' else gf
        for b in map(int,w):A=frozenset(t for s in A for t in step(s,b))
        assert A
        hits[cal]+=1
print('literal starts',300000,'three-clock growing palindrome hits',dict(hits))
base='595005999500594110000606000010'
half='101'+W+'1'
for r in range(501):
    x=int(base[:15]+'0'*(2*r)+base[15:]);assert x%11==0
    y,cal,L=verify_path(x,2)
    k=int(half+'0'*(2*r)+half[::-1]);assert y==11*k and cal=='FG' and ispal(y)
    assert not ispal(x) and not ispal(f(x))
print('strict separation family audits',501)
