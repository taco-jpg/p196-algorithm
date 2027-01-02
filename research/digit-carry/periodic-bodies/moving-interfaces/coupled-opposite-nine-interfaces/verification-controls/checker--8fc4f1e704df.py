"""Local arithmetic and literal reverse/add regression, not an all-time proof."""
from itertools import product
from random import Random

W = (0, 16, 5, 8, 3, 11, 14)
H = (10, 7, 12, 13, 11, 5, 7, 4)
comp = lambda q: tuple(18-x for x in q)
V, J = comp(W[::-1]), comp(H[::-1])

def carry(q,c):
    return (q+c)//10

def scans(q,a,b):
    A=[a]; B=[0]*len(q)+[b]
    for x in q: A.append(carry(x,A[-1]))
    for i in range(len(q)-1,-1,-1): B[i]=carry(q[i],B[i+1])
    return A,B

def F(q,a,b):
    A,B=scans(q,a,b)
    return tuple(2*x+A[i]+B[i+1]-10*(A[i+1]+B[i]) for i,x in enumerate(q))

def G(q,a,b):
    A,B=scans(q,a,b)
    return tuple(q[i]+q[i-1]+A[i]+B[i]-10*(A[i+1]+B[i-1]) for i in range(1,len(q)))

assert G((9,)+W+(9,),1,0)==H
assert F(H,0,1)==W+(9,)
assert G((9,)+W[::-1]+(9,),0,1)==H[::-1]
assert F(H[::-1],1,0)==(9,)+W[::-1]
assert G((9,)+V+(9,),1,0)==J
assert F(J,0,1)==(9,)+V

bridge_cases=0
for s,a,b,q in product(range(2),range(2),range(2),range(19)):
    e=q+s-10*b
    if 0<=e<=9 and 4+a+e==14-10*s:
        assert (q,a,b)==(9,1-s,s)
        bridge_cases+=1
assert bridge_cases==2

absorb_cases=0
for q,a,b in product(range(19),range(2),range(2)):
    if q==9: continue
    s=int(q>9)
    if 2*q+a+b-20*s==9:
        assert q==4+10*s and a+b==1
        absorb_cases+=1
assert absorb_cases==4

def step(n):return n+int(str(n)[::-1])
def fold(n):
    d=tuple(map(int,str(n)))
    return tuple(d[i]+d[-1-i] for i in range(len(d)//2))
def literal(n):
    d=tuple(map(int,str(n)[::-1])); L=len(d)
    q=tuple(d[i]+d[L-1-i] for i in range(L)); c=[0]
    for x in q:c.append(carry(x,c[-1]))
    e=[x+c[i]-10*c[i+1] for i,x in enumerate(q)]
    if c[-1]:e.append(1)
    nn=sum(x*10**i for i,x in enumerate(e))
    assert nn==step(n) and len(str(nn))==L+c[-1]
    Q=fold(nn)
    for i in range(len(Q)):
        if c[-1]:
            if i==0: assert Q[i]==1+q[0]-10*c[1]
            else: assert Q[i]==q[i]+q[i-1]+c[i]+c[L-i]-10*(c[i+1]+c[L-i+1])
        else: assert Q[i]==2*q[i]+c[i]+c[L-i-1]-10*(c[i+1]+c[L-i])
    return nn,c[-1]

rng=Random(9621156)
for _ in range(2000):
    L=rng.randrange(1,100)
    n=rng.randrange(10**(L-1),10**L)
    literal(n)

def realize(q,center):
    h=[];l=[]
    for i,x in enumerate(q):
        y=rng.randint(max(1 if i==0 else 0,x-9),min(9,x))
        h.append(y);l.append(x-y)
    return int(''.join(map(str,h+([] if center is None else [center])+l[::-1])))

cases=0
for r,s,t in product(range(2,10),repeat=3):
    q=(17,)+(9,)*r+W+(9,)*s+V+(9,)*t+(0,)
    i=1+r;j=i+len(W)+s
    for center in (None,0,2,4):
        n=realize(q,center); n1,G1=literal(n);n2,G2=literal(n1)
        assert (G1,G2)==(1,0)
        Q1,Q2=fold(n1),fold(n2)
        assert Q1[i:i+len(H)]==H and Q1[j:j+len(J)]==J
        assert Q2[i:i+len(W)]==W and Q2[j+1:j+1+len(V)]==V
        assert Q2[i+len(W):j+1]==(9,)*(s+1)
        for x in (n,n1,n2):assert x!=int(str(x)[::-1])
        cases+=1
print(f'PASS: 6 explicit wall identities; {bridge_cases} bridge premises; {absorb_cases} F-absorption premises; 2000 literal formula cases; {cases} actual mixed-wall GF cases.')
