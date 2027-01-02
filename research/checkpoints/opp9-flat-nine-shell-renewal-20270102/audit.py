"""Direct decimal replay; not an infinite orbit certificate."""
from itertools import product
from random import Random

def fold(n):
    s=list(map(int,str(n))); m=len(s)//2
    return [s[i]+s[-1-i] for i in range(m)],2*s[m] if len(s)%2 else None

def step(q,c):
    l=0; A=[]
    for x in q:
        l,a=divmod(x+l,10); A.append(a)
    if c is None: h=l; C=None
    else: h,C=divmod(c+l,10)
    B=[]
    for x in reversed(q):
        h,b=divmod(x+h,10); B.append(b)
    B.reverse()
    if not h:return [a+b for a,b in zip(A,B)],None if C is None else 2*C,0
    t=[a+b for a,b in zip(A,[1]+B[:-1])]
    return (t,2*B[-1],1) if C is None else (t+[C+B[-1]],None,1)

def realize(q,c):
    hi=[min(9,x) for x in q]; lo=[x-h for x,h in zip(q,hi)]
    return int(''.join(map(str,hi+[c//2]+lo[::-1])))

def anti(u):return all(a+b==18 for a,b in zip(u,u[::-1]))

def audit(W,m,k=0):
    assert anti(W) and m in (1,2)
    q=[8,13]+[9]*(4*k+m)+[2]+W+[16]+[4,4,14,14]*k+[4]*m;c=6 if m==1 else 16
    n=realize(q,c); w=len(q)-2; rows=[n]
    assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
    for i in range(2):
        q,c,g=step(q,c); n=n+int(str(n)[::-1]);rows.append(n)
        assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
        assert g==i and q[:2]==([17,6] if i==0 else [8,14])
        assert c==(12 if i==0 else None)
        assert len(q)-2==w+i and anti(q[2:])
        if i==0: assert q[2:2+4*k+m]==q[-(4*k+m):]==[9]*(4*k+m)
        else: assert q[2]==15 and q[-1]==3
    return rows

if __name__=='__main__':
    count=0
    for k in range(4):
        for h in product(range(19),repeat=k):
            for z in ([],[9]):
                W=list(h)+z+[18-x for x in reversed(h)]
                for m in (1,2):audit(W,m);count+=1
    rng=Random(196)
    for _ in range(5000):
        h=[rng.randrange(19) for _ in range(rng.randrange(4,41))];W=h+([9] if rng.randrange(2) else [])+[18-x for x in reversed(h)]
        for m in (1,2):audit(W,m,rng.randrange(1,31));count+=1
    print('PASS',count,'families',2*count,'literal steps',3*count,'safe rows')
    for m in (1,2):print(m,audit([],m),audit([],m,1))
