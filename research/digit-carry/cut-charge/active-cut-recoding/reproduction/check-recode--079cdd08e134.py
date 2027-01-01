"""Diagnostic checks of exact full-word recoding, not an existence proof."""
import random

def qword(n):
    d = list(map(int, str(n)[::-1]))
    return [x+y for x,y in zip(d,d[::-1])]

def recode(q):
    L=len(q)
    c=[0]
    for x in q:
        c.append((x+c[-1])//10)
    A=c[1:]
    B=A[::-1]
    X=[x-10*a+b for x,a,b in zip(q,A,B)]
    Y=[x-10*b+a for x,a,b in zip(q,A,B)]
    assert Y==X[::-1]
    if c[-1]:
        out=[X[0]]+[X[i]+Y[i-1] for i in range(1,L)]+[Y[-1]]
    else:
        out=[X[i]+Y[i]+(A[i-1] if i else 0)-A[i]+(B[i+1] if i+1<L else 0)-B[i] for i in range(L)]
    for q_i,a,b,x,y in zip(q,A,B,X,Y):
        if q_i!=9:
            assert a==b and x==y==q_i-9*a
        else:
            assert (x,y) in ((9,9),(0,0),(-1,10),(10,-1))
    return out,c

def check(n):
    q=qword(n)
    out,c=recode(q)
    assert out==qword(n+int(str(n)[::-1])),(n,q,out)
    assert sum(out)==2*sum(q)-18*sum(c)
    assert len(out)==len(q)+c[-1]

if __name__=='__main__':
    for n in range(1,100001):check(n)
    rng=random.Random(196)
    for _ in range(10000):
        width=rng.randint(1,200)
        check(rng.randrange(10**(width-1),10**width))
    print('110000 physical inputs checked; full-word, width, and mass identities agree.')
