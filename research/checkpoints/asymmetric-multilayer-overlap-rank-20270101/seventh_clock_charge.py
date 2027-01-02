"""Exact seventh-clock reflected-carry check; no all-time certificate."""
from itertools import product
from random import Random
from math import gcd
from compensated_rank import C,A,B,D,H,S,normalize,step
from compensation_stock_cost import plan
import sys
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
T=dict(C=C,A=A,B=B,D=D,H=H)
X={'C':'8420095','c':'5900248','A':'77','B':'838','D':'8448','H':'845548'}
I={'C':'010000','c':'000010','A':'1','B':'00','D':'010','H':'00000'}

def word(P):
    starts=[i for i,s in enumerate(P) if s==S]+[len(P)]
    rev={tuple(v):k for k,v in T.items()}
    return ''.join(rev[tuple(P[i:j])] for i,j in zip(starts,starts[1:]))

def initial(w):
    q=bytearray(s[0] for k in w for s in T[k])
    return normalize(q+q[::-1])

def residue(a,m):
    c=[0]*m
    for i,d in enumerate(a):c[i%m]+=d
    return sum(d*10**i for i,d in enumerate(c))%(10**m-1)

def tapes(w):
    assert w.startswith('C')
    v=w+w[::-1].replace('C','c')
    x=''.join(X[k] for k in v)
    b=''.join(str(int(int(X[v[j-1]][-1])+int(X[k][0])>=14))+I[k] for j,k in enumerate(v))
    return x,b

def check(w):
    x,b=tapes(w);W=len(x);a=initial(w)
    for t in range(5):
        assert a!=a[::-1];a=step(a)
    assert a!=a[::-1] and len(a)==W+1
    assert int(''.join(map(str,a[::-1])))==11*int(x[::-1])
    c=0;bb=[]
    for d,e in zip(a,a[::-1]):
        c=(d+e+c)//10;bb.append(str(c))
    assert ''.join(bb)==b+'1',(w,b,bb)
    a=step(a);assert a!=a[::-1] and len(a)==W+2
    z=step(a);assert z!=z[::-1] and len(z)==W+2
    n=int(''.join(map(str,a[::-1])));Bv=int(b)
    assert int(''.join(map(str,z[::-1])))==11*n-99*(1+10*Bv)

if __name__=='__main__':
    n=0
    for l in range(5):
        for w in product('CABDH',repeat=l):check('C'+''.join(w));n+=1
    r=Random(196)
    for _ in range(200):check('C'+''.join(r.choices('CABDH',k=r.randrange(1,50))));n+=1
    print('PASS',n,'arbitrary first-C words, exact seventh-clock tape, true width, safety and identity')
    for m in range(3,33):
        P,k=plan(m);w=word(P);a=initial(w);W=len(a)
        assert W%m==0
        for t in range(7):
            assert a!=a[::-1] and residue(a,m)==0;a=step(a)
        Q=10**m-1
        assert a!=a[::-1] and len(a)==W+2
        assert (10*residue(a,m)+9999)%Q==0
        assert gcd(residue(a,m),Q)==10**gcd(m,4)-1
    print('PASS 30 actual polynomial-stock rank cases m=3..32')
