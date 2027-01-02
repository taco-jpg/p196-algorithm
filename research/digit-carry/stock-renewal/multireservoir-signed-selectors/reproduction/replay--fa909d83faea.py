"""Exact original integer audit of the multi-reservoir selector.
The run identities in the accompanying note prove arbitrary parameters.
This program is only a finite independent check, plus a return diagnostic.
"""
from itertools import product
from random import Random
import sys
sys.set_int_max_str_digits(0)

def source(params):
    h = [3]
    for a, b, s in params:
        assert a >= 1 and b >= 1 and s in (0, 1)
        h += [10] + ([4]+[9]*a+[14]+[9]*(b+1) if s == 0
                     else [9]*(a+1)+[3]+[9]*b+[15]) + [0]
    return h + h[::-1]

def raw(n):
    d = list(map(int, str(n)[::-1]))
    return [x+y for x,y in zip(d,d[::-1])]

def realize(q):
    assert len(q)%2 == 0 and q == q[::-1] and q[0] == 3
    h = len(q)//2
    hi = [min(9,v) for v in q[:h]]
    lo = [v-w for v,w in zip(q[:h],hi)]
    hi[0],lo[0] = 2,1
    n = int(''.join(map(str,hi+lo[::-1])))
    assert raw(n) == q and len(str(n)) == len(q)
    return n

def successor(n): return n + int(str(n)[::-1])
def column(q):
    c=[0]; d=[]
    for x in q:
        z=x+c[-1]; d.append(z%10); c.append(z//10)
    if c[-1]: d.append(c[-1])
    return [x+y for x,y in zip(d,d[::-1])], c, d

def predicted(params):
    h1=[7];h2=[14];h3=[5]
    for i,(a,b,s) in enumerate(params):
        z=1 if i+1==len(params) else 2
        h1 += [0] + ([10]+[9]*a+[8]+[9]*(b+1) if s==0
                     else [9]*(a+1)+[8]+[9]*b+[10]) + [z]
        h2 += [1-s] + ([0]+[9]*a+[17]+[18]*(b+1) if s==0
                       else [18]*(a+1)+[17]+[9]*b+[0]) + [2*z+s]
        p=6-s if i==0 else 5+params[i-1][2]-s
        h3 += [p] + ([1,10]+[9]*(a-1)+[7,17]+[18]*b if s==0
                     else [9]+[18]*a+[17,7]+[9]*(b-1)+[10]) + [2*z+9 if s==0 else 2*z+1]
    return [h1+h1[::-1],h2+h2[::-1],h3+[4+2*params[-1][2]]+h3[::-1]]

def check(params):
    q=source(params);n=realize(q);mass0=sum(q)//2
    assert str(n)!=str(n)[::-1]
    for i,p in enumerate(predicted(params)):
        oldwidth=len(str(n));n=successor(n)
        q,c,d=column(q)
        assert q==p==raw(n)
        assert int(''.join(map(str,d[::-1])))==n
        assert c[-1]==(0,0,1)[i] and len(str(n))==oldwidth+c[-1]
        assert str(n)!=str(n)[::-1]
        if i==0:
            pos=1
            q0=source(params);_,c0,_=column(q0);L=len(q0)
            for a,b,s in params:
                for k in range(pos+2,pos+2+a):
                    assert (c0[k],c0[L-k])==((0,1) if s==0 else (1,0))
                for k in range(pos+3+a,pos+3+a+b):
                    assert (c0[k],c0[L-k])==((1,0) if s==0 else (0,1))
                pos+=a+b+5
    return mass0

if __name__=='__main__':
    R=Random(19620270101); families=0
    for a,b,s in product(range(1,16),range(1,16),(0,1)):
        check([(a,b,s)]);families+=1
    for m in range(2,13):
        for _ in range(100):
            params=[(R.randint(1,60),R.randint(1,60),R.randrange(2)) for i in range(m)]
            check(params);families+=1
    for _ in range(300):
        p=[(R.randint(1,100),R.randint(1,100),R.randrange(2)) for i in range(R.randint(1,10))]
        base=[(a,b,0) for a,b,s in p]
        assert sum(source(p))==sum(source(base))
        u,v=predicted(p),predicted(base)
        assert sum(u[0])==sum(v[0])
        assert (sum(u[1])-sum(v[1]))//2==9*sum(s*(a-b) for a,b,s in p)
    print(f'PASS {families} arbitrary-width sample families, {3*families} actual integer clocks, 300 signed mass controls')
