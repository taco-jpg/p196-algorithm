#!/usr/bin/env python3
"""Exact representative checks, not a search or an all-time certificate."""

def val(a):
    return sum(d * 10**i for i, d in enumerate(a))

def rev(n):
    return int(str(n)[::-1])

def step(n):
    return n + rev(n)

def seed(q):
    assert q == q[::-1] and len(q) % 2 == 0
    a = [0] * len(q)
    for i in range(len(q)//2):
        a[i] = min(9, q[i])
        a[-1-i] = q[i] - a[i]
    assert a[-1] > 0 and a[0] > 0
    return val(a)

def carry(q):
    c = 0
    out = []
    for x in q:
        c = (x + c)//10
        out.append(c)
    return out

def decorated(p, c):
    q = [x+9*y for x,y in zip(p,c)]
    assert q == q[::-1] and carry(q) == c and c[0] == c[-1] == 1
    n = seed(q)
    s = step(n)
    t = step(s)
    assert s == val(p)+9*val(c) and t == 11*val(p)
    assert all(x != rev(x) for x in (n,s,t,step(t)))
    assert len(str(n)) == len(p) and len(str(s)) == len(str(t)) == len(p)+1
    return s,t

for m in (4,6,12):
    Q=10**m; B=[1]+[0]*(m-1); Br=B[::-1]
    cm=B+[1-x for x in B]+[1-x for x in Br]+Br
    cp=B+B+Br+Br
    half=[1+i%4 for i in range(m//2)]
    d=half+half[::-1]; D=val(d); e=[9-x for x in d]
    p=d+e+e+d
    assert val(p)==(Q*Q-1)*(Q+(Q-1)*D)
    s,t=decorated(p,cm)
    assert s%(Q-1)==0 and s%(Q*Q-1)!=0 and t%(Q*Q-1)==0
    assert step(t)==11*(Q*Q-1)*(2*(Q+(Q-1)*D)-Q//10)
    s,t=decorated(p,cp)
    assert s%(Q+1)==0 and s%(Q-1)!=0 and t%(Q*Q-1)==0
    d=[1]*(m//2)+[8]*(m//2)
    x=d+d[::-1]; p=x+x
    assert val(p)==(Q*Q+1)*(Q-1)*(Q-val(d))
    s,t=decorated(p,cm)
    assert s%(Q-1)==0 and s%(Q*Q+1)!=0 and t%(Q*Q+1)==0
    assert step(t)%(Q*Q+1)==0
    print(f'm={m}: minus->minus, plus->minus, minus->plus, retained target factors, four safe rows each PASS')

for r in (3,5,9):
    R=10**r
    q=[10]+[9]*(r-1)+[10]
    # r odd: even quotient width, with the second low digit <=8.
    a=[0]*(r+1)
    a[0]=9; a[-1]=1
    for i in range(1,(r+1)//2):
        a[i]=4; a[-1-i]=5
    h=val(a); assert step(h)==11*R
    n=(R+1)*h
    t=step(n)
    assert t==(10*R+1)*(11*R//10) and step(t)==rev(step(t))
    print(f'r={r}: single-overlap plus->plus increment hits palindrome immediately after target PASS')

r=3; R=10**r; h=5049
assert step(h)==14454
assert step((R+1)*h)% (10*R-1)==0
print('r=3: exceptional single-overlap plus->minus increment PASS')
