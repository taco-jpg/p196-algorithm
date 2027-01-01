#!/usr/bin/env python3
"""Exact finite arithmetic reproduction; not a Lean proof or a Lychrel witness."""
Q=(12,12,15,0,15)
def transition(a,x,g,c):
    b=(x+c)//10
    if (a+b)//10 != g:return None
    l=a//10
    aa=1+a%10 if g else 2*a+b
    xx=(a+b)%10+(x+l)%10 if g else (x+l)%10+(x+c)%10
    assert 1<=aa<=18 and 0<=xx<=18
    return aa,xx

states={(a,x) for a in range(1,19) for x in range(19)}
counts=[]
for g in map(int,'10100010100010100'):
    states={r for a,x in states for c in (0,1) if (r:=transition(a,x,g,c)) is not None}
    counts.append(len(states))
assert counts==[109,175,76,141,155,132,75,111,42,75,27,16,16,31,27,52,0]
print("17-clock relaxed two-column exclusion:",counts)

def bulk(q,g):
    m=len(q);l=[0]*m;h=[0]*m
    assert any(a!=9 for a in q)
    for i in range(3*m):l[(i+1)%m]=(q[i%m]+l[i%m])//10
    for i in reversed(range(3*m)):h[i%m]=(q[i%m]+h[(i+1)%m])//10
    assert all(l[(i+1)%m]==(q[i]+l[i])//10 and h[i]==(q[i]+h[(i+1)%m])//10 for i in range(m))
    L=[(q[i]+l[i])%10 for i in range(m)]
    H=[(q[i]+h[(i+1)%m])%10 for i in range(m)]
    H=[H[i-g] for i in range(m)]
    return tuple(a+b for a,b in zip(L,H)),any(a!=b for a,b in zip(L,H))

q=Q
for t,g in enumerate(map(int,'101000101000')):
    q,safe=bulk(q,g)
    if t==5:assert q==tuple(18-Q[(i-1)%5] for i in range(5))
assert q==tuple(Q[(i-2)%5] for i in range(5))
print("T6 complement and T12 return with correct bulk shifts checked")

W='0111000011100011000100101010'
A=[9,18,9,10,1,2,4,9,18,9,10,1,2,4,9,10,1,3,6,13,4,8,16,7,15,6,13,4,9]
assert len(W)==28 and W.count('1')==12
q=Q
for g in map(int,W):
    q,safe=bulk(q,g);assert safe
assert q==tuple(18-Q[(i-6)%5] for i in range(5))
print("T28 alternate bulk return, all outputs unequal at some bulk pair:",q)
X=set(range(19))
for t,g in enumerate(map(int,W)):
    X={r[1] for x in X for c in (0,1) if (r:=transition(A[t],x,g,c)) is not None and r[0]==A[t+1]}
    if not X:
        assert t+1==17
        print("Specified T28 scalar head trace excluded at clock",t+1)
        break
assert not X
