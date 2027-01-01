#!/usr/bin/env python3
"""Exact finite certificate checks. No infinite-orbit claim."""
R = [
[4,3,2,2,1,5,4,2,0,0],
[3,2,2,1,1,2,1,1,0,0],
[4,2,1,2,1,0,0,0,0,0],
[2,1,1,1,1,0,0,0,0,0],
[4,3,6,3,1,3,2,5,1,0],
[3,1,1,1,0,2,1,1,0,0],
[4,6,1,0,0,3,2,0,0,0],
[1,1,0,0,0,1,0,0,0,0],
[1,0,0,0,0,0,0,0,0,0],
]
def rank(h):
    a,b=h
    assert 1 <= a <= 9 and 0 <= b <= 9
    return R[a-1][b]
def rot(x):
    return 2*(x%5)+x//5
def edges(a,b):
    if a <= 4 and b <= 4:
        yield 2*a,2*b
    if a <= 2 and b%5 <= 2:
        for e in (0,1):
            yield 4*a+b//5,4*(b%5)+e
    if a >= 5 and rot(a)+rot(b) <= 9:
        yield rot(a),rot(a)+rot(b)
E = {((a,b),y) for a in range(1,10) for b in range(10) for y in edges(a,b)}
assert len(E) == 69
assert max(map(max,R)) == 6
assert all(rank(y) < rank(x) for x,y in E)
path = [(5,2),(1,5),(5,0),(1,1),(2,2),(4,4),(8,8)]
assert all((x,y) in E for x,y in zip(path,path[1:]))
def pal(n):
    return str(n) == str(n)[::-1]
def step(n):
    return n+int(str(n)[::-1])
def obs(n):
    s=str(n)
    return s[:2],len(s)%2,n%99,sum(map(int,s))
def check(seq):
    assert all(step(x)==y for x,y in zip(seq,seq[1:]))
    assert pal(seq[0]) and pal(seq[-1])
    assert all(not pal(x) for x in seq[1:-1])
x=[144594495441,289188990882,577288872864,1045567755639,10411145411040,14422599522441]
check(x)
assert obs(x[0]) == obs(x[-1]) == ('14',0,0,54)
y=[181,362,625,1151,2662]
check(y)
assert rank((1,8)) == 0 and rank((2,6)) == 1
print("PASS: 90 head states, 69 edges, rank <= 6, exact first-return traces.")
