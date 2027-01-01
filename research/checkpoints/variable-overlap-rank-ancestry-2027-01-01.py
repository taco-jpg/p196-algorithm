"""Integer diagnostics; not an all-time certificate or Lean verification."""
import sys
from math import gcd
from itertools import product
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

def rev(n, width=0):
    return int(str(n).zfill(width)[::-1])

def step(n):
    return n + rev(n)

def solution(d):
    assert d >= 5 and gcd(d, 6) == 1
    D = 10**d - 1
    J = D // 9
    t = (-6500 * pow(604395, -1, J)) % J or J
    A = 5 * (10**(d-1) + 1)
    V = 5 * (10**(d-3) + 1) * 100 + 44
    assert (t * (10*V - rev(V,d)) + 9*(A+1)) % D == 0
    return t, (t+1)*d

def literal(d):
    t,m = solution(d)
    H = ('5'+'0'*(d-4)+'544')*t+'5'+'0'*(d-2)+'5'
    q = ([4]+[9]*(d-4)+[14,14,4])*t+[4]+[9]*(d-2)+[14]
    assert len(H) == len(q) == m
    high = ''.join(str(min(x,9)) for x in q)
    low = ''.join(str(x-min(x,9)) for x in reversed(q))
    v = int(high+'9'+low)
    n = int(H+'9'+''.join(str(9-int(x)) for x in reversed(H)))
    P = 10**m
    seq = [v,n,(P+1)*(10*P-1),11*P*(10*P-1)]
    assert len(str(v)) == 2*m+1 and n%(10**d-1)==0
    assert all(x != rev(x) for x in seq)
    assert all(step(x)==y for x,y in zip(seq,seq[1:]))
    print('literal PASS: d,t,m,width =',d,t,m,len(str(v)))

def graph():
    initial = (0,1,1)
    target = {
        (0,1,1): {(1,0,8),(1,1,9)},
        (1,0,8): {(0,0,0),(0,1,1)},
        (1,1,9): {(1,1,0)},
        (1,1,0): {(1,0,8),(1,1,9)},
        (0,0,0): {(0,0,9)},
        (0,0,9): {(0,0,0),(0,1,1)},
    }
    reached = {initial}
    pending = [initial]
    while pending:
        a,c,h = s = pending.pop()
        outs = set()
        for b,e in product(range(2),repeat=2):
            q = 9-h-a+10*b
            hn = q+e-10*c
            if 0<=q<=18 and 0<=hn<=9:
                outs.add((b,e,hn))
        assert outs == target[s]
        for s2 in outs-reached:
            reached.add(s2)
            pending.append(s2)
    assert reached == set(target)
    print('inverse G alphabet: exact reachable six-state graph PASS')

if __name__ == '__main__':
    graph()
    for d in (5,7,11,13,17,19,23,25,29):
        print('modular PASS: d,t,m =',d,*solution(d))
    literal(5)
