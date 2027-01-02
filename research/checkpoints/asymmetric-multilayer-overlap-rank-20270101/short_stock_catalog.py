"""Exact small traveling-stock catalog, independent of stock count.
Requires moving_center.py from this checkpoint. No all-time claim."""
from moving_center import center_graph, z, f, g
from itertools import product
from collections import Counter

P,E,n=center_graph()
def closed(k):
    out=set()
    def walk(s,p):
        if len(p)==k:
            if s in E[p[-1]]:
                p=tuple(p)
                out.add(min(p[i:]+p[:i] for i in range(k)))
            return
        for v in E[p[-1]]:
            if v>=s:walk(s,p+[v])
    for s in range(len(P)):walk(s,[s])
    return sorted(out)

def primitive(p):
    return next(d for d in range(1,len(p)+1) if len(p)%d==0 and all(p[i]==p[(i+d)%len(p)] for i in range(len(p))))

def test():
    assert n==308 and len(P)==1954 and sum(map(len,E))==2470
    assert Counter(map(primitive,closed(2)))=={1:4}
    assert Counter(map(primitive,closed(4)))=={1:4}
    c=closed(6)
    assert Counter(map(primitive,c))=={1:4,3:10,6:4}
    assert [p[0] for p in closed(2)]==[0,100,207,307]
    print('exact period-24 stock catalogue:',c)
    # An example lies directly on the true-center root set.
    C=(141,415,642)
    assert C+C in c and C[0]<n
    assert [[P[i][t][0] for i in C] for t in range(4)]==[[8,14,8],[13,13,16],[8,8,14],[13,16,13]]
    Z=[z(q,a,b) for q,a,b in product(range(19),range(2),range(2))]
    # At any clock, adjacent outward extension of constant zero/18
    # stock has forced coefficient and outgoing ports, except even input.
    for q,e in [(0,0),(18,1)]:
        I=z(q,e,e)
        even=[O for O in Z if O[3]==I[1] and O[2]==I[4] and g(I,O)==q]
        odd=[O for O in Z if O[3]==I[1] and O[2]==I[4] and f(O)==q]
        assert set(even)=={z(q,a,e) for a in (0,1)}
        assert odd==[I]
        for O in even:
            nxt=[A for A in Z if A[3]==O[1] and A[2]==O[4] and g(O,A)==q]
            if O[1]!=e: assert not nxt
            else:assert nxt
    print('PASS constant 0/18 two-layer rigidity; arbitrary-depth exterior excluded')
if __name__=='__main__':test()
