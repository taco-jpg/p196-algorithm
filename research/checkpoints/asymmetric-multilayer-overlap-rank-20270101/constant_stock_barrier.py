"""Local exact barrier, independent of bridge width and temporal period."""
from itertools import product

def z(q,a,b): return q,a,b,int(q+a>=10),int(q+b>=10)
Z=[z(q,a,b) for q,a,b in product(range(19),range(2),range(2))]
def f(R):
    q,a,b,u,v=R
    return 2*q+a+b-10*(u+v)
def g(I,O):
    q,a,b,u,v=I
    p,d,e,w,x=O
    return q-10*u+v+p-10*x+w
def outer(I):
    G,F=I
    return {(A,B) for A in Z if A[3]==G[1] and A[2]==G[4] and g(G,A)==F[0]
            for B in Z if B[3]==F[1] and B[2]==F[4] and 0<=f(B)<=18}
def comp(R):
    q,a,b,u,v=R
    return 18-q,1-a,1-b,1-u,1-v
def test():
    for I,O in product(Z,repeat=2):
        assert comp(I) in Z and f(comp(I))==18-f(I)
        assert g(comp(I),comp(O))==18-g(I,O)
    for q,e,A,B in [(6,0,(6,15),((12,1,1,1,1),(17,0,1,1,1))),
                     (12,1,(3,12),((6,0,0,0,0),(1,1,0,0,0)))]:
        S={(G,F) for G in Z if G[0] in A for F in B}
        assert len(S)==16
        assert ((q,e,e,e,e),(18-q,1-e,1-e,1-e,1-e)) in S
        T=set().union(*(outer(I) for I in S))
        assert len(T)==152 and all(G[0] in A for G,F in T)
        assert {(G,F) for G,F in T if f(F) in A}==S
        assert 17 not in A
        print(q,'PASS 16 invariant, 152 outward records, next-G filter exactly 16')
if __name__=='__main__':test()
