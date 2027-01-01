"""Exact local inverse prefix table; not a finite orbit simulation.
Independent integer spot checks of the symbolic mixed B8 tile formula.
"""
from itertools import product

def f_inverse(q):
    states={(0,0,())}
    for v in q:
        states={(hi,(p+l)//10,w+(p,)) for h,l,w in states
                for p in range(1 if not w else 0,19) for hi in range(2)
                if (p+hi)//10==h and (p+hi)%10+(p+l)%10==v}
    return {w for _,_,w in states}

def g_inverse(q):
    if not q or not 1<=q[0]<=10:return set()
    p0=9 if q[0]==10 else q[0]+9
    states={(p0,1,p0//10,(p0,))}
    for v in q[1:]:
        states={(p,hi,(p+l)//10,w+(p,)) for a,h,l,w in states
                for hi in range(2) for p in range(19)
                if (a+hi)//10==h and (a+hi)%10+(p+l)%10==v}
    return {w for _,_,_,w in states}

def inverse(q):return f_inverse(q)|g_inverse(q)

def norm(q):
    carry=0;out=[]
    for p in reversed(q):
        carry,d=divmod(p+carry,10);out.append(d)
    if carry:out.append(carry)
    return tuple(reversed(out))

def raw(d):return tuple(a+b for a,b in zip(d,reversed(d)))

def val(q):
    n=0
    for x in q:n=10*n+x
    return n

def main():
    assert inverse((4,5,18))==set()
    states={(17,2,17,17,2)};counts=[len(states)]
    for _ in range(11):
        states=set().union(*(inverse(q) for q in states))
        counts.append(len(states))
    assert counts==[1,1,33,23,19,10,8,4,2,1,1,0]
    print("T6 prefix predecessor set empty; R3 inverse counts:",counts)
    A=(17,4,5,4,8,0);U=(17,13,14,4,8,0)
    C=(8,12,9,9,12,8);B=(17,5,0,0,5,17)
    for tile in (A,U):
        assert tile+(17,) in g_inverse(C+(8,))
        assert tile[:-1] in g_inverse(C[:-1])
        assert sum(x*(-1)**i for i,x in enumerate(tile))==22
    ports=[(0,0),(1,0),(1,1),(1,1),(1,1),(0,1),(0,0)]
    for i,(p,v) in enumerate(zip(C,B)):
        h,l=ports[i];hi,lo=ports[i+1]
        assert (p+hi)//10==h and (p+l)//10==lo
        assert (p+hi)%10+(p+l)%10==v
    for k in range(5):
        for tiles in product((A,U),repeat=k):
            T=sum(tiles,());X=10**(6*k);L=val(T);R=val(T[::-1])
            for odd in (False,True):
                if not odd and not k:continue
                m=2*k+int(odd);h=T+(17,13) if odd else T[:-1]
                c=14 if odd else 0;p=h+(c,)+h[::-1]
                a=tuple(min(x,9) for x in h)
                b=tuple(x-y for x,y in zip(h,a));d=a+(c//2,)+b[::-1]
                assert raw(d)==p and len(d)==6*m-1
                n0=val(d);n1=val(p);n2=val(C*m);n3=val(B*m)
                assert n0%11==0 and n0+val(d[::-1])==n1
                assert n1+val(norm(p)[::-1])==n2
                assert n2+val(norm(C*m)[::-1])==n3
                assert raw(norm(p))==C*m and raw(norm(C*m))==B*m
                assert n1==(100000*X*L+184547*X+R if odd else X*L//10+R)
                assert n2==930028*(10**(6*m)-1)//999999
                assert n3==1750067*(10**(6*m)-1)//999999
                assert all(n!=int(str(n)[::-1]) for n in (n0,n1,n2,n3))
    print("B8 local carry checks and integer spot checks passed.")

if __name__=="__main__":main()
