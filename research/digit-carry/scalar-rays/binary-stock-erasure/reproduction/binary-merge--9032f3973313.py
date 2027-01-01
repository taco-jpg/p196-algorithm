"""A single exact G edge erases arbitrary binary stock textures, at all widths."""
from verify import head,cap,realize,fold
from random import Random

def check(s,B,k,q,c):
    d=(s+s//10)%10;ns=2*d
    source=(10,)+B+(s,)*k+q
    qq,cc=cap(q,c,s,1)
    # Raw prefix (1,d+1) retained even if the second coefficient equals ns.
    # Number of pairs gained equals input center parity for a G edge.
    gain=int(c>=0);nk=k+len(B)-1+gain+len(q)-len(qq)
    assert nk>=1
    target=(1,d+1)+(ns,)*nk+qq
    n=realize(source,c);n2=n+int(str(n)[::-1]);z,ccc=fold(n2)
    assert len(str(n2))==len(str(n))+1 and z==target and ccc==cc
    assert str(n2)!=str(n2)[::-1]
    return z,ccc

def run():
    R=Random(19620270101);N=0
    for s in (2,4,6,8,10,12,14,16):
        a=s+9 if s<10 else s-9
        for m in range(1,9):
            from itertools import product
            image=set()
            for B in product((s,a),repeat=m):
                image.add(check(s,B,5,(3,7),0));N+=1
            assert len(image)==1
        for _ in range(2000):
            B=tuple(R.choice((s,a)) for _ in range(R.randrange(1,80)));k=R.randrange(5,15);q=tuple(R.randrange(19) for _ in range(R.randrange(12)));c=R.choice([-1]+list(range(0,19,2)))
            # cap formula normalizes a leading scalar; use arbitrary nonempty or empty normalized cap.
            while q and q[0]==s:q=q[1:];k+=1
            check(s,B,k,q,c);N+=1
    print('binary merger exact decimal transitions',N)
if __name__=='__main__':run()
