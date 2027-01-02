"""Literal integer regression; the accompanying paper proves all payload widths."""
from itertools import product
import sys
sys.set_int_max_str_digits(0)
B=10000

def R(n): return int(str(n)[::-1])
def F(n): return n+R(n)
def cat(p, blocks, s):
    return int(str(p)+''.join(f'{b:04d}' for b in blocks)+str(s))
def orbit(n,k):
    a=[n]
    for _ in range(k): a.append(F(a[-1]))
    return a
def palwords(alphabet,k):
    for h in product(alphabet,repeat=(k+1)//2):
        yield list(h+h[:k//2][::-1])
def raw(n): return [int(a)+int(b) for a,b in zip(str(n),str(n)[::-1])]
def check(D,blocks,kind):
    k=len(D)
    M=cat(99,[990*d+99 for d in D],99)
    Y=cat(19,blocks,998)
    m,v,u,t,w=orbit(M,4)
    assert F(Y)==u and F(F(F(Y)))==F(100*Y)==w
    assert raw(100*Y)==raw(t)
    assert all(x!=R(x) for x in (m,v,u,t,Y,100*Y))
    if kind=='S':
        P,rem=divmod(R(t),9); assert rem==0
        I=[i for i in range(k-1) if D[i:i+2]==[8,6]]
        E=1000*sum(B**(k-1-i) for i in I)
        L=1000*sum(B**i for i in I)
        Q=P+2*E-2000*L
        X=P+2*E-200*L
        assert F(P)-t==9900*L
        assert F(Q)==t and F(X)==t+1800*L-18*E
        assert F(10*X)==F(t) and raw(10*X)==raw(100*Y)
        assert all(x!=R(x) for x in (Q,X,10*X))
        N=cat(90,[900*((d+8)//2)+990 for d in D],9)
        assert orbit(N,3)[3]==F(M)
        assert all(x!=R(x) for x in orbit(N,2))
    return len(str(Y))

def suite():
    counts={}; mx=0
    for kind,alpha,left,right,yl,yr,tab,start in [
        ('S',(6,8),[],[],[],[],{6:6237,8:8613},1),
        ('A',(6,8),[2],[6],[2046],[6765],{6:6237,8:8613},0),
        ('B',(2,4),[6],[4],[6501],[4686],{2:2574,4:4950},0)]:
        count=0
        def test(a):
            nonlocal count,mx
            mx=max(mx,check(left+a+right,yl+[tab[d] for d in a]+yr,kind));count+=1
        for k in range(start,17):
            for a in palwords(alpha,k): test(a)
        for k in (101,500,1001):
            h=[alpha[i%2] for i in range((k+1)//2)]
            test(h+h[:k//2][::-1])
        counts[kind]=count
    print('PASS',counts,'total',sum(counts.values()),'max Y width',mx)
if __name__=='__main__': suite()
