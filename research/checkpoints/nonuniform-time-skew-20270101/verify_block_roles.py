"""Exact integer regression for the paper identities, not an existence proof."""
from itertools import product
import sys
sys.set_int_max_str_digits(0)
def R(n): return int(str(n)[::-1])
def F(n): return n+R(n)
def C(n): return R(F(n))==9*n
def cat(pre, blocks, suf):
    return int(str(pre)+''.join(f'{b:04d}' for b in blocks)+str(suf))
def check(A):
    k=len(A); B=10000
    N=cat(90,[900*a+990 for a in A],9)
    M=cat(99,[1980*a-7821 for a in A],99)
    f=cat(18,[81*a+1089 for a in A],18)
    g=cat(99,[891*a+1980 for a in A],99)
    h=cat(199,[1782*(a-4) for a in A],98)
    assert F(N)==f and F(f)==g and F(g)==h==F(M)
    assert C(N) and C(M)
    assert F(F(N))==F(10*N) and F(F(M))==F(10*M)
    assert all(n!=R(n) for n in (N,f,g,h,M))
    if all(a in (7,8) for a in A):
        D=[2*a-8 for a in A]
        T=F(F(F(M)))
        P=cat(100+D[0],
              [1979*d+e-8910 for d,e in zip(D,D[1:])]+[1979*D[-1]-8901],
              989)
        debt=9900000*sum(B**(k-i-1) for i in range(1,k)
                         if D[i-1]==6 and D[i]==8)
        assert R(T)==9*P
        assert F(P)-T==debt
        assert (F(P)==T)==(len(set(D))==1)
        assert all(n!=R(n) for n in (P,F(M),F(F(M)),T))
    return N
if __name__=='__main__':
    count=0
    for k in range(1,9):
        for first in product(range(5,9),repeat=(k+1)//2):
            check(first+first[:k//2][::-1]);count+=1
    for a in range(5,9):
        for k in (9,17,33,100,501):
            check((a,)*k);count+=1
    print('PASS',count,'exact integer payload checks; no all-time claim')
