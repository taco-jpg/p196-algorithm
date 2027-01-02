"""Exact nonuniform C/A/B block barrier; no all-time conclusion."""
from itertools import product
from math import gcd
from random import Random
import sys
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
U={'C':['1219801','2439602','4879204','8660597','8420095'],
   'A':['11','22','44','88','77'], 'B':['121','242','484','869','838']}
V={'C':['0980221','1960442','3920884','7949579','5900248'],
   'A':U['A'], 'B':U['B']}
Q={'C':[1,2,1,9,18,9,0],'A':[1,1],'B':[1,2,1]}
R={'C':[11,11,10,8,8,10,0],'A':[11,0],'B':[11,11,0]}
def val(s): return int(s[::-1])
def rev(n): return int(str(n)[::-1])
def carry(s):
    c=1; b=[1]
    for x,y in zip(s,s[1:]):
        c=int(int(x)+int(y)+c>=10); b.append(c)
    return ''.join(map(str,b))
def folded(s):
    n=0
    for i,x in enumerate(s): n+=x*10**i
    return n
def split(q):
    h=len(q); digits=[0]*h
    for i in range(h//2): digits[i]=q[i]//2; digits[h-1-i]=(q[i]+1)//2
    if h%2: assert q[h//2]%2==0; digits[h//2]=q[h//2]//2
    assert digits[-1]>0
    return folded(digits)
def local():
    for c in U:
        for s,t in [(U[c],V[c]),(V[c],U[c])]:
            for i in range(3): assert val(s[i+1])==val(s[i])+val(t[i][::-1])
            assert all(int(a)+int(b)>=9 for a,b in zip(s[3],t[3][::-1]))
            assert all((int(a)+int(b)+1)%10==int(d) for a,b,d in zip(s[3],t[3][::-1],s[4]))
            d=val(carry(t[4])[::-1]); g=10**len(s[0])-1
            assert 990000*d==28746149*val(s[0])-17758239*val(s[1])+1109890*val(s[4])-989*g
            assert int(s[4][0])+int(s[4][1])>=10 and int(s[4][0])+int(t[4][0])>=10
            assert int(s[4][0]) in range(5,9) and int(s[4][-1]) in range(5,9)
def check(P):
    q=sum([Q[c] for c in P],[]);r=sum([R[c] for c in P],[])
    long=split(q+q[::-1]);short=split(r+r[-2::-1]);N=folded(q+q[::-1]);W=2*len(q);E=10**W
    assert long+rev(long)==short+rev(short)==N
    assert len(str(long))==W and len(str(short))==W-1 and long!=rev(long) and short!=rev(short)
    M=[]
    for t in range(5):
        s=''.join(U[c][t] for c in P)+''.join(V[c][t] for c in P[::-1]);X=val(s)
        assert N==X+(E-1 if t==4 else 0)
        assert len(str(N))==W+int(t==4)
        if 'C' in P: assert N!=rev(N)
        M.append(N);N+=rev(N)
    assert N==11*X and len(str(N))==W+1 and N!=rev(N);M.append(N)
    D=val((''.join(carry(U[c][4]) for c in P)+''.join(carry(V[c][4]) for c in P[::-1]))[::-1])
    N+=rev(N);M.append(N)
    assert N==22*X-99*(D-E//10) and len(str(N))==W+2 and N!=rev(N)
    assert 10000*N==-28746149*M[0]+17758239*M[1]-889890*M[4]+989879*E-890879
    for m in range(3,15):
        p=10**m-1
        if all(M[t]%p==0 for t in [0,1,4,5]):
            assert W%m==0 and (10*N-99)%p==0 and gcd(N,p)==gcd(99,p)
    return M,W
if __name__=='__main__':
    local();n=0
    for k in range(1,7):
        for t in product('CAB',repeat=k):check(''.join(t));n+=1
    rng=Random(196)
    for _ in range(100):check(''.join(rng.choice('CAB') for _ in range(rng.randrange(7,100))));n+=1
    for m in range(3,13):
        # Three separately phase-balanced, nonuniform superblocks.
        P='C'*(9*m)+'A'*(9*m)+'B'*(9*m)
        # Use independent blocks of length coprime to m instead.
        L=1+m*((8+m-1)//m);b=(L-7)%2;a=(L-7-3*b)//2
        T='C'+'A'*a+'B'*b;S=T[::-1]
        M,W=check(T*(9*m)+S*(9*m));p=10**m-1
        assert all(x%p==0 for x in M[:6]) and (10*M[6]-99)%p==0
        n+=1
    print('PASS',n,'exact arbitrary-order tile words and nonuniform phase-balanced rank-collapse controls')
