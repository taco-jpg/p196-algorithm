"""Odd rank e=4r+1 -> 2e after factor loss and recovery.
Paper-level polynomial identities and exact integer checks, not Lean validation.
Python 3; SymPy only for the symbolic certificate.
"""
from math import gcd
from itertools import chain
import sys
sys.set_int_max_str_digits(0)

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def rank(e): return 10**e-1

def cap_words(r):
    u=r-1
    return [
        ('48242'+'5242'*u+'2'+'5252'*r,
         '2525'*r+'2'+'2524'*u+'25274'),
        ('95'+'49'*(2*r-1)+'4'+'50'*(2*r)+'4',
         '50'*(2*r)+'4'+'49'*(2*r-1)+'558'),
        ('1810'+'89'*(2*r-2)+'889'+'10'*(2*r-1)+'09',
         '09'+'10'*(2*r-1)+'09'+'98'*(2*r-2)+'99017'),
        ('8920'+'8'*(4*r-3)+'79'+'1'*(4*r-2)+'99',
         '99'+'1'*(4*r-3)+'20'+'8'*(4*r-3)+'79198'),
    ]

def make_seed(r,z):
    e=4*r+1; s=2+2*e*z; w=4*e+s
    assert r>=1 and z>=1
    b=[4,7,12,4,2]+[4,12,4,2]*(r-1)+[2]+[5,2,5,2]*r
    q=b+[0]*s+b[::-1]; assert len(b)==2*e
    Q=[sum(q[j::e]) for j in range(e)]; assert Q==[18]*e
    d=[None]*w; k=(w-1)%e
    for j in range(e):
        jj=(k-j)%e
        if j>jj: continue
        if j==jj:
            for i in range(j,w,e):
                h=w-1-i
                if i>h: continue
                assert i!=h
                d[i]=max(0,q[i]-9); d[h]=q[i]-d[i]
        else:
            inds=list(range(j,w,e)); slack=9
            bounds=[]
            for i in inds:
                lo,hi=max(0,q[i]-9),min(9,q[i])
                if i==0: lo=hi=2
                bounds.append((lo,hi)); slack-=lo
            assert slack>=0
            for i,(lo,hi) in zip(inds,bounds):
                a=lo+min(slack,hi-lo); slack-=a-lo
                d[i]=a;d[w-1-i]=q[i]-a
            assert slack==0
    n=int(''.join(map(str,d[::-1])))
    assert d[0]==d[-1]==2 and all(sum(d[j::e])==9 for j in range(e))
    assert n%rank(e)==rev(n)%rank(e)==0
    assert all(d[i]+d[w-1-i]==q[i] for i in range(w))
    return n

def stock(n):
    d=str(n);i=(len(d)-1)//2;j=len(d)//2
    while i>=0 and d[i]==d[j]=='0':i-=1;j+=1
    return j-i-1

def check(r,z):
    e=4*r+1;f=2*e;s=2+2*e*z;p=2*e+s;w=4*e+s
    n=make_seed(r,z); states=[n]
    for _ in range(5): states.append(step(states[-1]))
    assert all(x!=rev(x) for x in states)
    assert [len(str(x)) for x in states]==[w,w,w,w+1,w+1,w+2]
    assert [stock(x) for x in states]==[s,s,s,s-1,s-1,s-2]
    for x,(a,b) in zip(states[1:5],cap_words(r)):
        assert x==int(a)*10**p+int(b)
    A,B=map(int,cap_words(r)[3]);assert 100*A+B==902*rank(f)
    assert [gcd(x,rank(e)) for x in states]==[rank(e),rank(e),9,rank(e),rank(e),9]
    assert states[4]%rank(f)==0
    assert gcd(states[5],rank(f))==(1089 if e%11==0 else 99)
    return states

# Word tokens: literal strings, or a single 4-digit word repeated u=r-1 times.
# Evaluated as polynomials in X=10^(4u), with exact rational coefficients.
# The recurrence below is proved by identity, not sampled over r.
TOKENS=[
    (['48242',('5242',),'2',('5252',),'5252'],
     ['2525',('2525',),'2',('2524',),'25274']),
    (['9549',('4949',),'4',('5050',),'5050','4'],
     [('5050',),'5050','4',('4949',),'49','558']),
    (['1810',('8989',),'889',('1010',),'10','09'],
     ['09',('1010',),'10','09',('9898',),'99017']),
    (['8920',('8888',),'8','79',('1111',),'11','99'],
     ['99',('1111',),'1','20',('8888',),'8','79198']),
]

def symbolic():
    import sympy as S
    X=S.Symbol('X')
    def value(tokens):
        a=0
        for t in tokens:
            if isinstance(t,tuple):
                word=t[0]; assert len(word)==4
                a=a*X+S.Rational(int(word),9999)*(X-1)
            else: a=a*10**len(t)+int(t)
        return S.expand(a)
    def reverse(tokens):
        return [((t[0][::-1],) if isinstance(t,tuple) else t[::-1]) for t in tokens[::-1]]
    for k in range(3):
        A,B=TOKENS[k];C,D=TOKENS[k+1]
        assert S.expand(value(A)+value(reverse(B))-value(C))==0
        assert S.expand(value(B)+value(reverse(A))-value(D))==0
    A,B=TOKENS[3]; R=10**10*X**2-1
    assert S.expand(100*value(A)+value(B)-902*R)==0
    H=10**5*X; J=(X-1)/9999
    P=[100*value(a)+value(b) for a,b in TOKENS]
    A,B=TOKENS[3]; C=value(A)+value(reverse(B)); D=value(B)+value(reverse(A))
    P.append(100*C+D)
    identities=[P[0]-(H-1)*(48490200000*J+4849526),
                P[1]-(H-1)*(95990400000*J+9600051)-9,
                P[2]-(H-1)*(18200000*X+83),
                P[3]-902*(H**2-1),
                100*P[4]-180389*(H**2-1)-109989]
    assert all(S.expand(x)==0 for x in identities)
    print('six cap recurrence and five integer factorization identities passed')

if __name__=='__main__':
    symbolic()
    count=0
    for r in range(1,101):
        for z in [1,2,3]: check(r,z);count+=1
    print('exact trajectory cases',count)
    print('example r=1,z=1',*check(1,1),sep='\n')
