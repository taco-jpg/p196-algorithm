"""Paper construction regression: physical rank creation with stock intact.
Python only; not Lean certification and not a Lychrel proof.
"""
from random import Random
from itertools import product

def rev(n):
    return int(str(n)[::-1])

def ds(n):
    return sum(map(int,str(n)))

def stock(n):
    s=str(n); i=(len(s)-1)//2; j=len(s)//2
    if s[i]!='0' or s[j]!='0': return 0
    while i>=0 and j<len(s) and s[i]==s[j]=='0':
        i-=1; j+=1
    return j-i-1

def make(m,k,params,offset=0):
    # m>=2, k>=1, m divides d+k; offset>=0
    a=m+1; d=2*a; h=2*d+k; e=2*(d+k)
    assert m>=2 and k>=1 and (d+k)%m==0 and offset>=0
    assert len(params)==a and params[0]==8 and all(x in (2,4,6,8) for x in params)
    s=e-d+offset*e; w=2*h+s; p=h+s; H=10**h; Q=10**e-1
    P=list(params)+[18-x for x in params[::-1]]
    R=[16]*a+[2]*a
    b=P+[18]*k+R
    q=b+[0]*s+b[::-1]
    N0=sum((v//2)*10**i for i,v in enumerate(q))
    N=N0+1-10**m-10**(w-1)+10**(w-1-m)
    T=N+rev(N); U=T+rev(T)
    # exact physical checks, all widths, centers, factors
    assert len(str(N))==len(str(T))==w and len(str(U))==w+1
    assert all(n!=rev(n) for n in (N,T,U))
    assert (stock(N),stock(T),stock(U))==(s,s,s-1)
    assert N%(10**m-1)==rev(N)%(10**m-1)==0
    assert N%Q!=0 and T%Q==rev(T)%Q==U%Q==0
    assert ds(N)==ds(T)==9*e
    assert [int(x)+int(y) for x,y in zip(str(N)[::-1],str(N))]==q
    D=sum(v*10**i for i,v in enumerate(b)); S=sum(v*10**i for i,v in enumerate(b[::-1]))
    assert 10**(h-1)<=S<H and 10**(h-1)<=D<H
    assert T==S*10**p+D
    assert all(sum(q[i] for i in range(j,w,e))==18 for j in range(e))
    assert all(sum(int(str(T)[::-1][i]) for i in range(j,w,e))==9 for j in range(e))
    assert str(T)[0]==str(T)[-1]=='8' and str(U)[0]=='1' and str(U)[-1]=='6'
    return N,T,U,e,s

def main():
    rng=Random(20270101); n=0; mx=0
    for m in range(2,23):
        d=2*(m+1)
        for j in range(1,6):
            k=(-d)%m+j*m
            for z in range(5):
                params=[8]+[rng.choice((2,4,6,8)) for _ in range(m)]
                _,_,_,e,_=make(m,k,params,z)
                n+=1; mx=max(mx,e)
    # Verify injectivity through both physical clocks for all 4^m payloads.
    total=0
    for m in range(2,6):
        k=(-2*(m+1))%m+m
        T=set(); U=set()
        for p in product((2,4,6,8),repeat=m):
            _,t,u,_,_=make(m,k,[8,*p]); T.add(t); U.add(u)
        assert len(T)==len(U)==4**m
        total+=len(T)
    print('parametric regressions',n,'max rank',mx,'exhaustive distinct payloads',total)
    print('example',make(2,2,[8,4,6]))
if __name__=='__main__': main()
