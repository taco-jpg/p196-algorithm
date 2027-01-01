#!/usr/bin/env python3
"""Finite arithmetic audit of paper identities, not an existence search."""
from itertools import product

def digits(x,m): return [(x//10**i)%10 for i in range(m)]
def val(w): return sum(a*10**i for i,a in enumerate(w))
def rev(x,m): return val(digits(x,m)[::-1])
def raw(A,m):
    d=digits(A,m)
    return [a+b for a,b in zip(d,d[::-1])]
def norm(q,beta=0):
    c=[beta]; y=[]
    for v in q:
        u=v+c[-1]; y.append(u%10); c.append(u//10)
    return y,c

def peel(Q,m):
    if m==0:
        assert Q==0
        return []
    if m==1:
        assert 0<=Q<=18
        return [Q]
    p=10**(m-1); r=Q%10; h=Q//p
    candidates=[a for a in (r,r+10) if 0<=a<=18 and 0<=h-a<=1]
    assert len(candidates)==1,(Q,m,candidates)
    a=candidates[0]; rem=Q-a*(p+1)
    assert rem>=0 and rem%10==0
    return [a]+peel(rem//10,m-2)+[a]

def mixed(Q,m,s):
    B=10**m; q=peel(Q,m); beta=1-s//10; y,c=norm(q,beta)
    K=val(c[1:][::-1]); D=Q-9*K; u=s%10; k=c[-1]
    assert 0<=D<B
    assert val(y)+k*B==Q+beta
    if s+2-k>=11:
        a=1; M=m+1; A=(18-s)*B+Q+beta
        P=(18-s+beta)*(B+1)+11*D
        bad=(s==11 and 11*D-2*Q==7*(B-1))
    else:
        a=s+1-k; M=m; A=Q+beta-k*B
        num=9*Q+11*D+beta*(B+10)-k*(10*B+1)
        assert num%10==0
        P=num//10
        bad=all(x>=9 for x in q)
    assert 0<=A<10**M and 1<=a<=9
    assert P==A+rev(A,M)
    return M,a,u,A,P,bad

def unwrapped(A,m):
    B=10**m; q=raw(A,m); Q=val(q); _,c=norm(q)
    K=val(c[1:][::-1]); V=val(c[1:]); D=Q-9*K
    r=digits(D,m); s=[(r[i] if i<m else 0)+(r[i-1] if i else 0)+(1 if i==m else 0)+(2 if i==0 else 0) for i in range(m+1)]
    y,e=norm(s); E=e[-1]; H=val(e[1:m+1][::-1]); L=H+K+V; A1=val(y)
    assert all(x<=3 for x in digits(L,m))
    assert 0<=L<=(B-1)//3
    assert A1==B+11*D+2-E*10*B
    assert rev(A1,m+1)==1+11*rev(D,m)+2*B-99*H-10*E
    assert A1+rev(A1,m+1)==22*Q+3*(B+1)-99*L-10*(B+1)*E
    assert (E==0)==(11*D+2<9*B)

if __name__=='__main__':
    # Exhaustive symmetric raw-word decoding independent of physical center parity.
    count=0
    for m in range(1,7):
        seen=set()
        for half in product(range(19),repeat=(m+1)//2):
            q=list(half)+list(half[:m//2][::-1]); Q=val(q)
            assert Q not in seen; seen.add(Q)
            assert peel(Q,m)==q
            count+=1
    print('symmetric raw decoding:',count)
    count=0; overflow=0; flatbad=0; growthbad=0
    for m in range(1,4):
        B=10**m
        for A in range(B):
            Q=A+rev(A,m); unwrapped(A,m)
            for a in range(1,10):
                for b in range(10):
                    s=a+b; M,h,u,A1,P,bad=mixed(Q,m,s)
                    n=(a+1)*10*B-10*A-10+b
                    nxt=n+int(str(n)[::-1]); predicted=(h+1)*10**(M+1)-10*A1-10+u
                    assert nxt==predicted
                    assert bad==(str(nxt)==str(nxt)[::-1])
                    assert P==A1+rev(A1,M)
                    count+=1; overflow+=M>m
                    flatbad+=bad and M==m; growthbad+=bad and M>m
    print('true original decimal steps:',count,'growth:',overflow,'flat Bad:',flatbad,'growth Bad:',growthbad)
    print('unwrapped affine identities:',sum(10**m for m in range(1,4)))
