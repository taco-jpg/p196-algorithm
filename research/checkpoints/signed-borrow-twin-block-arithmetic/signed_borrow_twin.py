#!/usr/bin/env python3
"""Signed borrow reversal and asymmetric twin-block exact arithmetic sanity.
All claims are algebraic identities, not an orbit search or recurrent closure.
"""
def rev(n):return int(str(n)[::-1])
def revpad(n,d):return int(str(n).zfill(d)[::-1])
def signed(c,B=100):return sum(x*B**i for i,x in enumerate(c))
def rho(c):
    n=len(c);b=0;out=[]
    for x in c:
        y=11*x-b;B=int(y<0)
        # D in0..99. Reversed decimal block D+9*(B-b).
        D=y+100*B
        assert 0<=D<=99 and revpad(D,2)==D+9*(B-b)
        out.append(x+10*(B-b))
        b=B
    assert b==0 and all(-9<=x<=9 for x in out)
    return list(reversed(out))
def test_borrow():
    for c in [[1,-1,1],[-1,0,1],[-9,-2,5,1],[5,-5,5,-5,5],[3,0,-7,1,-2,8,0]]:
        E=11*signed(c);assert E>0
        assert revpad(E,2*len(c))==11*signed(rho(c))
    c=[5,-5,5,-5,5];E=11*signed(c)
    assert E+revpad(E,2*len(c))==110*100**(len(c)-1)
def factor(C,E,L,I,J):
    return C*(10**L-1)-E*(10**J-10**I)
def hat(x,d):
    assert 1<=x<=10**d
    return 10**d-revpad(x-1,d)
def test_balanced():
    L,I,J=24,6,16;s=L-I-J
    C,E=1,11;n=factor(C,E,L,I,J)
    assert n!=rev(n)
    for _ in range(4):
        dc=len(str(C-1)) if C>1 else 0
        d=max(dc,len(str(E-1)) if E>1 else 0)
        z=d-dc;assert s>=z and min(I,J-I,L-J)>=d
        r=(hat(C,d)*(10**L-1)-hat(E,d)*10**s*(10**J-10**I))//10**z
        assert r==rev(n)
        C+=hat(C,d)//10**z
        E+=hat(E,d)*10**(s-z)
        n+=r;assert n==factor(C,E,L,I,J)
    assert (C,E)==(209,14069)
    # Conditional exact balanced reset identity, no claim it occurs on this orbit.
    C0=3;E0=5;I=4;J=10;L=16;s=L-I-J;g=L-J+I
    C=C0*(10**g+1);E=10**(g//2)*(C0*10**(s//2)+E0)
    assert factor(C,E,L,I,J)==factor(C0,E0,L+g,I+g//2,J+g//2)
def twin(a,b,c):
    return 10**(a+b+c)-10**(b+c)+10**c-1
def test_twin():
    for a,b,c in [(3,2,2),(4,7,2),(10,15,5)]:
        assert a>c>=2 and b>=a-c+1
        N=twin(a,b,c);R=rev(N);assert R==twin(c,b,a)
        M=N+R;N2=M+rev(M);N3=N2+rev(N2)
        assert N2==11*R and rev(N2)==99*N and N3==99*N+11*R
        assert [len(str(x)) for x in (N,M,N2,N3)]==[a+b+c+i for i in range(4)]
        assert all(x!=rev(x) for x in (N,M,N2,N3))
    # Actual palindromic reset, a negative finite contact example.
    for L in (4,9):
        n=9*10**(L-1)+9
        n2=n+rev(n);n2+=rev(n2)
        assert n2==99*10**(L-1)+99 and n==rev(n) and n2==rev(n2)
def main():
    test_borrow();test_balanced();test_twin()
    print('PASS signed reversal, balanced coefficient identities, conditional scale reset, exact asymmetric GGG phases, pal reset negative')
if __name__=='__main__':main()
