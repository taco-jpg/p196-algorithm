"""Literal regression checks for forward-nonuniform-stock-borrow-lift.
Not a proof of recurrence, not a Lean verification.
"""
def rev(n, width=None):
    s = str(n)
    if width is not None:
        assert len(s) <= width
        s = s.zfill(width)
    return int(s[::-1])

def verify(q, a, v):
    d = len(str(a)); U = 10**d; Y = 10**q; L = q-d
    assert q >= 3 and 1 <= d < q
    assert 0 < v < 10**L and rev(a) == a and rev(v,L) == v
    z = len(str(v))-len(str(v).rstrip('0'))
    s = d+z; p = q-z-1
    C = a*(Y+1)+U*v; N = C*(Y-1)
    target = 11*10**p*(10**(q+s)-1)
    assert N+rev(N) == target
    assert len(str(N)) == 2*q+d
    assert len(str(target)) == 2*q+d+1
    assert N != rev(N) and target != rev(target)
    c = C-a*Y-1; assert c >= a
    B = (10**s-1)//9*10**(q-s-1)
    E = (Y-1)*(C+U*(Y-rev(c,q))-rev(a))+99*U*B
    assert E == target
    return p,q+s

def two_step(q,z,H=0):
    ell=q-2-2*z; assert ell>=4
    assert 0<=H<10**ell and rev(H,ell)==H
    M=55*10**(ell-2)
    assert all(int(x)+int(y)<=9 for x,y in zip(str(M),str(H).zfill(ell)))
    v=10**z*(M+H); D=10**z*(M-55); Y=10**q
    C=50*Y+100*v+60; C1=55*Y+100*D+55
    N=C*(Y-1); N1=C1*(Y-1)
    assert N+rev(N)==N1 and N!=rev(N)
    assert len(str(N))==len(str(N1))==2*q+2
    assert rev(D,q-2)==D
    return verify(q,55,D)

if __name__=='__main__':
    cases=[(5,1,0,'1221'),(8,121,1,'313'),(12,3553,2,'1221'),
           (19,12321,3,'12344321'),(17,50005,1,'1234554321'),
           (32,1234321,8,'123454321'),(60,9876789,20,'1234567654321'),
           (62,7,29,'313'),(10,5,4,'9')]
    for q,a,z,W in cases:
        assert q-len(str(a))==len(W)+2*z
        print(q,a,z,W,'->',verify(q,a,int(W)*10**z))
    for q,z,H in [(6,0,0),(9,1,12221),(14,3,123321),
                  (28,6,12345677654321),(40,10,123456789987654321)]:
        print('two-step',q,z,H,'->',two_step(q,z,H))
    print('All 14 literal checks passed.')
