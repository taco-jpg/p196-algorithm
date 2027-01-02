#!/usr/bin/env python3
"""Deliberately selected boundary/borrow cases for the exact cap classification.
No candidate search, no finite-grid enlargement, no existence certificate.
"""
def rev(n, w=None):
    if w == 0:
        assert n == 0
        return 0
    s = str(n)
    if w is not None:
        assert len(s) <= w
        s = s.zfill(w)
    return int(s[::-1])

def step(n):
    return n + rev(n)

def tape(D,a,m):
    b=0; out=[]
    for i in range(m):
        b=int((D//10**i)%10 < (a//10**i)%10+b)
        out.append(b)
    return out

def classify(m,a,D,expected):
    Q=10**m; k=len(str(a)); p=10**k; b=rev(a,k)
    K=a*Q+D; n=(Q-1)*(K+1); N=step(n)
    bs=tape(D,a,m)
    E=sum(bs[i]*10**(m-2-i) for i in range(m-1))
    t=0; u=a
    while u%10==0:
        t+=1; u//=10
    if D>=a:
        base=(a+p)*Q+D-p*rev(D,m)-b
        correction=99*p*E
        assert N==(Q-1)*(base+1)+correction
        kind='flat' if not any(bs) else 'alternating-clear' if m%2==0 and bs==[1-i%2 for i in range(m)] else 'lost'
    elif a==10**(k-1):
        base=(2*a-rev(D,k-1))*Q+D+1
        correction=0
        assert N==(Q-1)*(base+1)
        kind='width-drop'
    else:
        base=(a+p)*Q+D-p*rev(D,m)-b
        correction=99*p*E+11*p-11*10**(k-1-t)
        assert N==(Q-1)*(base+1)+correction
        kind='terminal-run' if bs==[int(i>=t) for i in range(m)] else 'alternating-spill' if m%2==0 and t==0 and bs==[i%2 for i in range(m)] else 'lost'
    assert kind==expected, (m,a,D,kind,expected,bs)
    assert (N%(Q-1)==0)==(kind!='lost')
    if kind!='lost':
        K1=N//(Q-1)-1; a1,D1=divmod(K1,Q)
        assert a1>=a
        if kind!='flat': assert a1>a
        if a1==a:
            assert D%p==p-1 and D1%p==p-1-b
            N1=step(N)
            if N1%(Q-1)==0:
                assert (N1//(Q-1)-1)//Q>a
    print(f'm={m} a={a} D={D}: {kind}; tape={"".join(map(str,bs))} PASS')

cases=[
(3,2,986,'flat'),
(4,515,1434,'alternating-clear'),
(4,5151,6342,'lost'),
(4,857,123,'terminal-run'),
(4,850,123,'terminal-run'),
(4,9511,8702,'alternating-spill'),
(4,1000,123,'width-drop'),
(3,1,0,'width-drop'),
(3,51,42,'lost'),
(5,3,99999,'flat'),
(7,1000010,1000020,'flat'),
(8,10**7,1234567,'width-drop'),
(8,5151515,14343434,'alternating-clear'),
(8,95151511,87070702,'alternating-spill'),
]
for case in cases: classify(*case)

# Alternating-clear near-full cap, with actual larger-rank modulus tests.
# m=22 includes the divisibility-by-121 exceptional congruence k=21.
for m in (4,8,22,44):
    Q=10**m; k=m-1; p=10**k
    a=sum((5 if i%2==0 else 1)*10**i for i in range(k))
    L=sum((4 if i%2==0 else 3)*10**i for i in range(k))
    D=p+L
    assert tape(D,a,m)==[1-i%2 for i in range(m)]
    n=(Q-1)*(a*Q+D+1); N=step(n)
    A=a+p-rev(L,k); Y=p+L-rev(a,k)
    assert N==(Q-1)*(A*Q+Y+1)
    assert N%(10*Q-1)!=0 and N%(10*Q+1)!=0
    print(f'm={m}: near-full alternating clear retains old rank, excludes both +1 factors PASS')
