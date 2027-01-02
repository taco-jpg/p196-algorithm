#!/usr/bin/env python3
"""Exact replay for the heterogeneous two-gain construction (not a Lychrel proof)."""
import sys
sys.set_int_max_str_digits(0)
Q = 10**4
A = (4588, 4868)
C = (2146, 2316)
D = (99836, 96096)
E = (47201, 50941)

def rev(n):
    return int(str(n)[::-1])

def geom(t):
    return (Q**t-1)//(Q-1)

def packet(c,t):
    return c*(Q**t-1)

def build(k,layers=(),spacing=0):
    """layers: (positive run length >=2, amplitude type 0 or 1)."""
    assert k>=2 and spacing>=0
    l=2*k
    jobs=[(r,t,a) for t,a in layers for r in range(l)]
    jobs += [(r,1,int(r>=k)) for r in range(l) if r!=k-1]
    jobs += [(k-1,1,0)] # top singleton, fixes real outer digits
    positions=[]
    cursor=0
    for i,(r,t,a) in enumerate(jobs):
        assert t>=1 and a in (0,1)
        j=cursor+(r-cursor)%l + l*((i*7+3)%3)*spacing
        positions.append((j,t,a))
        cursor=j+t+2
    J=positions[-1][0]
    shift=l*((J+10+l-1)//l)
    positions=[(j+shift,t,a) for j,t,a in positions]
    m=positions[-1][0]+1
    assert m%l==k
    assert 2*positions[0][0]-(m-1)>=3
    return m,positions

def verify(k,layers=(),spacing=0):
    assert all(t>=2 for t,a in layers)
    l=2*k
    m,ps=build(k,layers,spacing)
    H=B=expected3=0
    for j,t,a in ps:
        i=m-j-t
        assert i>=0
        h=geom(t)*Q**j
        lo=geom(t)*Q**i
        H+=A[a]*h
        B+=A[a]*h+C[a]*lo
        pa=packet(11*A[a],t)
        pc=packet(11*C[a],t)
        assert len(str(pa))==len(str(pc))==4*t+5
        assert pa+rev(pc)==packet(D[a],t)
        assert pc+rev(pa)==packet(E[a],t)
        expected3+=packet(D[a],t)*Q**j+packet(E[a],t)*Q**i
    n0=(Q-1)*(H+1)
    n1=(Q-1)*(Q**m+B+1)
    n2=11*(Q-1)*B
    n3=expected3
    n4=n3+rev(n3)
    ns=(n0,n1,n2,n3)
    assert all(n!=rev(n) for n in ns)
    assert all(a+rev(a)==b for a,b in zip(ns,ns[1:]))
    assert [len(str(n)) for n in ns]==[4*m+4,4*m+5,4*m+5,4*m+5]
    assert n0%(Q-1)==0
    assert n0%(Q**k-1)!=0 and n1%(Q**k-1)!=0
    assert n2%(Q**k-1)==0 and n2%(Q**l-1)!=0
    assert n3%(Q**l-1)==0
    assert n4%(Q**k-1)!=0
    assert n4%(Q-1)==k*5940%(Q-1)
    return (k,m,len(ps),len(str(n0)),str(n0)[:12],str(n3)[:12],str(n3)[-12:])

if __name__=='__main__':
    tests=[(k,layers,s) for k in (2,3,4,5,8,11) for layers,s in [((),0),(((2,0),),1),(((3,1),(5,0)),0),(((2,1),(7,0),(11,1)),2)]]
    for k,layers,s in tests:
        print(verify(k,layers,s))
    print(f'PASS: {len(tests)} constructions; {3*len(tests)} exact safe transitions; {4*len(tests)} nonpalindrome rows; fourth-clock rank obstruction in every case.')
