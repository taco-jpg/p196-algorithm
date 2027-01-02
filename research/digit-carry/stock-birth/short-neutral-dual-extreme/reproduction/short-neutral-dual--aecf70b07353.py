#!/usr/bin/env python3
"""Short neutral GFF simultaneous 18/centered0 birth. Original folded carries + literal integer replay."""
from itertools import product
A=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
B=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
C=[2,11,1,6,8,1,7,15,9,3,9,4,7,9,10,16,9,11,4,10,8,8,9,11,11,4,14,10,13,15,3,5,17,8,9,9,12,17,5,1,12,8,6,6,4,6,15,9,10,8,14,5]
D=[5,2,3,12,16,2,15,10,9,7,18,8,15,9,1,14,0,3,10,0,17,17,9,3,3,10,9,2,8,11,7,11,14,18,9,9,5,15,11,3,4,17,12,12,8,13,11,0,1,18,8,11]
M=[[4,4,14,14],[14,8,9,10,4],[8,18,9,0,10],[17,16,9,2,1]]
def expected(t,u,v):
    if t==0:return A+[9]*u+M[0]+[9]*v,4
    if t==1:return B+[9]*(u-1)+M[1]+[9]*(v-1)+[14],None
    if t==2:return C+[9]*(u-1)+M[2]+[9]*v,None
    if t==3:return D+[18]*(u-1)+M[3]+[0]*v,None
    raise ValueError(t)
def physical(q,c):
    m=len(q); l=[0];h=[0]*(m+1)
    assert all(0<=x<=18 for x in q) and q[0]>0
    assert c is None or (0<=c<=18 and c%2==0)
    for x in q:l.append((x+l[-1])//10)
    h[m]=l[m] if c is None else (c+l[m])//10
    for i in reversed(range(m)):h[i]=(q[i]+h[i+1])//10
    g=h[0]
    a=[(q[i]+h[i+1])%10 for i in range(m)]
    b=[(q[i]+l[i])%10 for i in range(m)]
    d=[g]+a
    Q=[b[i]+(d[i] if g else a[i]) for i in range(m)]
    if g:
        if c is None: C=2*d[m]
        else:Q.append(d[m]+(c+l[m])%10);C=None
    else:C=None if c is None else 2*((c+l[m])%10)
    return (Q,C),list(zip(l,h,d)),g
def canonical(q,c):
    a=[max(0,x-9) for x in q];b=[x-y for x,y in zip(q,a)]
    assert a[0]>0
    return int(''.join(map(str,a))+('' if c is None else str(c//2))+''.join(map(str,reversed(b))))
def folded(n):
    s=str(n);m=len(s)//2
    return [int(s[i])+int(s[-1-i]) for i in range(m)],(2*int(s[m]) if len(s)%2 else None)
def reverse(n): return int(str(n)[::-1])
def literal(u,v):
    n=canonical(*expected(0,u,v)); rows=[]
    for t in range(4):
        q,c=expected(t,u,v)
        assert folded(n)==(q,c) and n!=reverse(n),(u,v,t)
        target,ports,g=physical(q,c)
        assert g==[1,0,0,0][t]
        assert sum(M[t])%9==0
        assert all(a+b==18 for a,b in zip(M[t],reversed(M[t])))
        if t<3:assert target==expected(t+1,u,v),(u,v,t,target)
        rows.append((q,c,ports,g))
        n+=reverse(n)
    return rows
def insert(q,i,n):
    return q[:i]+[q[i]]*n+q[i:]
def main():
    base=literal(10,10)
    cuts=(55,70)
    expected_ports=[((1,0,9),(1,0,9)),((0,1,0),(0,1,0)),((0,0,9),(1,1,0)),((1,1,9),(0,0,0))]
    for t,(q,c,p,g) in enumerate(base):
        for j,i in enumerate(cuts):assert p[i]==p[i+1]==expected_ports[t][j]
        # The G pending digit must also loop, so (l,h,d) is sufficient for every F/G edge.
        # During G the old immediate output and delayed output align because the inserted
        # physical loop begins/ends at exactly the same encoded cut.
        for u,v in product((0,1,7),(0,1,11)):
            q_uv=insert(insert(q,cuts[1],v),cuts[0],u)
            assert (q_uv,c)==expected(t,10+u,10+v)
            if t<3:assert physical(q_uv,c)[0]==expected(t+1,10+u,10+v)
    for u,v in product((10,11,17),(10,11,21)):literal(u,v)
    # General proof uses the two independent identical full cut loops per t.
    # A valid Walk can repeat a loop any natural number of times; source and emitted
    # target labels are the listed constant stock value at exactly the same cut.
    # True terminal/leading state/clock unchanged; anti middle nonempty and literal high
    # outside the loops in all four rows. The macro is finite, NOT a recurrence.
    print('PASS original literal 36 rows; all independent full-port pump loops; GFF simultaneous neutral 18 and centered0 birth')
if __name__=='__main__':main()
