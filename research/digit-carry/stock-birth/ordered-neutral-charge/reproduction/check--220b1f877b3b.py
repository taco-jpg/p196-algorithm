"""Independent original decimal arithmetic regression; NOT an all-time certificate."""
import random
from collections import Counter

def row(n):
    d=list(map(int,str(n)[::-1])); w=len(d); h=w//2
    q=[d[i]+d[w-1-i] for i in range(w)]
    c=[0]; e=[]
    for v in q:
        x=v+c[-1]; e.append(x%10); c.append(x//10)
    g=c[-1]
    if g: e.append(g)
    m=n+int(str(n)[::-1]); assert e==list(map(int,str(m)[::-1]))
    Q=[0]
    for x in q[:h]: Q.append(Q[-1]+x)
    H=(w+g)//2; qp=[e[i]+e[w+g-1-i] for i in range(H)]
    Qp=[0]
    for x in qp: Qp.append(Qp[-1]+x)
    for k in range(1,h+1):
        if not g:
            assert (Qp[k]-2*Q[k]-c[w-k]+c[k])%9==0
            assert Qp[k]==2*Q[k]+c[w-k]-c[k]-9*(sum(c[1:k+1])+sum(c[w-k+1:w+1]))
        else:
            assert (Qp[k]-Q[k]-Q[k-1]-c[w-k+1]+c[k])%9==0
            assert Qp[k]==Q[k]+Q[k-1]+c[w-k+1]-c[k]-9*(sum(c[1:k+1])+sum(c[w-k+2:w+1]))
    if g:
        # G transport by one: includes new true-center pair when w is odd.
        for k in range(min(h,H-1)+1):
            # q[k] is the doubled center digit when w is odd and k=h.
            assert (Qp[k+1]-2*Q[k]-q[k]-c[w-k]+c[k+1])%9==0
    S={0,18}; B=D=0
    for i in range(h):
        if q[i] not in S and qp[i] in S:
            B+=1; assert q[i] in (8,9,10)
        if q[i] in S and qp[i] not in S: D+=1
        if q[i] in S and qp[i] in S: assert q[i]==qp[i]
    C=int(H>h and qp[-1] in S)
    assert sum(v in S for v in qp)-sum(v in S for v in q[:h])==B-D+C
    if g: assert qp[0] not in S
    if not g:
        for x,p in [(18,9),(0,0)]:
            b=sum(q[i] in ({8,9} if x==18 else {9,10}) and (q[i]+c[i])%10==p and (q[i]+c[w-1-i])%10==p for i in range(h))
            loss=sum(q[i]==x and ((q[i]+c[i])%10!=p or (q[i]+c[w-1-i])%10!=p) for i in range(h))
            assert qp.count(x)==q[:h].count(x)+b-loss
    assert (sum(e)-2*sum(d))%9==0
    return q[:h],c,qp,g,Q,Qp,B,D,C

def seed(q):
    assert q[0]==2
    hi=[1]+[min(x,9) for x in q[1:]]
    lo=[1]+[max(x-9,0) for x in q[1:]]
    return int(''.join(map(str,hi+lo[::-1])))

def family(a,b,c,d):
    p=[18]*a+[0]*b+[18]*c+[0]*d
    cuts=[6,4+a+2,4+a+b+2,4+a+b+c+2]
    qA=[2,3,4,9]+p; qB=[2,3,9,4]+p
    A=row(seed(qA)); B=row(seed(qB)); h=len(qA); w=2*h
    assert A[3]==B[3]==0
    assert Counter(qA)==Counter(qB)
    for k in cuts:
        assert A[4][k]==B[4][k] and A[4][k]%9==0
        assert A[1][k]==A[1][w-k]==B[1][k]==B[1][w-k]
        assert A[5][k]%9==B[5][k]%9==0
    assert A[2][:4]==[4,6,9,9] and B[2][:4]==[4,6,18,9]
    assert A[2][4:]==B[2][4:]
    assert B[6]==A[6]+1 and A[7:]==B[7:]

if __name__=='__main__':
    total=0
    for n in range(1,100001): row(n); total+=1
    rng=random.Random(196)
    for _ in range(3000):
        w=rng.randrange(1,161)
        n=rng.randrange(10**(w-1),10**w)
        row(n); total+=1
    for _ in range(500):
        family(*(rng.randrange(3,51) for _ in range(4)))
    print(f'PASS: {total} actual integer steps, 500 neutral-stock family pairs')
