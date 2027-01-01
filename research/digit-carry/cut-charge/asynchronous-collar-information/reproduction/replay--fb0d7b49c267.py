#!/usr/bin/env python3
"""Arithmetic regression and local defect-front counterexample.
Not a Lean proof, fixed-collar scan, or actual existence certificate.
"""
import random

def folded(n):
    d=list(map(int,str(n)))
    return [d[i]+d[-1-i] for i in range((len(d)+1)//2)],len(d)%2

def advance(q,p):
    m=len(q)-p
    s=q[:m]+([q[m]] if p else [])+q[:m][::-1]
    c=[0]; z=[]
    for x in s:
        a,r=divmod(x+c[-1],10)
        c.append(a);z.append(r)
    g=c[-1]
    A=[c[i] for i in range(m+1)]
    B=[c[len(s)-i] for i in range(m+1)]
    L=[q[i]+A[i]-10*A[i+1] for i in range(m)]
    R=[q[i]+B[i+1]-10*B[i] for i in range(m)]
    if p:
        D=q[m]+A[m]-10*B[m]; assert 0<=D<=9
    else:
        assert A[m]==B[m]
    if not g:
        out=[x+y for x,y in zip(L,R)]+([2*D] if p else [])
    elif m:
        out=[1+L[0]]+[L[i]+R[i-1] for i in range(1,m)]
        out+=([D+R[-1]] if p else [2*R[-1]])
    else:
        assert p;out=[1+D]
    digits=z+[g] if g else z
    assert out==[v+digits[-1-i] for i,v in enumerate(digits[:(len(s)+g+1)//2])]
    return out,p^g,g

def test_arithmetic():
    rng=random.Random(196);N=20000
    for _ in range(N):
        width=rng.randint(1,120)
        n=rng.randrange(10**(width-1),10**width)
        q,p=folded(n);v=n+int(str(n)[::-1]);y,p2,g=advance(q,p)
        assert (y,p2)==folded(v)
        assert (str(v)==str(v)[::-1])==(all(x<=9 for x in q) if not g else all(x in (0,11) for x in q))
    print(f"{N} exact integer steps: folded output, actual parity/center, F/G palindrome criterion PASS")
    D=[x for x in range(19) if x!=9]
    for _ in range(N):
        k=rng.randrange(1,100);q=[rng.choice(D) for _ in range(k)]
        h=[int(x>=10) for x in q];a=rng.randrange(2);b=h[0];tail=rng.randrange(2)
        A=[a]+h;B=h+[tail]
        y=[2*q[i]+A[i]+B[i+1]-20*B[i] for i in range(k)]
        rec=[];aa=a;bb=b
        for x in y:
            bn=(x-aa)%2;rec.append((x-aa-bn+20*bb)//2)
            aa,bb=bb,bn
        assert rec==q and bb==tail
        f=[x-9*z for x,z in zip(q,h)]
        prev=rng.choice(D);hp=int(prev>=10)
        gy=[a+prev-10*hp+f[0]]+[f[i-1]+f[i] for i in range(1,k)]
        fr=[gy[0]-a-prev+10*hp]
        for x in gy[1:]:fr.append(x-fr[-1])
        assert f==fr
    print(f"{N} random arbitrary-length local words: F carry-bit inversion and G alias-word inversion PASS")

# P34/p9 source exterior 2fc9d0c703f444d666b487bfc129c7d5a1207022.
ROWS="""5B481?405
:>=<97:45
1:859@09;
40A;9<292
81?4055B4
<97:45:>=
59@09;1:8
;9<29240A
4055B481?
:45:>=<97
09;1:859@
29240A;9<""".splitlines()
Q=[[ord(c)-48 for c in row] for row in ROWS]
assert all(len(row)==9 for row in Q)
P=12;p=9
def carry(q,b):return (q+b)//10
def q(t,i):return Q[t%P][i%p]
def a(t,i):
    j=i-1
    while q(t,j)==9:j-=1
    return int(q(t,j)>9)
def b(t,i):
    j=i
    while q(t,j)==9:j+=1
    return int(q(t,j)>9)
def L(t,i):return q(t,i)+a(t,i)-10*a(t,i+1)
def R(t,i):return q(t,i)+b(t,i+1)-10*b(t,i)
def G(t):return t%4==0

def partial_output(t,i,x,e):
    lo=i-1
    while q(t,lo)==9:lo-=1
    lo-=1
    B={i+1:e};A={j:a(t,j) for j in range(lo,i+1)}
    def at(j):return x if j==i else q(t,j)
    A[i+1]=carry(x,A[i])
    for j in range(i,lo-1,-1):B[j]=carry(at(j),B[j+1])
    l=lambda j:at(j)+A[j]-10*A[j+1]
    r=lambda j:at(j)+B[j+1]-10*B[j]
    return {j:l(j)+r(j-int(G(t))) for j in range(lo+1,i+1)}

# Concrete 24-edge abstract cycle; no collar-width enumeration.
# Each tuple is (phase, front residue, actual q at front, terminal carry).
WITNESS=[
(0,8,1,0),(1,8,1,0),(2,8,2,0),(3,6,1,0),
(4,6,3,0),(5,6,8,1),(6,5,10,0),(7,5,0,0),
(8,5,0,0),(9,5,9,0),(10,4,9,1),(11,4,9,1),
(0,3,9,1),(1,3,14,0),(2,3,9,1),(3,2,18,1),
(4,2,17,1),(5,2,9,0),(6,2,9,0),(7,0,10,0),
(8,0,1,0),(9,0,7,0),(10,8,15,0),(11,8,10,0)]

def check_front():
    for t in range(P):
        for i in range(p):
            assert q(t+1,i)==L(t,i)+R(t,i-int(G(t)))
    drift=0; contradictions=[]
    for z,(t,i,x,e) in enumerate(WITNESS):
        nt,ni,nx,ne=WITNESS[(z+1)%len(WITNESS)]
        out=partial_output(t,i,x,e)
        j=next(j for j,y in out.items() if y!=q(t+1,j))
        assert (nt,ni,nx)==((t+1)%P,j%p,out[j])
        drift+=j-i
        ys=[out[k] for k in range(j+1,i+1)]
        required=next((int(k>=10) for k in ys if k!=9),None)
        if required is not None and required!=ne:
            contradictions.append((z,t,i,ys,required,ne))
    assert drift==-9 and len(contradictions)==4
    print("24-edge abstract front cycle, drift",drift)
    print("Physical carry contradictions (edge, phase, residue, retained strip, required, requested):")
    for x in contradictions: print(x)

if __name__=="__main__":
    test_arithmetic()
    check_front()
