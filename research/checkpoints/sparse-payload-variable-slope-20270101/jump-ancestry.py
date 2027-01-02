"""Physical raw ancestry of variable-density-jump.py, paper-level only."""
from itertools import product
from random import Random

def masks(f,bits):
    b=[0]*(2*f+1)
    for i,x in zip(range(1,f//2,2),[0]+list(bits)):
        b[i]=x; b[f-i]=1-x
    b[f//2]=1
    for i in range(f): b[2*f-i]=b[i]
    R=[0]*(2*f)
    for i in range(f//2):
        R[i]=6 if i==0 else 4+(b[i]^b[i+1]); R[f-1-i]=9-R[i]
    for i in range(f): R[2*f-1-i]=R[i]
    P=[R[0]]+[a+d for a,d in zip(R,R[1:])]+[R[-1]]
    B=[0]+b+[0]
    Q=[(p-B[i]-B[i+2])//2+10*b[i] for i,p in enumerate(P)]
    return Q,P,R

def advance(S,p):
    T=set()
    for a,b,h in S:
        for u,v in product((0,1),repeat=2):
            d=p-h; x=d-a+10*u; H=x+v-10*b
            if 0<=x<=18 and 0<=d<=9 and 0<=H<=9:T.add((u,v,H))
    return T

def reverse(n):return int(str(n)[::-1])
def step(n):return n+reverse(n)
def value(a):return sum(x*10**i for i,x in enumerate(a))
def raw(a):return [x+y for x,y in zip(a,a[::-1])]
def digits(n):return list(map(int,str(n)[::-1]))

def check(f,bits):
    Q,P,R=masks(f,bits);w=len(Q)
    i=next(i for i in range(2,w) if Q[i]!=4)
    assert Q[:2]==[3,5] and Q[i] in (14,15) and i<=f//2
    assert 9 not in Q
    c=[0,0]
    for q in Q:c.append(c[-2]^(q%2))
    assert c==c[::-1] and c[-2:]==[0,0]
    A=[(q-c[i]-c[i+2])//2+10*c[i+1] for i,q in enumerate(Q)]
    N=[(q+c[i]-c[i+2])//2 for i,q in enumerate(Q)]
    assert A[:2]==[1,12] and A==A[::-1] and A[f]%2==0
    assert all(0<=x<=18 for x in A) and all(0<=x<=9 for x in N)
    assert raw(N)==Q and N[-1]>0 and value(A)==value(N)
    assert all(A[i]+c[i]==N[i]+10*c[i+1] for i in range(w))
    return A,N,R

def main():
    S=advance(advance({(0,1,1)},3),5)
    assert S=={(1,0,1),(0,0,2),(0,1,3),(1,1,2)}
    assert advance(S,4)==S and not advance(S,14) and not advance(S,15)
    count=0; rng=Random(1115)
    for f in range(4,41,4):
        for bits in product((0,1),repeat=f//4-1):check(f,bits);count+=1
    for f in range(44,401,4):
        for _ in range(8):check(f,[rng.randrange(2) for _ in range(f//4-1)]);count+=1
    count2=0
    for e in range(4,33,4):
        for k in range(4,33,4):
            f=e*k;n=f//4;x=[0]*(n+1)
            for j in range(1,n):x[j]=int(j%2==1 and (j//(e//2))%2==0)
            A,N,R=check(f,[x[j]^x[j+1] for j in range(1,n)])
            F=[sum(A[j::e]) for j in range(e)]
            assert F==[57*k//2 if j%2 else 12*k for j in range(e)]
            D=[None]*len(A)
            for j in range(e):
                h=(-j)%e
                if j>h:continue
                if j==h:
                    for i in range(j,len(A),e):
                        ii=len(A)-1-i
                        if i<ii:D[i]=max(0,A[i]-9);D[ii]=A[i]-D[i]
                        elif i==ii:D[i]=A[i]//2
                else:
                    inds=list(range(j,len(A),e));slack=F[j]//2-sum(max(0,A[i]-9) for i in inds)
                    for i in inds:
                        lo=max(0,A[i]-9);v=min(slack,min(9,A[i])-lo);slack-=v
                        D[i]=lo+v;D[len(A)-1-i]=A[i]-D[i]
                    assert slack==0
            s=value(D);nn=step(s);m=step(nn);t=step(m);u=step(t)
            assert nn==value(N) and t==11*value(R) and raw(D)==A
            assert all(z!=reverse(z) for z in (s,nn,m,t,u))
            assert [len(str(z)) for z in (s,nn,m,t,u)]==[2*f+1]*4+[2*f+2]
            mod=10**e-1;assert s%mod==nn%mod==t%mod==0 and m%mod!=0 and u%mod!=0
            assert t%(10**f-1)==0
            if e==k==4: print('example',s,nn,m,t,u)
            count2+=1
    print('ancestry checks',count,'rank-retained prefix constructions',count2)
if __name__=='__main__':main()
