from random import Random

def rev(n,d=None):
    if d is None: return int(str(n)[::-1])
    if d==0:
        assert n==0
        return 0
    assert 0<=n<10**d
    return int(str(n).zfill(d)[::-1])

def step(n): return n+rev(n)
def borrows(a,h,d):
    assert 0<=h<=a<10**d
    c=0; out=[]
    for i in range(d):
        c=int((a//10**i)%10 < (h//10**i)%10+c)
        out.append(c)
    assert out[-1]==0
    return out

def check(e,h,k):
    Q=10**e;R=Q-1;P=10**(e+h)+1
    assert 1<=h<e and 2<=k<=Q
    A=k-1; d=len(str(A)); H=A//10**h
    B=A-H; c=borrows(A,H,d)
    C=sum(c[i]*10**(d-2-i) for i in range(d-1)); loss=99*C
    assert loss==rev(B,d)+rev(H,d)-rev(A,d)
    N=k*P*R; V=10**d-rev(A,d)
    assert len(str(N))==2*e+h+d
    assert rev(N)+Q*loss==P*R*V
    T=step(N); assert T+Q*loss==P*R*(k+V)
    assert (T%P==0)==(loss==0)
    special=d==e and e%2==0 and h==1 and c==[int(i%2==0) for i in range(e)]
    assert (T%R==0)==(loss==0 or special)
    assert sum(map(int,str(N)))==18*e-9*sum(c)
    if k%9==2:
        assert N!=rev(N)
    return special,loss!=0

def exceptional(e):
    r=e//2;b=(1-r)%9+1
    A=sum((b if j==0 else 1)*10**(2*j+1) for j in range(r));K=A+1
    Q=10**e;R=Q-1;P=10*Q+1
    N=K*P*R;T=step(N);V=A+1-rev(A,e)
    assert K%9==2 and check(e,1,K)[0]
    assert T==R*(P*(Q+V)-Q) and T%10==0
    assert len(str(T))==3*e+2 and str(T)[0]=='1'
    assert N!=rev(N) and T!=rev(T)
    q=[int(x)+int(y) for x,y in zip(str(N),str(N)[::-1])]
    assert len(q)==3*e+1 and q[0]==q[-1]==10
    f=3*e//2
    assert sum(q[::f])>=20 and sum(q)==27*e
    return N,T

def main():
    rng=Random(12971); total=losses=specials=0
    for e in range(2,6):
        for h in range(1,e):
            for k in range(2,10**min(e,4)+1):
                sp,lo=check(e,h,k);total+=1;losses+=lo;specials+=sp
    for e in range(6,81):
        for _ in range(160):
            h=rng.randrange(1,e);d=rng.randrange(1,e+1)
            k=rng.randrange(10**(d-1)+1,10**d+1)
            sp,lo=check(e,h,k);total+=1;losses+=lo;specials+=sp
    for e in range(4,202,2): exceptional(e)
    print('general cases',total,'nonzero overlap corrections',losses,'exceptional rank-retaining cases',specials)
    print('parametric exceptional examples',99,'first concrete trajectory',exceptional(4))
if __name__=='__main__':main()
