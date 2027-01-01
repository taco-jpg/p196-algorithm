"""Independent integer replay of signed direct-seam edges; no candidate recurrence claimed."""
from explore import O,ports,circ,inner_step,test_outer,phase_orbit
import random

def materialize(h,b,q,par,a,m):
    f=[h[x] if x<len(h) else b[(x-len(h))%len(b)] if x<a else q[(x-m)%len(q)] for x in range(m)]
    return f+([q[0]] if par else [])+f[::-1]

def seed(q):
    n=len(q);d=[0]*n
    for i in range(n//2):
        d[n-1-i]=min(q[i],9);d[i]=q[i]-d[n-1-i]
    if n%2:assert q[n//2]%2==0;d[n//2]=q[n//2]//2
    assert d[-1]>0
    return int(''.join(map(str,d[::-1])))

def fullcols(n):
    s=str(n);return [int(x)+int(y) for x,y in zip(s,s[::-1])]

def oriented(f,i,d):
    return sum(f(k) for k in range(i,i+d)) if d>=0 else -sum(f(k) for k in range(i+d,i))

def flux(q,i,d,g):
    A,B,L,R=ports(q);p=len(q)
    return A[i%p]-B[i%p]-oriented(lambda k:L[k%p],i,d)-oriented(lambda k:R[k%p],i,d-g)

def run(N=2000):
    rng=random.Random(196);edges=neg=advanceflat=borrow=checks=0
    for _ in range(N):
        p=rng.randrange(1,16);k=(p+1)//2;h=tuple(rng.randrange(19) for _ in range(k));q0=h+h[:p//2][::-1]
        t=rng.randrange(24);q,par,_=phase_orbit(q0,t);g=int(t%4==0);e=(par+g)//2;q1,par1=inner_step(q,par,g)
        h,b=O[t%12];h1,b1=O[(t+1)%12];A,B,L,R=ports(b);l,c=circ(q)
        for i in range(9):
            for j in range(p):
                if (A[i],B[i])!=(c[j],c[(par-j)%p]):continue
                eq=lambda x:b1[(i+x)%9]==q1[(j+x-e)%p]
                for d in range(-4,g+5):
                    if g and ((d<=0 and R[(i-1)%9]!=l[(par-j)%p]) or (d>=1 and L[i]!=l[j])):continue
                    if any(not eq(x) for x in range(d,0)) or any(not eq(x) for x in range(g,d)):continue
                    a=34+i+18;m=a-j+5*p+20*p
                    assert a>34+4 and m-a>6
                    w=materialize(h,b,q,par,a,m);n=seed(w);assert fullcols(n)==w
                    n1=n+int(str(n)[::-1]);actual=fullcols(n1)
                    expected=materialize(h1,b1,q1,par1,a+d,m+e)
                    assert actual==expected,(p,t,i,j,d)
                    edges+=1;neg+=d<0;advanceflat+=not g and d>0;borrow+=d>e
        # exact oriented flux identity on random periodic outer intervals
        a=rng.randrange(-25,25);z=a+rng.randrange(15,50);da=rng.randrange(-4,5);dz=rng.randrange(-4,5)
        Q=sum(b[x%9] for x in range(a,z));C=sum(A[(x+1)%9]+B[x%9] for x in range(a,z))
        Q1=sum(b1[x%9] for x in range(a+da,z+dz))
        assert Q1==2*Q-9*C+flux(b,a,da,g)-flux(b,z,dz,g)
        checks+=1
    print('exact integer seam replay:',edges,'negative cut moves:',neg,'nongrowth forward moves:',advanceflat,'inner stock borrowing:',borrow)
    print('exact oriented carry-flux checks:',checks)
if __name__=='__main__':test_outer();run()
