from math import gcd, lcm
from collections import defaultdict
import sys
sys.set_int_max_str_digits(0)

def normal(q):
    out=[]; c=0
    for x in q:
        c,d=divmod(x+c,10); out.append(d)
    return out+[c]

def evolve(q,g):
    d=normal(q); e=normal(q[::-1])[::-1]
    if g: return [x+y for x,y in zip(d,e)]
    return [x+y for x,y in zip([0]+d,e+[0])]

def crt(rs,vs):
    x=0; M=1
    for r,v in zip(rs,vs):
        g=gcd(M,r); assert (v-x)%g==0
        k=((v-x)//g*pow(M//g,-1,r//g))%(r//g) if r//g>1 else 0
        x+=M*k; M*=r//g
    return x,M

def make(m,b):
    assert m>=3 and b>=2 and m%2==1 and b%2==0
    r=2*(m+b); s=2*(m+2*b); t=s+5; u=s+10
    rs=[r,s,t,u]; M=lcm(*rs)
    assert gcd(r,s)==gcd(r,u)==gcd(s,u)==2
    assert gcd(r,t)==gcd(s,t)==gcd(t,u)==1
    groups=[(m,[0,0,0,0],([18]+[13]*(m-1),[0]+[5]*(m-1))),
            (b,[m,m,m+1,m+2],([4]*b,[5]*b)),
            (b,[m,m+b,m+b+2,m+b+4],([4]*b,[5]*b))]
    p=[]; end=-10
    for d,vs,qs in groups:
        x,mm=crt(rs,vs); assert mm==M
        for q in qs:
            a=x+M*max(0,(end+12-x+M-1)//M)
            p.append((a,q));end=a+d
    # first start 0 (end=-10 would require 2, so correct explicitly below)
    # physical placement can be translated by a multiple of M only for whole packets;
    # start first packet at 0 independently, retain subsequent separated positions.
    p[0]=(0,p[0][1]); assert p[1][0]>m+12
    L=M*((2*end+24+M-1)//M)
    assert L%2==0 and L>2*end+10
    p += [(L-a-len(q),q[::-1]) for a,q in p.copy()]
    p.sort(); assert p[0][0]==0 and p[-1][0]+len(p[-1][1])==L
    assert all(a+len(q)+10<=b for (a,q),(b,w) in zip(p,p[1:]))
    return rs,L,p

def evolve_packets(p,g):
    return [(a if g else a-1,evolve(q,g)) for a,q in p]

def sparse(p,L):
    d={}
    for a,q in p:
        for i,x in enumerate(q):
            if x:
                assert 0<=a+i<L and a+i not in d
                d[a+i]=x
    assert all(0<x<=18 and d.get(L-1-j,0)==x for j,x in d.items())
    return d

def alias(d,L,r,V):
    # Every pair is oriented by its residue, not its physical side.
    bins=defaultdict(list); out={}
    for i,x in d.items():
        j=L-1-i
        if i>j:continue
        a=i%r;b=j%r
        if i==j:assert x%2==0;out[i]=x//2;continue
        if a==b:
            out[i]=x//2;out[j]=x-x//2;continue
        if a>b:i,j=j,i;a,b=b,a
        lo=max(0,x-9);hi=min(9,x)
        # leading digit must be positive
        if i==L-1:lo=max(lo,1)
        if j==L-1:hi=min(hi,x-1)
        bins[a,b].append((i,j,x,lo,hi))
    for (a,b),rows in bins.items():
        todo=V[a]-sum(lo for i,j,x,lo,hi in rows)
        assert 0<=todo<=sum(hi-lo for i,j,x,lo,hi in rows),(a,b,todo,rows,V[a])
        for i,j,x,lo,hi in rows:
            z=min(todo,hi-lo);todo-=z;out[i]=lo+z;out[j]=x-lo-z
        assert todo==0
    A=[0]*r
    for i,x in out.items():A[i%r]+=x
    assert A==V and out[L-1]>0 and all(out.get(i,0)+out.get(L-1-i,0)==v for i,v in d.items())
    return out

def literal(d,L):
    a=bytearray(b'0')*L
    for i,x in d.items():a[L-1-i]=48+x
    assert a[0]!=48
    return int(a)

def rev(n):return int(str(n)[::-1])
def fold(n):
    s=str(n);return {i:int(s[-1-i])+int(s[i]) for i in range(len(s)) if s[-1-i]!='0' or s[i]!='0'}

def check(m,b,literal_check=False):
    rs,L,p=make(m,b);r,s,t,u=rs
    E={1,m+2,m+b+4,m+2*b+6,m+3*b+8,m+4*b+10}
    e=[int(j in E) for j in range(u)]
    V=[9+10*e[j]-e[(j-1)%u] for j in range(u)]
    n=None; heads=[]; ranks=rs+[u,u]
    for k in range(7):
        width=L+min(k,3);d=sparse(p,width);heads.append(d[0])
        if literal_check:
            if k==0:n=literal(alias(d,width,r,[9]*r),width)
            assert len(str(n))==width and fold(n)==d and n!=rev(n)
        if k<6:
            rank=ranks[k];target=[9]*rank if k<4 else V
            Q=[0]*rank
            for i,x in d.items():Q[i%rank]+=x
            assert Q==[target[j]+target[(width-1-j)%rank] for j in range(rank)]
            a=alias(d,width,rank,target)
            if literal_check:
                N=literal(a,width)
                assert N%(10**rank-1)==0 and N+rev(N)==n+rev(n)
        if k<6:
            if literal_check:n+=rev(n)
            p=evolve_packets(p,k<3)
    assert heads[:6]==[18,9,10,1,2,4],heads
    return rs,L,heads

if __name__=='__main__':
    count=0
    for m in range(3,76,2):
        for b in range(2,46,2):
            r=2*(m+b);s=2*(m+2*b);t=s+5;u=s+10
            if gcd(r,s)==gcd(r,u)==gcd(s,u)==2 and gcd(r,t)==gcd(s,t)==gcd(t,u)==1:
                check(m,b);count+=1
    print('sparse exact packet/CRT/alias cases',count)
    print('literal integer orbit',check(3,2,True))
