from itertools import product
from random import Random

def R(x,h):
    assert 0<=x<10**h
    return int(str(x).zfill(h)[::-1])

def encode(A,B,h,M,m,r):
    assert 10**(h-1)<=A<10**h and 0<=B<10**h
    assert 0<M<10**m and (M%10 or M//10**(m-1))
    assert r>=0
    return A*10**(h+2*r+m)+M*10**(h+r)+B

def advance(A,B,h,M,m,r):
    assert r>=1
    H=10**h
    P=A+R(B,h); S=B+R(A,h); T=M+R(M,m)
    g=P//H; l=S//H; b=T//10**m
    assert g in (0,1) and l in (0,1) and b in (0,1)
    if g<l:
        return (P,S-H,h,T*10**r+1,m+2*r,0),(g,l,b)
    d=max(g,b)
    return (P,S,h+g,T*10**(d-g),m+2*d-g,r-d),(g,l,b)

def check(state):
    n=encode(*state)
    out,flags=advance(*state)
    t=encode(*out)
    assert n+int(str(n)[::-1])==t
    assert len(str(t))==len(str(n))+flags[0]
    A,B,h,M,m,r=out
    assert M%10 or M//10**(m-1)
    assert (str(t)==str(t)[::-1]) == (A==R(B,h) and M==R(M,m))
    return out,flags

counts={}
for A,B,M,r in product(range(1,10),range(10),range(1,100),range(1,4)):
    m=2
    if M%10==0 and M<10: continue
    _,f=check((A,B,1,M,m,r)); counts[f]=counts.get(f,0)+1
rng=Random(196)
for _ in range(10000):
    h=rng.randrange(1,12); m=rng.randrange(1,20); r=rng.randrange(1,14)
    A=rng.randrange(10**(h-1),10**h); B=rng.randrange(10**h)
    M=rng.randrange(1,10**m)
    if not (M%10 or M//10**(m-1)): continue
    _,f=check((A,B,h,M,m,r)); counts[f]=counts.get(f,0)+1
print('carry-regime counts',sorted(counts.items()),'total',sum(counts.values()))
transitions=0; longest=0
for p in range(4,81):
    Q=10**p; K=Q//10
    for a in range(6,10):
        A=a*K-1; B=a*K
        n=A*Q**2+(Q-1-B)*Q+B
        for _ in range(3): n+=int(str(n)[::-1])
        d=2*a-10; h=2; r=p-3; m=p+3
        cap=11*d
        M=(n-cap)//10**(h+r)%10**m
        state=(cap,cap,h,M,m,r)
        assert encode(*state)==n
        t=0
        while state[-1]:
            state,f=check(state); t+=1
            assert state[0]==state[1]
        transitions+=t; longest=max(longest,t)
print('orientation families',77*4,'isolated transitions',transitions,'longest to contact',longest)

def contact(A,B,h,M,m):
    H=10**h; J=10**m
    P=A+R(B,h); S=B+R(A,h); T=M+R(M,m)
    l=S//H; C=T+l; c=C//J; Z=C%J
    U=P+c; g=U//H; V=S%H
    if g: return U,V+H*(Z%10),h+1,Z//10,m-1,(l,c,g)
    return U,V,h,Z,m,(l,c,g)

contacts=0; equal_growth=0; equal_flat_birth=0; births=0
for _ in range(20000):
    h=rng.randrange(1,7); m=rng.randrange(2,14)
    A=rng.randrange(10**(h-1),10**h); B=A if _%2==0 else rng.randrange(10**h)
    M=rng.randrange(1,10**m)
    if not (M%10 or M//10**(m-1)): continue
    n=encode(A,B,h,M,m,0)
    U,V,H,Z,L,(l,c,g)=contact(A,B,h,M,m)
    assert n+int(str(n)[::-1])==U*10**(H+L)+Z*10**H+V
    birth=(L>=2 and Z%10==0 and Z//10**(L-1)==0)
    if A==B and g:
        assert U!=V; equal_growth+=1
    if A==B and not g and U==V:
        assert not birth; equal_flat_birth+=1
    if not g and m>=2:
        s=M%10+M//10**(m-1)
        digits=list(map(int,str(M).zfill(m)[::-1])); k=l
        for i in range(m-1): k=(digits[i]+digits[m-1-i]+k)//10
        assert birth == (s+l==10 and s+k==10)
    births+=birth; contacts+=1
print('contact controls',contacts,'equal-cap growth obstructions',equal_growth,'equal-cap flat no-birth controls',equal_flat_birth,'births',births)
for r in range(1,1001):
    M=int('1'*r+'5'+'8'*r); m=2*r+1
    n=encode(19,20,2,M,m,0)
    out=encode(22,11,2,1,1,r)
    assert n+int(str(n)[::-1])==out
    assert str(n)!=str(n)[::-1] and str(out)!=str(out)[::-1]
print('arbitrary-stock birth controls',1000)
