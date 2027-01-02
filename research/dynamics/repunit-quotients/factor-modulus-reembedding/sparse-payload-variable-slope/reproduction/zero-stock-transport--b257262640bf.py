"""Exact Python check of paper-level central zero stock transport; no all-time existence claim."""
import random

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def revh(n,h): return int(str(n).zfill(h)[::-1])
def stock(n):
    d=str(n); w=len(d); h=(w-1)//2
    while h>=0 and d[h]==d[w-1-h]=='0': h-=1
    return max(0,w-2*(h+1))

def transport(n):
    w=len(str(n)); s=stock(n); assert s>=1
    h=(w-s)//2; H=10**h
    A,B=divmod(n,10**(h+s)); assert A>=H//10 and B<H
    assert A%10!=0 or B>=H//10
    S=A+revh(B,h); D=B+revh(A,h)
    g=int(S>=H); u=int(D>=H)
    y=step(n); assert y==S*10**(h+s)+D
    assert len(str(y))==w+g
    expected=max(0,s-1 if g else s-2*u)
    assert stock(y)==expected,(n,s,h,S,D,g,u,y,stock(y),expected)
    return y,g,u

def main():
    cases=0; modes=set()
    # Exhaust every minimal two-cap state through h=2, all s=1..5.
    for h in (1,2):
      H=10**h
      for A in range(H//10,H):
       for B in range(H):
        if A%10==0 and B<H//10: continue
        for s in range(1,6):
         n=A*10**(h+s)+B
         y,g,u=transport(n); modes.add((g,u)); cases+=1
    print('exhaustive cap checks',cases,'modes',sorted(modes))
    rng=random.Random(20270101); positive=0; clocks=0
    for m in range(7,82,2):
     for _ in range(30):
      a=rng.randrange(4,(m+1)//2+1); mid=(m+4)//2
      indices=[a]
      for i in range(a+3,mid):
       if i-indices[-1]>=3 and m+4-2*i>=3 and rng.random()<.5: indices.append(i)
      B=[0]*(m+5)
      for j in indices:
       B[j]=-rng.randrange(1,10) if j==a else rng.choice([-1,1])*rng.randrange(1,10)
       B[m+4-j]=-B[j]
      L=4*m+8; F=(10**m-1)*(10**(m+1)-1)*(10**(m+2)-1)
      n=10**L-1+F*sum(v*10**i for i,v in enumerate(B))
      assert len(str(n))==L+1 and stock(n)==2*a-7
      assert sum(map(int,str(n)))==9*(2*m+2+a)
      assert str(n)[0]=='1' and str(n)[-1]=='9'
      y=step(n); assert len(str(y))==L+2 and str(y)[0]=='1' and str(y)[-1]=='0'
      positive+=1
      initial=stock(n); growth=0
      while stock(n)>0:
       n,g,u=transport(n); growth+=g; clocks+=1
       assert growth<=initial
    print('positive sparse targets',positive,'transport clocks',clocks)
    # Exhaust literal high-rank source multiples in small widths.
    high=0
    for w in range(1,7):
     for e in range(w//2+1,w+1):
      D=10**e-1
      for a in range((10**(w-1)+D-1)//D,(10**w-1)//D+1):
       assert stock(step(a*D))==0; high+=1
    print('high-rank predecessor checks',high)
if __name__=='__main__': main()
