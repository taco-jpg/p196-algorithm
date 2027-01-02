"""Regression audit of the unrestricted alternating-low stock-birth proof."""
import random
from collections import Counter

def step(n):
    return n + int(str(n)[::-1])

def folded(n):
    d = list(map(int, str(n)))
    m = len(d)//2
    return [d[i]+d[-1-i] for i in range(m)], d[m] if len(d)%2 else None

def realize(q, c, rng):
    l = [rng.randint(max(1 if i==0 else 0,x-9), min(9,x)) for i,x in enumerate(q)]
    h = [x-y for x,y in zip(q,l)]
    return int(''.join(map(str,l+[c]+h[::-1])))

def stock(n):
    d = str(n)
    l = (len(d)-1)//2
    h = len(d)//2
    while l>=0 and d[l]==d[h]=='9':
        l-=1; h+=1
    return h-l-1 if len(d)%2 and h-l>1 else max(0,h-l-1)

def main():
    rng = random.Random(19620270101)
    counts = Counter()
    caps = set()
    for A in range(2,10):
        for B in range(10,A+9):
            for C in range(B-A,9):
                a,b,p=A+9,B+9-A,C+A-B
                assert 10<=b<=17 and a+b>=28 and 0<=p<=17-b
                caps.add((A,B,C))
                for r in [1,2,3,4,5,6,7,8,15,16,31,32,99,100,199,200]:
                    if (p-r)%2: continue
                    v=[p if i%2==0 else 9-p for i in range(r)]
                    assert (9-v[-1])%2==0
                    c=(9-v[-1])//2
                    for _ in range(3):
                        n=realize([a,b]+v,c,rng)
                        x=step(n); y=step(x)
                        assert all(str(z)!=str(z)[::-1] for z in (n,x,y))
                        assert len(str(x))==len(str(n))+1
                        assert folded(x)==([A,B,C]+[9]*r,None)
                        assert stock(n)==stock(x)==0
                        if A<9:
                            assert folded(y)==([2*A+1,2*B-20,2*C+1]+[18]*r,None)
                            assert stock(y)==2*r and len(str(y))==len(str(x))
                            counts['GF']+=1
                        else:
                            assert folded(y)==([10,B-10,B+C-9,C+9]+[18]*(r-1),9)
                            assert stock(y)==2*r-1 and len(str(y))==len(str(x))+1
                            counts['GG']+=1
                        counts['r=1' if r==1 else 'r>1']+=1
                        counts['p=0' if p==0 else 'p>0']+=1
    print('caps',len(caps),'cases',counts,'physical transitions',2*(counts['GF']+counts['GG']))

if __name__=='__main__': main()
