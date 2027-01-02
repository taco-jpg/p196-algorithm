import random
from collections import Counter

def step(n): return n+int(str(n)[::-1])
def centered(s):
    i=(len(s)-1)//2;j=len(s)//2
    if s[i]!='9' or s[j]!='9': return 0
    while i and j+1<len(s) and s[i-1]==s[j+1]=='9': i-=1;j+=1
    return j-i+1

def predict(n):
    ds=list(map(int,str(n)[::-1])); w=len(ds)
    raw=[a+b for a,b in zip(ds,ds[::-1])]
    carries=[0]
    for q in raw: carries.append((q+carries[-1])//10)
    g=carries[-1]; r=centered(str(n)); h=(w-r)//2
    if r:
        v=carries[h]
        return (r-1 if g else (r if v else max(0,r-2))), ('stock',g,v)
    if w%2==0:
        h=w//2; k=0
        while k<h and raw[h-1-k]==9: k+=1
        L=2*k
        v=carries[h-k]
        return ((L-g) if L and not v else 0), ('even',g,bool(L),v)
    h=w//2
    if ds[h]==4 and carries[h]==1:
        return (1 if not g else (2 if h and raw[h+1]==9 else 0)), ('odd4',g, h>0 and raw[h+1]==9)
    return 0, ('otherodd',g)

def check(n,counts):
    e,branch=predict(n); a=centered(str(step(n)))
    assert a==e,(n,step(n),branch,a,e)
    counts[branch]+=1

if __name__=='__main__':
    counts=Counter(); rng=random.Random(196)
    for n in range(1,100001): check(n,counts)
    for h in range(1,11):
        for r in range(1,21):
            for _ in range(100):
                A=str(rng.randrange(10**(h-1),10**h));B=str(rng.randrange(10**h)).zfill(h)
                check(int(A+'9'*r+B),counts)
    for w in range(1,101): check(10**w-1,counts)
    for h in range(1,15):
        for k in range(1,15):
            for _ in range(10):
                A=str(rng.randrange(10**(h-1),10**h));B=str(rng.randrange(10**h)).zfill(h)
                U=''.join(str(rng.randrange(10)) for _ in range(k)); V=''.join(str(9-int(d)) for d in U[::-1])
                for C in ('','4'): check(int(A+U+C+V+B),counts)
    print(sum(counts.values()), sorted(counts.items()))
