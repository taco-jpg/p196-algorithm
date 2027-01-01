"""Differential check against ordinary decimal reversal, including both ends."""
from random import Random
from itertools import product

def decisive(seq):
    return next(int(q>=10) for q in seq if q!=9)

def emit(qs,c):
    d=[]
    for q in qs:
        c,r=divmod(q+c,10);d.append(r)
    return d,c

def center(cap,b,c,g,k):
    p=len(b);m=len(cap)+k+p+1
    q=tuple(cap[i] if i<len(cap) else b[i%p] for i in range(m))
    l,a=emit(q[::-1],decisive(b[i%p] for i in range(m,m+p)));l=l[::-1]
    if c>=0: a,d=divmod(2*c+a,10)
    r,_=emit(q,a)
    if not g:return tuple(l[i]+r[i] for i in range(k)),d if c>=0 else -1
    if c<0:return tuple(l[i]+r[i+1] for i in range(k)),r[0]
    return (d+r[0],)+tuple(l[i-1]+r[i] for i in range(1,k)),-1

def exterior(cap,b,k):
    p=len(b);m=len(cap)+k+p+1
    q=tuple(cap[i] if i<len(cap) else b[i%p] for i in range(m))
    l,_=emit(q,0)
    r,g=emit(q[::-1],decisive(b[i%p] for i in range(m,m+p)));r=r[::-1]
    return tuple(l[i]+(r[i-1] if i else 1) if g else l[i]+r[i] for i in range(k)),g

def raw(n):
    s=str(n);m=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(m)),int(s[m]) if len(s)%2 else -1

def realize(q,c):
    l=[min(9,x) for x in q];r=[x-y for x,y in zip(q,l)]
    return int(''.join(map(str,l+([] if c<0 else [c])+r[::-1])))

def main():
    rng=Random(196);counts=[0,0,0,0]
    for _ in range(10000):
        p=rng.randrange(2,10);b=tuple(rng.randrange(19) for _ in range(p))
        if all(v==9 for v in b):continue
        h=(rng.randrange(1,19),)+tuple(rng.randrange(19) for _ in range(rng.randrange(6)))
        t=tuple(rng.randrange(19) for _ in range(rng.randrange(7)))
        c=rng.randrange(-1,10);m=len(h)+len(t)+8*p+rng.randrange(p)
        q=tuple(h[i] if i<len(h) else t[m-1-i] if m-1-i<len(t) else b[i%p] for i in range(m))
        n=realize(q,c);assert raw(n)==(q,c)
        z=n+int(str(n)[::-1]);out,cc=raw(z);g=len(str(z))-len(str(n));assert g in (0,1)
        k=len(h)+2*p
        assert exterior(h,b,k)==(out[:k],g)
        k=len(t)+2*p;B=tuple(b[(m-1-j)%p] for j in range(p))
        assert center(t,B,c,g,k)==(out[-k:][::-1],cc)
        counts[2*(c>=0)+g]+=1
    print('ordinary decimal differential tests by (parity,g):',counts, 'total',sum(counts))
    E={}
    for x in range(19):
        for c,d,e in product(range(2),repeat=3):
            b=(x+c)//10;y=(x+1)%10+2+b
            if y+d>=10:continue
            z=2*y+d
            if z+e>=10:continue
            xp=2*z+e
            E.setdefault(x,set()).add(xp)
    assert E=={0:{12,13,14,15},1:{16,17,18},9:set(range(8,16)),10:{16,17,18}},E
    print('head 12 GFF macro relation verified:',E)
if __name__=='__main__':main()
