"""Exact finite consistency tests, not an existence certificate."""
from random import Random

def sym(a):
    return [x+y for x,y in zip(a,a[::-1])]

def actual_step(d):
    c=[0]; u=[]
    for q in sym(d):
        h,r=divmod(q+c[-1],10); c.append(h); u.append(r)
    g=c[-1]
    return u+([1] if g else []), c, g

def bg_step(b,w):
    p=len(b); q=[b[i]+b[(w-1-i)%p] for i in range(p)]
    for start in [0,1]:
        L=[start]; U=[]
        for a in q:
            h,r=divmod(a+L[-1],10); L.append(h); U.append(r)
        if L[-1]==start:
            return U,L[:-1]
    raise AssertionError('no periodic carry')

def mult(Q,g):
    if not g: return [2*x for x in Q]
    return [x+y for x,y in zip(Q+[0],[0]+Q)]

rng=Random(196966964)
checks=windows=0
for trial in range(120):
    w=rng.randrange(2,65)
    d=[rng.randrange(10) for _ in range(w-1)]+[rng.randrange(1,10)]
    b=[rng.randrange(10) for _ in range(rng.randrange(2,10))]
    hist=[]; grow_run=0
    for t in range(150):
        w=len(d); p=len(b)
        U,L=bg_step(b,w)
        nxt,c,g=actual_step(d)
        assert int(''.join(map(str,nxt[::-1])))==int(''.join(map(str,d[::-1])))+int(''.join(map(str,d)))
        grow_run=grow_run+1 if g else 0
        assert grow_run<=3
        delta=[v-b[i%p] for i,v in enumerate(d)]
        Q=sym(delta)
        e=[v-L[i%p] for i,v in enumerate(c)]
        E=[e[i]-10*e[i+1] for i in range(w)]+([1-U[w%p]] if g else [])
        pred=[x+y for x,y in zip(Q+([0] if g else []),E)]
        newdelta=[v-U[i%p] for i,v in enumerate(nxt)]
        assert pred==newdelta
        K=sym(E)
        newQ=sym(newdelta)
        assert [x+y for x,y in zip(mult(Q,g),K)]==newQ
        hist.append((w,g,K))
        f=0
        for s in range(len(hist)-1,-1,-1):
            f+=1-hist[s][1]
            if f==6: break
        if f==6:
            assert len(hist)-s<=24
            R=[0]*hist[s][0]
            for _,gg,KK in hist[s:]:
                R=[(x+y)%64 for x,y in zip(mult(R,gg),KK)]
            assert [(x+32)%64-32 for x in R]==newQ
            windows+=1
        d,b=nxt,U
        checks+=1
print(f'Exact decimal/background step checks: {checks}; six-F reconstruction windows: {windows}. No existence conclusion.')
