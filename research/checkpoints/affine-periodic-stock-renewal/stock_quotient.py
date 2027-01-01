"""Exact affine quotient of physical folded reverse-and-add, independent stock lengths.
No Lean verification. Raw center is twice the center digit, or -1.
"""
from itertools import groupby
from random import Random
K=4

def runs(q):
    p=0;out=[]
    for a,grp in groupby(q):
        n=sum(1 for _ in grp);out.append((p,p+n,a));p+=n
    return out

def fold_digits(d):
    m=len(d)//2
    return tuple(d[i]+d[-1-i] for i in range(m)), 2*d[m] if len(d)%2 else -1

def step(q,c):
    raw=q+(() if c<0 else (c,))+q[::-1];digits=[];carry=0
    for a in raw:
        carry,z=divmod(a+carry,10);digits.append(z)
    if carry:digits.append(carry)
    a,b=fold_digits(digits)
    return a,b,carry

def bad(q,c):
    return (all(a<=9 for a in q) and c<=9) or (bool(q) and q[0]==11 and all(a in (0,11) for a in q) and c in (-1,0))

def norm(q):
    return tuple(a for lo,hi,a in runs(q) for _ in range(min(K,hi-lo)))

def expand(q,x):
    it=iter(x);out=[]
    for lo,hi,a in runs(q):
        n=hi-lo;out.extend([a]*(n+(next(it) if n==K else 0)))
    assert next(it,None) is None
    return tuple(out)

def quotient(q,c):
    """Source all runs <=K. Each length K run carries independent x>=0.
    Result: q',c', old variable -> new variable, new additive constants.
    Exact whenever x'=M*x+d is componentwise nonnegative.
    """
    z,c2,g=step(q,c);sr=runs(q);tr=runs(z)
    # Source insertion at lo+2, exactly same output index; destination contains it.
    inds=[lo+2 for lo,hi,a in sr if hi-lo==K]
    assert all(hi-lo<=K for lo,hi,a in sr)
    own=[[] for _ in tr];j=0
    for i,p in enumerate(inds):
        while tr[j][1]<=p:j+=1
        assert tr[j][0]<=p<tr[j][1];own[j].append(i)
    dest=[-1]*len(inds);delta=[];out=[]
    for (lo,hi,a),owners in zip(tr,own):
        n=hi-lo
        if owners or n>=K:
            for i in owners:dest[i]=len(delta)
            delta.append(n-K);n=K
        out.extend([a]*n)
    assert all(j>=0 for j in dest)
    return tuple(out),c2,tuple(dest),tuple(delta),g

def apply(dest,delta,x):
    y=list(delta)
    for j,a in zip(dest,x):y[j]+=a
    return tuple(y)

def realize(q,c):
    assert q and q[0]>0
    a=[min(9,v) for v in q];b=[v-u for v,u in zip(q,a)]
    return int(''.join(map(str,a+([] if c<0 else [c//2])+b[::-1])))

def check():
    rng=Random(20261231);ncheck=0;merges=0;births=0;debts=0
    for _ in range(30000):
        q=norm(tuple(v for j in range(rng.randrange(1,24)) for v in [rng.randrange(19)]*rng.randrange(1,9)))
        if q[0]==0:continue
        c=rng.choice([-1]+list(range(0,19,2)))
        q2,c2,d,e,g=quotient(q,c)
        k=len(d);x=tuple(rng.randrange(3,13) for _ in range(k));y=apply(d,e,x)
        assert all(v>=0 for v in y)
        a=expand(q,x);b=expand(q2,y)
        assert step(a,c)==(b,c2,g)
        n=realize(a,c);n2=n+int(str(n)[::-1]);s=tuple(map(int,str(n2)))
        assert fold_digits(s)==(b,c2)
        assert bad(q,c)==(str(n2)==str(n2)[::-1])
        ncheck+=1;merges+=len(d)-len(set(d));births+=len(e)-len(set(d));debts+=sum(v<0 for v in e)
    print('physical random affine edges:',ncheck,'merges:',merges,'births:',births,'negative offsets:',debts)

if __name__=='__main__':check()
