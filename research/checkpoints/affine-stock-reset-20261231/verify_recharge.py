#!/usr/bin/env python3
"""Independent exact affine run arithmetic; not a Lean kernel certificate."""
from itertools import groupby
from random import Random

P0=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
W0=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
A139=[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4]
M139=[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4]
S139=[2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11]

def const(n,d=2): return (n,)+(0,)*d
def add(a,b): return tuple(x+y for x,y in zip(a,b,strict=True))
def sub(a,b): return tuple(x-y for x,y in zip(a,b,strict=True))
def pos(a): return a[0]>0 and all(x>=0 for x in a[1:])
def zero(a): return not any(a)
def order(a,b):
    x=sub(a,b)
    if zero(x): return 0
    if pos(x): return 1
    if pos(tuple(-v for v in x)): return -1
    raise ValueError(('nonuniform ordering',a,b))
def push(w,v,a):
    if zero(a): return
    if not pos(a): raise ValueError(('nonuniform positive run',v,a))
    if w and w[-1][0]==v: w[-1]=(v,add(w[-1][1],a))
    else: w.append((v,a))
def normal(runs):
    w=[]
    for v,a in runs: push(w,v,a)
    return tuple(w)
def literal(vals,d=2):
    return tuple((v,const(len(list(g)),d)) for v,g in groupby(vals))
def reflect(half,center=None):
    d=len(half[0][1])-1
    return normal(tuple(half)+(() if center is None else ((center,const(1,d)),))+tuple(reversed(half)))
def entry(u=0,v=0):
    return reflect(literal(P0)+((9,(u+9,1,0)),)+literal(W0)+((18,const(1)),)+literal(W0[::-1])+((9,(v+9,0,1)),)+literal([18-x for x in W0])+((0,const(1)),))
def exit139(u=0,v=0):
    return reflect(literal(A139)+((18,(u+30,1,0)),)+literal(M139)+((0,(v+32,0,1)),)+literal(S139),2)
def admissible(q):
    assert q and q==q[::-1] and q[0][0]>0
    assert all(0<=v<=18 and pos(a) for v,a in q)
    v,a=q[len(q)//2]
    assert v%2==0 or all(x%2==0 for x in a)
def digits(q):
    d=len(q[0][1])-1; one=const(1,d); out=[]; carry=0
    for v,n in q:
        assert 0<=v<=18 and pos(n)
        s=v+carry; push(out,s%10,one); carry=s//10
        rem=sub(n,one)
        if not zero(rem):
            if not pos(rem): raise ValueError(('nonuniform singleton',v,n))
            s=v+carry; push(out,s%10,rem); carry=s//10
    if carry: push(out,carry,one)
    assert out[-1][0]>0
    return tuple(out)
def fold(ds):
    i=0;j=len(ds)-1; a=ds[i][1];b=ds[j][1];out=[]
    while i<len(ds) and j>=0:
        cmp=order(a,b); n=a if cmp<=0 else b
        push(out,ds[i][0]+ds[j][0],n)
        a=sub(a,n);b=sub(b,n)
        if zero(a):
            i+=1
            if i<len(ds): a=ds[i][1]
        if zero(b):
            j-=1
            if j>=0: b=ds[j][1]
    assert i==len(ds) and j==-1 and out==out[::-1]
    return tuple(out)
def safe(d):
    return any(v!=w or pos(sub(a,b)) or pos(sub(b,a))
               for (v,a),(w,b) in zip(d,reversed(d)))
def evalword(w,params):
    return [v for v,a in w for _ in range(a[0]+sum(x*y for x,y in zip(a[1:],params,strict=True)))]
def check(q,expected,T):
    assert isinstance(T,int) and T>0
    admissible(q); admissible(expected)
    for t in range(T):
        d=digits(q)
        if not safe(d): raise ValueError(('uniform safety not proved',t))
        q=fold(d)
    assert q==expected
    return q
def substitute(w,params):
    assert params and all(all(x>=0 for x in row) for row in params)
    def subst(a):
        result=const(a[0],len(params[0])-1)
        for coef,p in zip(a[1:],params,strict=True):
            result=add(result,tuple(coef*x for x in p))
        return result
    return normal((v,subst(a)) for v,a in w)
def check_macro(q,target,param_map,T):
    return check(q,substitute(target,param_map),T)
def signature(q): return tuple(v for v,n in q)
def moving_signature(q): return tuple((v,n[1:]) for v,n in q)
def self_test():
    r=Random(196)
    for _ in range(10000):
        n=r.randrange(1,10**r.randrange(1,60))
        ds=list(map(int,str(n)[::-1]))
        q=[a+b for a,b in zip(ds,reversed(ds))]
        d=digits(literal(q,0)); actual=n+int(str(n)[::-1])
        ds2=list(map(int,str(actual)[::-1]))
        assert evalword(d,())==ds2
        assert evalword(fold(d),())==[a+b for a,b in zip(ds2,reversed(ds2))]
        assert safe(d)==(str(actual)!=str(actual)[::-1])
    print('PASS 10000 ordinary integer crosschecks')
def targeted():
    check(entry(),exit139(),139)
    print('EXACT 139-STAGE affine identity, domain shift 0')
    target=signature(entry())
    for reserve in (1,16,64,256,1024):
        q=exit139(reserve,reserve); seen=set(); hits=0; edges=0
        reason='horizon'
        for t in range(1500):
            hits+=signature(q)==target
            s=moving_signature(q)
            if s in seen: print('repeated signature (NOT certificate)',reserve,t)
            seen.add(s)
            try:
                d=digits(q)
                if not safe(d): reason='safety unknown';break
                q=fold(d);edges+=1
            except ValueError as e:
                reason=str(e);break
            if len(q)>2500:reason='rank cap';break
        print('EXIT CONTINUATION',reserve,'edges',edges,'rank',len(q),'f4 shape hits',hits,'stop',reason)
if __name__=='__main__':
    self_test()
    targeted()
