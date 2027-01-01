"""Adaptive affine decimal RLE. Paper rules in sibling checkpoint.
No finite search output is a proof of decimal Lychrel existence.
All runs are MSD-first tuples (digit, slope, intercept), length a*k+b.
"""
from random import Random

def positive_bound(a,b):
    if a==0:
        assert b>0
        return 0
    assert a>0
    return max(0,-((b-1)//a))

def step(runs,K=0):
    assert runs and runs[0][0]>0
    assert all(0<=d<=9 for d,a,b in runs)
    assert all(runs[i][0]!=runs[i+1][0] for i in range(len(runs)-1))
    for _,a,b in runs: K=max(K,positive_bound(a,b))
    left=list(reversed(runs)); right=runs
    i=j=0; _,a,b=left[0]; _,x,y=right[0]
    carry=0; out=[]
    def emit(d,a,b):
        nonlocal K
        if (a,b)==(0,0): return
        K=max(K,positive_bound(a,b))
        if out and out[-1][0]==d:
            z,u,v=out.pop(); out.append((z,u+a,v+b))
        else: out.append((d,a,b))
    while i<len(left) and j<len(right):
        u,v=min((a,b),(x,y)); K=max(K,positive_bound(u,v))
        s=left[i][0]+right[j][0]
        c=(s+carry)//10
        if c==carry:
            emit(s-9*c,u,v)
        else:
            emit(s+carry-10*c,0,1)
            emit(s-9*c,u,v-1)
        carry=c
        a,b=a-u,b-v; x,y=x-u,y-v
        if (a,b)==(0,0):
            i+=1
            if i<len(left): _,a,b=left[i]
        else: K=max(K,positive_bound(a,b))
        if (x,y)==(0,0):
            j+=1
            if j<len(right): _,x,y=right[j]
        else: K=max(K,positive_bound(x,y))
    assert i==len(left) and j==len(right)
    if carry: emit(carry,0,1)
    out=out[::-1]
    assert out[0][0]>0
    return out,K,carry

def realize(runs,k):
    return ''.join(str(d)*(a*k+b) for d,a,b in runs)

def ispal(runs):
    return runs==runs[::-1]

def return_shift(old,new):
    if len(old)!=len(new):return None
    h=None
    for (d,a,b),(e,x,y) in zip(old,new):
        if (d,a)!=(e,x):return None
        if a==0:
            if b!=y:return None
        else:
            if (y-b)%a:return None
            z=(y-b)//a
            if h is not None and z!=h:return None
            h=z
    return h

def check_cycle(root,period):
    """Conditional all-time shift-return checker; no accepted input supplied."""
    K=0; curr=root; growth=[]
    for t in range(period):
        for _,a,b in curr: K=max(K,positive_bound(a,b))
        if [d for d,a,b in curr]==[d for d,a,b in curr[::-1]]:
            unequal=[(a-x,b-y) for (_,a,b),(_,x,y) in zip(curr,curr[::-1]) if (a,b)!=(x,y)]
            if not unequal:return None
            aa,bb=unequal[0]
            if aa and (-bb)%aa==0:K=max(K,1+(-bb)//aa)
        curr,K,g=step(curr,K);growth.append(g)
    h=return_shift(root,curr)
    if h is None or h<=0:return None
    assert sum(a for d,a,b in root)*h==sum(growth)
    return K,h,''.join(map(str,growth))

def selftest():
    rng=Random(196)
    count=0
    for _ in range(1200):
        runs=[]
        for j in range(rng.randrange(1,18)):
            d=rng.choice([x for x in range(10) if (not runs and x!=0) or (runs and x!=runs[-1][0])])
            a=rng.randrange(0,5);b=rng.randrange(-7,12) if a else rng.randrange(1,12)
            runs.append((d,a,b))
        out,K,g=step(runs)
        for k in [K,K+1,K+7]:
            s=realize(runs,k);t=realize(out,k)
            assert str(int(s)+int(s[::-1]))==t,(runs,K,k,s,t)
            assert len(t)==len(s)+g
            count+=1
    return count

def explore(trials=500,clocks=150):
    rng=Random(966);steps=0;repeated=0;valid=0;best=0
    for z in range(trials):
        root=[]
        for j in range(rng.randrange(2,14)):
            d=rng.choice([x for x in range(10) if (not root and x!=0) or (root and x!=root[-1][0])])
            a=rng.choice([0,0,0,1,1,2]);b=rng.randrange(1,8)
            root.append((d,a,b))
        if not any(a for d,a,b in root):continue
        curr=root; K=0;seen={}
        for t in range(clocks):
            if ispal(curr) or len(curr)>180:break
            key=tuple((d,a) for d,a,b in curr)
            old=seen.get(key)
            if old:
                repeated+=1
                ot,oruns=old
                h=return_shift(oruns,curr)
                if h is not None and h>0:
                    result=check_cycle(oruns,t-ot)
                    if result:
                        print('CERTIFICATE',oruns,t-ot,result);return
            seen[key]=(t,curr)
            curr,K,g=step(curr,K);steps+=1;best=max(best,t+1)
        valid+=1
    print('explore',dict(trials=valid,steps=steps,skeleton_repeats=repeated,max_clocks=best))

def canonical(runs):
    out=[]
    for d,a,b in runs:
        if out and out[-1][0]==d:
            _,x,y=out.pop();out.append((d,a+x,b+y))
        else:out.append((d,a,b))
    return out

def mask(runs):
    b=[d for d,a,b in runs for _ in range(a)]
    return tuple(i for i in range(len(b)//2) if b[i]+b[-1-i]==9)

def targeted(trials=2000,clocks=300):
    rng=Random(9661);steps=0;total=0;best=(-1,);repeat=0
    for z in range(trials):
        m=rng.randrange(2,6);u=rng.choice(list(range(10)));v=9-u
        l=[u];r=[u]
        if u==0:l[0]=r[0]=9;v=0
        for i in range(1,m-1):
            if i%2:l.append(rng.choice([0,9]));r.append(9-l[-1])
            else:l.append(v if (i//2)%2 else u);r.append(l[-1])
        l.append(v if m%2 else 9-v);r.append(l[-1])
        if m==2:l[-1]=0;r[-1]=9
        digits=l+r[::-1]
        a=[rng.randrange(1,4) for _ in range(m)];a=a+a[::-1]
        root=[]
        for i,(d,s) in enumerate(zip(digits,a)):
            if i and rng.random()<.6:
                root += [(rng.randrange(10),0,1) for _ in range(rng.randrange(1,5))]
            root.append((d,s,rng.randrange(0,7)))
        root=canonical(root);curr=root;K=1;seen={};prev=set(mask(curr));total+=1
        if not prev:continue
        for t in range(clocks):
            if ispal(curr) or len(curr)>250:break
            key=tuple((d,a) for d,a,b in curr)
            if key in seen:
                repeat+=1;ot,oruns=seen[key];h=return_shift(oruns,curr)
                if h is not None and h>0:
                    result=check_cycle(oruns,t-ot)
                    if result: print('CERT',oruns,t-ot,result);return
            seen[key]=(t,curr)
            curr,K,g=step(curr,K);steps+=1
            new=set(mask(curr));assert new<=prev,(root,curr,prev,new)
            if not new:break
            prev=new
            if t+1>best[0]:best=(t+1,root,K,len(curr),len(new))
    print('targeted',dict(trials=total,steps=steps,repeats=repeat,best=best))

def long_diagnostic():
    r=[(9,1,2),(0,5,9),(9,4,4)];K=0;prev=mask(r)
    for t in range(1,2001):
        r,K,g=step(r,K);m=mask(r)
        assert set(m)<=set(prev)
        if m!=prev or t in (10,50,100,200,400,800,1600,2000):
            print(t,K,len(r),m,[x for x in r if x[1]])
        if not m:break
        prev=m
    # At t=2000, K=1014, 4771 runs, neutral slope mask (1,2,3).
    # The slope-1 run with intercept -1013 forces this chart's k>=1014.
    # No conclusion about a fixed finite k at all times follows.

if __name__=='__main__':
    print('literal one-step checks',selftest())
    explore()
    targeted()
    long_diagnostic()
