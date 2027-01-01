"""Constructive balanced growth-image lift, exact affine extension and regression.
Python only, not a Lean certificate. Low digit first."""
def step(q):
    d=[];c=0
    for x in q:
        c,y=divmod(x+c,10);d.append(y)
    if c:d.append(c)
    assert d[-1]
    return [a+b for a,b in zip(d,d[::-1])],d

def fold(a,e):return [sum(a[j::e]) for j in range(e)]
def growth_image(r):return [r[0]]+[x+y for x,y in zip(r,r[1:])]+[r[-1]]
def inverse_growth(p):
    if len(p)%4!=1 or len(p)<9 or not 1<=p[0]<=9:return None
    r=[p[0]]
    for x in p[1:-1]:r.append(x-r[-1])
    if r[-1]!=p[-1] or r!=r[::-1] or any(not 0<=x<=9 for x in r):return None
    if fold(r,len(r)//4)!=[18]*(len(r)//4):return None
    return r

def lift(r):
    w=len(r);e=w//4
    assert w==4*e and e>=2 and inverse_growth(growth_image(r))==r
    b=[None]*w
    for j in range(e):
        k=e-1-j
        if j>k:continue
        if j==k:
            i,h=j,j+e
            x,y=r[i],r[h];assert x+y==9
            v=int(x==9 or y==0 or (x>0 and y<9))
            b[i]=b[w-1-i]=v;b[h]=b[w-1-h]=1-v
        else:
            inds=list(range(j,w,e));forced=[i for i in inds if r[i]==9 or i==0]
            free=[i for i in inds if r[i]>0 and i not in forced]
            assert len(forced)<=2<=len(forced)+len(free)
            chosen=set(forced+free[:2-len(forced)])
            for i in inds:b[i]=b[w-1-i]=int(i in chosen)
    assert b[0]==1 and b==b[::-1] and fold(b,e)==[2]*e
    q=[x+9*y for x,y in zip(r,b)]
    assert 9 not in q and fold(q,e)==[36]*e
    d=[None]*w
    for j in range(e):
        k=e-1-j
        if j>k:continue
        inds=list(range(j,w,e))
        if j==k:
            for i in inds:
                h=w-1-i
                if i<h:d[i]=max(0,q[i]-9);d[h]=q[i]-d[i]
        else:
            slack=18-sum(max(0,q[i]-9) for i in inds)
            for i in inds:
                lo=max(0,q[i]-9);hi=min(9,q[i]);x=min(slack,hi-lo);slack-=x
                d[i]=lo+x;d[w-1-i]=q[i]-d[i]
            assert slack==0
    assert d[-1]>0 and fold(d,e)==[18]*e
    n=int(''.join(map(str,d[::-1])));m=n+int(str(n)[::-1]);p,D=step(q)
    assert m==int(''.join(map(str,D[::-1]))) and p==growth_image(r)
    assert m!=int(str(m)[::-1]);assert n%(10**e-1)==m%(10**e-1)==0
    assert (m+int(str(m)[::-1]))%(10**e-1)==0
    return n,m

def bridge_r(s):
    H=[3,2,5,0,8,4]+[2]*(s-5)+[4,8,0,5,4,9,1,5]+[7]*(s-3)
    return H+H[::-1]

def regression():
    from random import Random
    rng=Random(1115);total=0
    for e in range(2,65):
        for trial in range(30):
            a=[0]*e;b=[0]*e
            for j in range((e+1)//2):
                k=e-1-j;t=9 if j==k else rng.randrange(19)
                a[j]=rng.randrange(max(0,t-9),min(9,t)+1);b[j]=t-a[j]
                if k!=j:
                    t=18-t;a[k]=rng.randrange(max(0,t-9),min(9,t)+1);b[k]=t-a[k]
            if not a[0]:continue
            lift(a+b+b[::-1]+a[::-1]);total+=1
    for s in range(7,81):
        a=[14]+[13]*s+[4];b=[18-x for x in a];q=a+b+b[::-1]+a[::-1];e=s+3
        for t in range(1,14):
            q,d=step(q);assert d!=d[::-1]
            if t>=10:assert int(''.join(map(str,d[::-1])))%(10**e-1)==0
            if t==12:
                assert inverse_growth(q)==bridge_r(s);lift(bridge_r(s))
    print('general lift regressions',total,'bridge extensions',74)

def affine_replay():
    # Reuse the retained exact affine-run proof engine, not interpolation.
    from pathlib import Path
    from runpy import run_path
    ns=run_path(str(Path(__file__).with_name('balanced-rank-bridge.py')))
    A=ns['A'];p,q=ns['family']();p.s=7
    for t in range(1,12):
        q,g,pal,d=p.step(q);assert not pal
    assert all(x!=9 for x,n in q)
    r=[]
    for x,n in q:p.append(r,x-9*int(x>=10),n)
    H=[]
    for x,n in [(3,1),(2,1),(5,1),(0,1),(8,1),(4,1),(2,A(1,-5)),
                (4,1),(8,1),(0,1),(5,1),(4,1),(9,1),(1,1),(5,1),(7,A(1,-3))]:
        p.append(H,x,n)
    target=[]
    for x,n in H+H[::-1]:p.append(target,x,n)
    assert r==target and p.fold4(r)==[(18,A(1,3))]
    assert p.fold4(q)==[(36,A(1,3))]
    q,g,pal,d=p.step(q);assert g and not pal
    # P=(1+z)R exactly, with zero padding on opposite ends.
    l=[(0,A(0,1))]+r;h=r+[(0,A(0,1))]
    assert q==p.zip(l,h,lambda x,y:x+y)
    q,g,pal,d=p.step(q);assert not g and not pal
    # If the affine engine has raised its threshold, cover the finite gap
    # separately via exact integer normalization, not an assumed extension.
    for s in range(7,p.s):
        a=[14]+[13]*s+[4];b=[18-x for x in a];q=a+b+b[::-1]+a[::-1]
        for t in range(1,14):
            q,d=step(q);assert d!=d[::-1]
            if t==12:assert inverse_growth(q)==bridge_r(s)
            if t>=10:assert int(''.join(map(str,d[::-1])))%(10**(s+3)-1)==0
    print('affine ray threshold',p.s,'finite gap checked',max(0,p.s-7))

if __name__=='__main__':
    regression()
    affine_replay()
