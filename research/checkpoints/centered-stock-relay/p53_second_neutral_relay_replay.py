"""Exact P53 second neutral release and variable-time contact replay.
Source: Git blob 8dcf9fb5be2cb8424b939463e9b9b7a8af4762d5.
Python 3; no dependencies. No Lean/kernel claim. --scout runs the separate
finite exploratory contact continuations, not an exclusion theorem.
"""
from itertools import groupby
import sys
sys.set_int_max_str_digits(0) if hasattr(sys,"set_int_max_str_digits") else None
A=(1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2)
B=(16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17)
C=(17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1)
CUT=(60,280,406)

def norm(w):
    carry=[0]; d=[]
    for x in w:
        c,b=divmod(x+carry[-1],10);carry.append(c);d.append(b)
    return carry,d

def step(q,c):
    full=q+(() if c is None else (c,))+q[::-1]
    cs,d=norm(full);g=cs[-1]
    if g:d.append(1)
    m=len(d)//2
    y=tuple(d[i]+d[-i-1] for i in range(m))
    return y,2*d[m] if len(d)%2 else None,g,cs,d

def fold(n):
    d=tuple(map(int,str(n)));m=len(d)//2
    return tuple(d[i]+d[-i-1] for i in range(m)),2*d[m] if len(d)%2 else None

def realize(q,c):
    a=[min(9,x) for x in q];b=[x-y for x,y in zip(q,a)]
    return int("".join(map(str,a+([] if c is None else [c//2])+b[::-1])))

def expand(q,p):
    z=[]
    for i,x in enumerate(q):
        z.extend([x]*(1+(p[CUT.index(i)] if i in CUT else 0)))
    return tuple(z)

def maximal(q,i):
    a=i;b=i+1
    while a and q[a-1]==q[i]:a-=1
    while b<len(q) and q[b]==q[i]:b+=1
    return a,b

def verify():
    assert B==tuple(18-x for x in A[::-1]) and len(C)==53 and sum(C)==459
    q=A+(9,)*32+B+(18,)*14+C+(0,)*20+A+(9,)*32+B+(18,)*56;c=18
    rows=[]
    for t in range(183):
        y,c2,g,cs,d=step(q,c);W=2*len(q)+(c is not None)
        assert any(x>9 and x!=11 for x in q[:CUT[0]])
        for i in CUT:
            l,ln=cs[i:i+2];h,hn=cs[W-i],cs[W-i-1]
            assert l==ln and h==hn
            if g:assert (q[i-1]+h)%10==(q[i]+hn)%10
            assert y[i]==(q[i]+l)%10+((q[i-1]+h)%10 if g else (q[i]+hn)%10)
        if t==181:
            assert tuple(q[i] for i in CUT)==(9,9,18)
            assert tuple((cs[i],cs[W-i]) for i in CUT)==((0,0),(1,1),(1,1))
            assert g==0
        rows.append((q,c))
        q,c=y,c2
    q,c=rows[-1];rr=[maximal(q,i) for i in CUT]
    assert c is None and tuple(q[i] for i in CUT)==(18,0,18)
    assert tuple(b-a for a,b in rr)==(75,75,34)
    X=q[:rr[0][0]];Y=q[rr[0][1]:rr[1][0]];Z=q[rr[1][1]:rr[2][0]]
    assert tuple(map(len,(X,Y,Z)))==(52,150,52)
    assert tuple(sum(w)%9 for w in (X,Y,Z))==(6,0,3)
    assert Z==tuple(18-x for x in X[::-1])
    checks=0
    for p in ((0,0,0),(2,5,1),(4,0,7)):
        n=realize(expand(rows[0][0],p),18)
        for t,(q,c) in enumerate(rows):
            assert fold(n)==(expand(q,p),c)
            assert str(n)!=str(n)[::-1]
            checks+=1
            if t<182:n+=int(str(n)[::-1])
    print("PASS: 182 physical clocks, 183 safe prefixes, 549 direct integer rows; (9,9,18)->(18,0,18)")
    return X,Y,Z

def local(q,l,h,p,g):
    L=[l];H=[0]*len(q)+[h]
    for x in q:L.append((x+L[-1])//10)
    for i in range(len(q)-1,-1,-1):H[i]=(q[i]+H[i+1])//10
    a=[(x+L[i])%10 for i,x in enumerate(q)]
    b=[(x+H[i+1])%10 for i,x in enumerate(q)]
    return tuple(a[i]+((p if i==0 else b[i-1]) if g else b[i]) for i in range(len(q)))

def wallstep(w,left,right,g):
    q=(left,)*3+w+(right,)*3
    y=local(q,left//10,right//10,9*(left//10),g)
    a=next(i for i,x in enumerate(y) if x!=left)
    b=len(y)-next(i for i,x in enumerate(y[::-1]) if x!=right)
    return y[a:b],3-a,b-(3+len(w))

def first_arrivals():
    w=C;L=R=G=0
    wanted=(24,48,96,192,384,768,1536)
    for t in range(1,max(wanted)+1):
        g=int((t-1)%4==3)
        w,a,b=wallstep(w,18,0,g)
        assert a in ((0,) if g else (0,1))
        assert b in ((1,) if g else (0,1))
        L+=a;R+=b-g;G+=g
        assert len(w)==53+L+R+G and sum(w)%9==0
        if t not in wanted:continue
        H0=G+L+2;Z0=G+R+2
        q=A+(9,)*12+B+(18,)*H0+C+(0,)*Z0+A+(9,)*10+B+(18,)*(20+G//2);c=18
        for j in range(t):
            q,c,g,cs,d=step(q,c)
            assert g==int(j%4==3) and d!=d[::-1]
        assert q==A+(9,)*(12+G)+B+(18,)*2+w+(0,)*2+A+(9,)*(10+G)+B+(18,)*20 and c==18
        print("synchronized arrival",t,H0,Z0,len(w))

def headstep(X):
    q=X+(18,)*4
    y,c2,g,cs,d=step(q,None)
    i=len(y)
    while i and y[i-1]==18:i-=1
    return y[:i],g

def maxrun(w,x):
    return max((len(list(r)) for a,r in groupby(w) if a==x),default=0)

def middle_scout(X,Y,Z):
    # Select variable-time arrival, not a bounded grid of v,w.
    # The other high stocks can be made large enough to isolate the contact.
    x,y,z=X,Y,Z;loss=0;last=0;reports=[]
    for t in range(1,701):
        x,g=headstep(x)
        y,a,b=wallstep(y,18,0,g)
        z,e,f=wallstep(z,0,18,g)
        loss+=b+e
        assert z==tuple(18-v for v in x[::-1])
        if loss+2<75 or t-last<24:continue
        last=t;xx=x;w=y+(0,)*2+z;best=0
        for j in range(601):
            best=max(best,maxrun(w,9))
            xx,g=headstep(xx)
            w,a,b=wallstep(w,18,18,g)
        reports.append((t,loss+2,best))
    print("middle variable-time contacts (time, original zero length, largest nine run):",reports)

def capstep(q,c,g):
    # Normalize a local symmetric tail in a zero shield. Add a zero on the
    # high side only to reproduce the global growth alignment; not a new
    # decimal operation. True center retained.
    p=(0,)*3+q;full=p+(() if c is None else (c,))+p[::-1]
    cs,d=norm(full);assert cs[-1]==0
    if g:d.append(0)
    m=len(d)//2;y=tuple(d[i]+d[-i-1] for i in range(m))
    c2=2*d[m] if len(d)%2 else None
    i=0
    while i<len(y) and y[i]==0:i+=1
    return y[i:],c2

def center_scout(X):
    x=X;head=[]
    for t in range(1800):
        y,g=headstep(x);head.append((x,g));x=y
    for K in (34,40,50,64,80,100,120,160,200):
        G=0
        for t,(x,g) in enumerate(head):
            if G==2*K:break
            G+=g
        q=tuple(18-v for v in x[::-1]);c=None;mx={0:0,9:0,18:0}
        for x,g in head[t:t+500]:
            if q and q[-1] in mx:
                v=q[-1];a=len(q)-1
                while a and q[a-1]==v:a-=1
                mx[v]=max(mx[v],len(q)-a)
            q,c=capstep(q,c,g)
        print("center contact K, time, max terminal runs",K,t,mx)

if __name__=="__main__":
    X,Y,Z=verify();first_arrivals()
    if "--scout" in sys.argv:
        middle_scout(X,Y,Z);center_scout(X)
