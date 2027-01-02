# Exact adaptive periodic-stock pumping, no prescribed F/G calendar.
def insert(q,i,w,k): return q[:i]+w*k+q[i:]
def normalize(q,c,i,w):
    p=len(w); assert p and 1<=i<=len(q)
    while i>1 and q[i-1]==w[-1]:
        i-=1; w=w[-1:]+w[:-1]
    n=0
    while q[i+n*p:i+(n+1)*p]==w: n+=1
    q=q[:i]+w*2+q[i+n*p:]
    return (q,c,i+p,w),n-2
def arithmetic(q,c):
    low=[0]; ld=[]
    for a in q:
        z,d=divmod(a+low[-1],10);low.append(z);ld.append(d)
    h=low[-1]; mid=[]
    if c is not None:
        h,d=divmod(2*c+h,10);mid=[d]
    high=[h]; hd=[]
    for a in reversed(q):
        h,d=divmod(a+h,10);high.append(h);hd.append(d)
    high=high[::-1];hd=hd[::-1]
    digits=ld+mid+hd[::-1]+([1] if h else [])
    assert digits[-1]!=0
    m=len(digits)//2
    out=tuple(digits[j]+digits[-1-j] for j in range(m))
    center=digits[m] if len(digits)%2 else None
    return out,center,tuple(low),tuple(high),tuple(ld),tuple(hd),h,tuple(digits)
def pump_step(state):
    q,c,i,w=state; p=len(w)
    assert q[i-p:i]==q[i:i+p]==w
    out,c1,L,H,ld,hd,g,digits=arithmetic(q,c)
    l=[L[i]]; u=[]
    for a in w:
        b,d=divmod(a+l[-1],10);l.append(b);u.append(d)
    h=[H[i]];v=[]
    for a in w[::-1]:
        b,d=divmod(a+h[-1],10);h.append(b);v.append(d)
    v=v[::-1]
    if l[-1]!=L[i] or h[-1]!=H[i]:return None
    if g and v[-1]!=hd[i-1]:return None
    w1=tuple(a+b for a,b in zip(u,([v[-1]]+v[:-1]) if g else v))
    assert 1<=i<=len(out)
    nxt,delta=normalize(out,c1,i,w1)
    return nxt,delta,digits!=digits[::-1],g
def canonical(q,c):
    a=[min(x,9) for x in q]; b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+([] if c is None else [c])+b[::-1])))
def fold(n):
    s=str(n);m=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(m)),int(s[m]) if len(s)%2 else None
def verify():
    from random import Random
    from collections import Counter
    rng=Random(20270102); counts=Counter(); checks=0
    for k in range(10000):
        p=rng.randrange(1,12);w=tuple(rng.randrange(19) for _ in range(p))
        if k%20==0:w=(9,)*p
        a=(rng.randrange(1,19),)+tuple(rng.randrange(19) for _ in range(rng.randrange(0,12)))
        b=tuple(rng.randrange(19) for _ in range(rng.randrange(0,12)))
        c=rng.choice([None,*range(10)])
        state,_=normalize(a+w*2+b,c,len(a),w)
        step=pump_step(state)
        if step is None:counts['rejected']+=1;continue
        nxt,delta,safe,g=step; q,c,i,w=state; q1,c1,i1,w1=nxt
        counts['F' if not g else 'G']+=1;counts['delta'+str(delta)]+=1
        for extra in (2,3,5):
            n=canonical(insert(q,i,w,extra),c); z=n+int(str(n)[::-1]); assert fold(z)==(insert(q1,i1,w1,extra+delta),c1)
            assert (str(z)!=str(z)[::-1])==safe or not safe
            assert len(str(z))-len(str(n))==g
            checks+=1
    print('exact integer checks',checks,dict(counts))
def example():
    state=((18,5,10,0,18,5,10,9,18,5,10,9,18,5,18,9),8,8,(18,5,10,9))
    start=state; debt=0; trace=[]
    for t in range(9):
        state,d,s,g=pump_step(state); debt+=d; assert s
        trace.append((state,d,s,g,debt))
    print('9-clock example:',[(x[1],x[3],x[0][1],x[0][3]) for x in trace])
    print('net gain',debt,'final state',state)
    for k in (0,1,2,7,20):
        q,c,i,w=start;n=canonical(insert(q,i,w,k),c)
        for st,d,s,g,D in trace:
            z=n+int(str(n)[::-1]);assert str(z)!=str(z)[::-1] and len(str(z))-len(str(n))==g
            q,c,i,w=st; assert fold(z)==(insert(q,i,w,k+D),c);n=z
    print('PASS 45 actual integer clocks across five reserves')
if __name__=='__main__':verify();example()
