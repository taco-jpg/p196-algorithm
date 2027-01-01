from random import Random
from collections import Counter
R=Random(20261231)
def step(q,c):
    raw=q+(() if c is None else (c,))+q[::-1]
    ds=[];carry=0
    for x in raw:
        carry,d=divmod(x+carry,10);ds.append(d)
    g=carry
    if carry:ds.append(carry)
    m=len(ds)//2
    return tuple(ds[i]+ds[-1-i] for i in range(m)),2*ds[m] if len(ds)%2 else None,g

def ring_step(q,g):
    p=len(q)
    if all(x==9 for x in q):return None
    l=next(int(q[i]>9) for i in range(p-1,-1,-1) if q[i]!=9)
    h=next(int(x>9) for x in q if x!=9)
    L=[];H=[0]*p
    for x in q:l,d=divmod(x+l,10);L.append(d)
    for i in range(p-1,-1,-1):h,H[i]=divmod(q[i]+h,10)
    return tuple(L[i]+H[(i-g)%p] for i in range(p))

def interval(q,r):
    p=len(r);best=(0,0);start=0
    for i,x in enumerate(q):
        if x!=r[i%p]:
            if i-start>best[1]-best[0]:best=(start,i)
            start=i+1
    if len(q)-start>best[1]-best[0]:best=(start,len(q))
    return best

def state(q,c,r):
    a,b=interval(q,r);p=len(r)
    if b-a<2*p:return None
    return (q[:a],q[b:],c,r,(b-a)%p),b-a

def run(q,c,r,limit=180):
    seen={};maxwidth=0
    for t in range(limit+1):
        if all(x==9 for x in r):return t,'uniform',maxwidth
        s=state(q,c,r)
        if s is None:return t,'lost',maxwidth
        k,w=s;maxwidth=max(maxwidth,w)
        if k in seen:
            t0,w0,q0=seen[k]
            if w>=w0:return t,('candidate',t0,w0,w,q0,c,r),maxwidth
        else:seen[k]=(t,w,q)
        q,c,g=step(q,c);r=ring_step(r,g)
    return limit,'limit',maxwidth

def main():
    stats=Counter();best=(0,None);N=3000
    for z in range(N):
        p=R.choice((3,5,7,9,11));a=tuple(R.randrange(19) for _ in range(p//2));r=(9,)+a+tuple(18-x for x in a[::-1]);rot=R.randrange(p);r=r[rot:]+r[:rot]
        head=tuple(R.randrange(19) for _ in range(R.randrange(7)));tail=tuple(R.randrange(19) for _ in range(R.randrange(7)));c=R.choice([None,*range(0,19,2)])
        q=head+r*6+tail
        if not q[0]:continue
        j=(-len(head))%p;r=r[j:]+r[:j]
        t,s,w=run(q,c,r);stats[(p,s if isinstance(s,str) else 'candidate')]+=1
        if t>best[0]:best=(t,(p,s,w,q,c,r));print('BEST',t,p,s,w,flush=True)
        if not isinstance(s,str):print('CANDIDATE',repr((q,c,r,t,s)),flush=True);return
    print('STATS',sorted(stats.items()),'BEST',best)
if __name__=='__main__':main()
