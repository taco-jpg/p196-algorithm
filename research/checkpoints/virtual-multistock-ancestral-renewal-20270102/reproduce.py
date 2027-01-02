from itertools import product
from functools import lru_cache
from random import Random

def fold(n):
    a=tuple(map(int,str(n))); m=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(m)),a[m] if len(a)%2 else None

def canonical(q,c):
    a=[min(x,9) for x in q]; b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+([] if c is None else [c])+b[::-1])))

def ar(q,c):
    L=[0];u=[]
    for a in q:
        b,d=divmod(a+L[-1],10);L.append(b);u.append(d)
    h=L[-1];mid=[]
    if c is not None:h,d=divmod(2*c+h,10);mid=[d]
    H=[h];v=[]
    for a in q[::-1]:
        h,d=divmod(a+h,10);H.append(h);v.append(d)
    H.reverse();v.reverse();z=u+mid+v[::-1]+([1] if h else [])
    m=len(z)//2
    return tuple(z[i]+z[-1-i] for i in range(m)),z[m] if len(z)%2 else None,L,H,v,h,z!=z[::-1]

def tile(w,l,h,g,e):
    L=l;H=h;u=[];v=[]
    for a in w:L,d=divmod(a+L,10);u.append(d)
    for a in w[::-1]:H,d=divmod(a+H,10);v.append(d)
    v.reverse()
    if L!=l or H!=h or (g and v[-1]!=e):return None
    return tuple(a+b for a,b in zip(u,[v[-1]]+v[:-1] if g else v))

def materialize(st,ds):
    q,c,cs,ws=st;out=();p=0;ns=[]
    for i,w,d in zip(cs,ws,ds):
        out+=q[p:i]+w*(d//2);ns.append(len(out));out+=w*(d-d//2);p=i
    return out+q[p:],c,tuple(ns),ws

def expand(st,k):
    q,c,cs,ws=st;out=();p=0
    for i,w,d in zip(cs,ws,k):
        assert d>=0;out+=q[p:i]+w*d;p=i
    return out+q[p:],c

def norm(st):
    q,c,cs,ws=st;cs=list(cs);d=[]
    for j,w in enumerate(ws):
        p=len(w);i=cs[j];lo=cs[j-1]+1 if j else 1;hi=cs[j+1]-1 if j+1<len(cs) else len(q)-1
        a=b=i
        while a-p>=lo and q[a-p:a]==w:a-=p
        while b+p<=hi and q[b:b+p]==w:b+=p
        d.append((b-a)//p);q=q[:a]+q[b:];cs[j]=a
        for k in range(j+1,len(cs)):cs[k]-=b-a
    ans=(q,c,tuple(cs),ws);assert expand(ans,d)==st[:2]
    return ans,tuple(d)

def step(st,ds):
    q,c,cs,ws=materialize(st,ds);out,c1,L,H,v,g,safe=ar(q,c)
    ww=tuple(tile(w,L[i],H[i],g,v[i-1]) for i,w in zip(cs,ws))
    if None in ww:return None
    nxt,birth=norm((out,c1,cs,ww))
    return nxt,tuple(x-y for x,y in zip(birth,ds)),safe,g

def flex(st):
    for ds in sorted(product(range(3),repeat=2),key=lambda ds:sum(len(w)*d for w,d in zip(st[3],ds))):
        r=step(st,ds)
        if r is not None:return (*r,ds)
    raise AssertionError

@lru_cache(None)
def inverse(l,h,g,e,target):
    return tuple(w for w in product(range(19),repeat=len(target)) if tile(w,l,h,g,e)==target)

def birth(q,c):
    out,c1,L,H,v,g,safe=ar(q,c)
    if not safe:return None
    hits=[]
    for i in range(1,len(q)):
        for a in (i-2,i):
            if a<1 or a+2>=len(out):continue
            target=out[a:a+2]
            if target[0]==target[1]:continue
            for w in inverse(L[i],H[i],g,v[i-1],target):hits.append((i,w,a))
    for j,(i,w,a) in enumerate(hits):
        for k,z,b in hits[j+1:]:
            if i>=k or b-a<3:continue
            st=(q,c,(i,k),(w,z));r=step(st,(0,0))
            if r and r[2] and min(r[1])>0:return st,r

def main():
    rng=Random(44198);rows=hits=checks=cont=positive=returns=0;best=None
    for _ in range(120):
        seed=n=rng.randrange(10**11,10**14)
        for age in range(1,31):
            n+=int(str(n)[::-1])
            if str(n)==str(n)[::-1]:break
            if age<6:continue
            q,c=fold(n);rows+=1;hit=birth(q,c)
            if hit is None:continue
            initial,(nxt,d,safe,g)=hit;hits+=1
            for k in ((0,0),(1,2),(2,1),(7,5)):
                z=canonical(*expand(initial,k));z+=int(str(z)[::-1]);assert str(z)!=str(z)[::-1]
                assert fold(z)==expand(nxt,tuple(a+b for a,b in zip(k,d)));checks+=1
            st=initial;gain=(0,0);req=[0,0];G=0;seen=set();history=[]
            for j in range(16):
                if st in seen:returns+=1;break
                seen.add(st);st,d,safe,g,ds=flex(st);cont+=1
                if not safe:break
                for i in range(2):req[i]=max(req[i],ds[i]-gain[i])
                gain=tuple(a+b for a,b in zip(gain,d));G+=g;history.append((d,ds,g))
                if G and min(gain)>0:
                    positive+=1;score=(j+1,min(gain),sum(gain),len(st[0])-len(q))
                    if best is None or score>best[0]:best=(score,seed,age,n,initial,st,gain,tuple(req),tuple(history))
    print(rows,hits,checks,cont,positive,returns);print(best)
    assert (rows,hits,checks,cont,positive,returns)==(2355,356,1424,5685,4,0)
    _,seed,age,n,initial,st,gain,req,hist=best
    z=seed
    for _ in range(age):z+=int(str(z)[::-1]);assert str(z)!=str(z)[::-1]
    assert z==n
    for k in (req,tuple(a+2 for a in req),tuple(a+7 for a in req)):
        z=canonical(*expand(initial,k))
        for _ in hist:z+=int(str(z)[::-1]);assert str(z)!=str(z)[::-1]
        assert fold(z)==expand(st,tuple(a+b for a,b in zip(k,gain)))
    print('PASS: actual ancestral row and 9 macro clocks; no all-time certificate')
if __name__=='__main__':main()
