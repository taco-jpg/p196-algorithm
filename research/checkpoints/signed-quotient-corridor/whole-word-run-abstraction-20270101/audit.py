import random
from itertools import groupby
rng=random.Random(172851)
def raw(n):
    s=str(n); m=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(m)), int(s[m]) if len(s)%2 else None
def realise(w,c):
    hi=[min(9,x) for x in w]; lo=[x-y for x,y in zip(w,hi)]
    return int(''.join(map(str,hi+([] if c is None else [c])+lo[::-1])))
def foldstep(w,c):
    raw=list(w)+([] if c is None else [2*c])+list(w)[::-1]
    carry=0; d=[]
    for q in raw:
        carry,dig=divmod(q+carry,10);d.append(dig)
    if carry:d.append(carry)
    m=len(d)//2
    return tuple(d[i]+d[-1-i] for i in range(m)),d[m] if len(d)%2 else None,d==d[::-1]
def sig(w,c,cap):
    return (tuple((x,min(cap,len(list(g)))) for x,g in groupby(w)),c)
for i in range(20000):
    r=rng.randint(1,8); labels=[rng.randint(1,18)]
    for j in range(1,r):labels.append(rng.choice([x for x in range(19) if x!=labels[-1]]))
    lengths=[rng.randint(1,100) for x in labels]; c=rng.choice([None]+list(range(10)))
    w=tuple(x for x,l in zip(labels,lengths) for _ in range(l))
    n=realise(w,c); nn=n+int(str(n)[::-1]); ww,cc,pp=foldstep(w,c)
    assert (ww,cc)==raw(nn) and pp==(str(nn)==str(nn)[::-1])
    for cap in (1,2,3,4):
        v=tuple(x for x,l in zip(labels,lengths) for _ in range(min(cap+2,l)))
        vv,vc,vp=foldstep(v,c)
        assert sig(vv,vc,cap)==sig(ww,cc,cap) and vp==pp
print('20000 original arithmetic tests; 80000 long-run representative comparisons; 0 discrepancies')
