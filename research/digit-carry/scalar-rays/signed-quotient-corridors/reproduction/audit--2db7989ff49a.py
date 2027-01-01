import random,itertools
rng=random.Random(19620270101)
def fold(n):
    s=list(map(int,str(n))); m=len(s)//2
    return [(a+b) for a,b in zip(s[:m],reversed(s[-m:]))] if m else [], s[m] if len(s)%2 else None
def realize(w,c):
    hi=[min(9,a) for a in w];lo=[a-b for a,b in zip(w,hi)]
    return int(''.join(map(str,hi+([] if c is None else [c])+lo[::-1])))
def original(w,c):
    n=realize(w,c);out=n+int(str(n)[::-1]);return fold(out),str(out)==str(out)[::-1]
def abstraction(w,c,h):
    return tuple((a,min(h,len(list(g)))) for a,g in itertools.groupby(w)),c
def model(w,c):
    q=w+([] if c is None else [2*c])+w[::-1];d=[];carry=0
    for a in q:
        carry,z=divmod(a+carry,10);d.append(z)
    if carry:d.append(carry)
    m=len(d)//2;v=[d[i]+d[-1-i] for i in range(m)];return (v,d[m] if len(d)%2 else None),d==d[::-1]
for _ in range(20000):
    a=[];r=[]
    for i in range(rng.randrange(1,5)):
        choices=[x for x in range(0 if i else 1,19) if not a or a[-1]!=x];a.append(rng.choice(choices));r.append(rng.randint(1,80))
    c=rng.choice([None]+list(range(10)))
    w=[x for x,t in zip(a,r) for _ in range(t)];o,p=original(w,c);assert (o,p)==model(w,c)
    for h in [1,2]:
        v=[x for x,t in zip(a,r) for _ in range(min(t,h+2))];oo,pp=original(v,c);assert p==pp;assert abstraction(*o,h)==abstraction(*oo,h)
print('20000 original integer checks and 40000 independent truncation comparisons PASS')
