from itertools import product

def free(k):
    s=str(k)
    return all(int(a)+int(b)<10 for a,b in zip(s,s[1:]))

def step(k):
    n=11*k
    return (n+int(str(n)[::-1]))//11

def run(k):
    t=0
    while free(k):
        t+=1
        k=step(k)
        assert t<20
    return t

def sources(q,odd):
    for a in product(*(range(max(0,x-9),min(9,x)+1) for x in q)):
        if not a[0]: continue
        b=tuple(x-y for x,y in zip(q,a))
        for m in range(10) if odd else (None,):
            w=a+((m,) if odd else ())+b[::-1]
            if all(x+y<10 for x,y in zip(w,w[1:])):
                yield int(''.join(map(str,w)))

def scan(q,c):
    out=[]
    for x in q:
        c,d=divmod(x+c,10)
        out.append(d)
    return out,c

def graph(k):
    def gen(prefix):
        if len(prefix)==k:
            yield prefix
            return
        for x in range(1 if not prefix else 0,19-(prefix[-1] if prefix else 0)):
            yield from gen(prefix+(x,))
    S=set(gen(()))
    def successors(q):
        lo,_=scan(q,0)
        for incoming in (0,1):
            hi,c=scan(q[::-1],incoming)
            hi=(([1] if c else [])+hi[::-1])[:k]
            if any(a+b>=10 for w in (lo,hi) for a,b in zip(w,w[1:])):
                continue
            z=tuple(a+b for a,b in zip(lo,hi))
            assert z in S
            yield z
    adj={s:set(successors(s)) for s in S}
    live=[S]
    while live[-1]:
        live.append({s for s in live[-1] if adj[s]&live[-1]})
    print(k,len(S),sum(map(len,adj.values())),[len(x) for x in live],flush=True)
    return live

if __name__=='__main__':
    expected={3:[2280,1380,650,300,137,61,28,15,8,2,0],
              4:[27645,13440,4951,1755,635,190,45,15,2,0],
              5:[345819,134946,38182,10153,2601,565,64,12,0]}
    for k in (3,4,5):
        live=graph(k)
        assert [len(x) for x in live]==expected[k]
        t=8 if k<5 else 7
        for odd in (False,True):
            count=0;best=(0,0)
            for q in sorted(live[t]):
                for s in sources(q,odd):
                    count+=1;r=run(s)
                    assert r<=8
                    if r>best[0]:best=(r,s)
            print('literal',2*k+odd,count,best,flush=True)
    best=(0,0);count=0
    for s in range(1,100000):
        if free(s):
            count+=1;r=run(s)
            assert r<=8
            if r>best[0]:best=(r,s)
    print('narrow',count,best)
    assert run(1000150)==8
