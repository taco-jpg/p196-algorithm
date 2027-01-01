from random import Random
from collections import defaultdict

def edge(q,g,h):
    v=h; high=[]
    for x in q[::-1]:
        v,b=divmod(x+v,10);high.append(b)
    if v!=g:return None
    high.reverse();l=0;low=[]
    for x in q:
        l,a=divmod(x+l,10);low.append(a)
    z=high[-1]
    return tuple(a+b for a,b in zip(low,([1]+high[:-1]) if g else high)), (l,h,z), h==1-l and (not g or z==9*l)

def literal(q,h):
    # Symmetric pair-sums are realizable: set paired digits min(q,9), q-min(q,9).
    # A true odd center of 0 or 9 forces the inward-to-outward carry h.
    a=[min(x,9) for x in q]; b=[x-y for x,y in zip(q,a)]
    # a are units-first, b high side; choose actual leading digit positive
    if b[0]==0:a[0],b[0]=b[0],a[0]
    digits=a+[9*h]+b[::-1]
    n=int(''.join(map(str,digits[::-1])))
    m=n+int(str(n)[::-1]); d=list(map(int,str(m)[::-1])); g=len(d)-len(digits)
    out=tuple(x+y for x,y in zip(d,d[::-1]));return g,out[:len(q)]

rng=Random(196);count=0
for _ in range(100000):
    q=tuple([rng.randrange(1,19)]+[rng.randrange(19) for _ in range(rng.randrange(1,60))]);h=rng.randrange(2)
    g,p=literal(q,h); e=edge(q,g,h)
    assert e is not None and e[0]==p
    assert edge(q,1-g,h) is None
    count+=1
print('literal true-center integer controls',count)
# Independent all-period cycle census through width 6, using recursive SCC via reachability algorithm.
def census(maxw):
    prev={(p,()) for p in range(4)}
    for w in range(1,maxw+1):
        cand={(p,q+(x,)) for p,q in prev for x in range(1 if w==1 else 0,19)}
        adj={a:[] for a in cand};rev=defaultdict(list);stock={}
        for p,q in cand:
            for h in (0,1):
                e=edge(q,p==0,h)
                if e is None:continue
                y=((p+1)%4,e[0]); a=(p,q)
                if y not in cand:continue
                adj[a].append(y);rev[y].append(a)
                if e[2]:stock[a]=y
        # iterative Kosaraju, distinct tuple representation
        seen=set();order=[]
        for a in cand:
            if a in seen:continue
            seen.add(a);stack=[(a,iter(adj[a]))]
            while stack:
                x,it=stack[-1];y=next(it,None)
                if y is None:order.append(x);stack.pop()
                elif y not in seen:seen.add(y);stack.append((y,iter(adj[y])))
        seen.clear();prev=set()
        for a in reversed(order):
            if a in seen:continue
            s={a};seen.add(a);stack=[a]
            while stack:
                for b in rev[stack.pop()]:
                    if b not in seen:seen.add(b);s.add(b);stack.append(b)
            if len(s)>1:prev.update(s)
        seen.clear();cycles=0
        for a in prev:
            path=set();b=a
            while b in prev and b not in seen:
                seen.add(b);path.add(b);b=stock.get(b)
            if b in path:cycles+=1
        print('width',w,'candidates',len(cand),'cyclic states',len(prev),'stockcycles',cycles)
        assert len(prev)==[4,11,62,161,332,795][w-1] and not cycles
census(6)
# P53 known exterior positive control (the previous checkpoint lists the row in reverse order).
q=tuple(reversed([9,9,12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10]))
q0=q;L=[]
for t in range(12):
    g=t%4==0; es=[e for h in (0,1) if (e:=edge(q,g,h)) is not None and e[2]]
    assert len(es)==1,(t,es)
    p,port,_=es[0];assert literal(q,port[1])==(g,p);L.append(port[0]);q=p
assert q==q0
print('P53 exact stock cycle positive control',len(q0),12,'low profile',L)
