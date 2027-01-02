"""Exact stationary period-8 exterior to homogeneous-nine stock search.
Python 3, stdlib. No Lean verification. Does not model moving exterior or center.
"""
from functools import lru_cache
from itertools import product
T=8
G=tuple(t%2 for t in range(T))
HEAD=((8,12,9),(17,5,0),(8,13,5),(17,6,11),(8,14,8),(17,8,17),(8,16,16),(17,13,14))
@lru_cache(None)
def local(a,g,reverse):
    out=[[] for _ in range(19)]
    if not reverse:
        l,h,z=a
        for q in range(19):
            u,A=divmod(q+l,10)
            for v in (0,1):
                B=q+v-10*h
                if 0<=B<=9:
                    out[q].append((A+z if g else A+B,(u,v,B if g else -1)))
    else:
        u,v,w=a
        for q in range(19):
            for l,h in product((0,1),repeat=2):
                A=q+l-10*u; B=q+v-10*h
                if not(0<=A<=9 and 0<=B<=9):continue
                if not g:out[q].append((A+B,(l,h,-1)))
                elif B==w:out[q].extend((A+z,(l,h,z)) for z in range(10))
    return out

def charge(x):
    return sum((-1)**t*(l-h+(z if G[t] else 0)) for t,(l,h,z) in enumerate(x))%3

def neighbors(x,reverse=False,forced=None):
    opts=[local(x[t],G[t],reverse) for t in range(T)]
    for root in range(19) if forced is None else [forced[0]]:
        reach=[0]*T+[1<<root]
        for t in range(T-1,-1,-1):
            reach[t]=sum(1<<q for q in range(19) if (forced is None or q==forced[t]) and any(reach[t+1]&(1<<k) for k,_ in opts[t][q]))
        if not reach[0]&(1<<root):continue
        path=[]
        def rec(t,q):
            if t==T:
                y=tuple(path)
                assert charge(x)==charge(y)
                yield y
                return
            for k,b in opts[t][q]:
                if reach[t+1]&(1<<k):
                    path.append(b);yield from rec(t+1,k);path.pop()
        yield from rec(0,root)

def stock(p):
    return tuple((l,1-l,9*l if g else -1) for l,g in zip(p,G))

def main():
    head=tuple((0,g,1 if g else -1) for g in G)
    cur={head}; f={head}
    for i in range(3):
        cur={y for x in cur for y in neighbors(x,forced=tuple(row[i] for row in HEAD))}
        f.update(cur)
        assert len(cur)==16
    f=set(cur) # only the forced third cut is a forward BFS root
    stocks={stock(p) for p in product((0,1),repeat=T)}
    assert sum(charge(x)==0 for x in stocks)==86
    r=set(stocks); back=set(r)
    for i in range(5):
        back={x for y in back for x in neighbors(y,reverse=True)}-r
        r.update(back)
        print('reverse',i+1,len(r),flush=True)
    assert len(r)==15936
    for i in range(16):
        assert not cur&r, ('contact',i)
        if i==15:break
        cur={y for x in cur for y in neighbors(x)}-f
        f.update(cur)
        print('forward',i+1,len(f),flush=True)
    assert len(f)==4038
    print('No meet: forced 3-column head, 15 further forward columns, 5 reverse columns.')
if __name__=='__main__':main()
