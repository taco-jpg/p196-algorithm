"""Exploratory inverse of Agent107; every candidate is forward-checked."""
import json,sys

def step(w):
    ds=[]; c=0
    for a in w:
        c,d=divmod(a+c,10); ds.append(d)
    if c: ds.append(c)
    return tuple(a+b for a,b in zip(ds,reversed(ds)))

def valid(w):
    return bool(w) and w[0]>0 and all(0<=a<=18 for a in w) and w==w[::-1] and (len(w)%2==0 or w[len(w)//2]%2==0)

def pred(w):
    out=set()
    for ov in (0,1):
        L=len(w)-ov
        if L<1: continue
        n=L//2
        states=[(0,ov,-1 if ov==0 else 1,())]
        for i in range(n):
            nxt=[]
            for lo,hi,delay,xs in states:
                for a in range(1 if i==0 else 0,19):
                    for b in (0,1):
                        if (a+b)//10!=hi: continue
                        y=(a+lo)%10+((a+b)%10 if ov==0 else delay)
                        if y!=w[i]: continue
                        nxt.append(((a+lo)//10,b,-1 if ov==0 else (a+b)%10,xs+(a,)))
            states=nxt
            if len(states)>200000: raise RuntimeError('frontier limit')
        for lo,hi,delay,xs in states:
            if L%2==0:
                if lo!=hi or (ov and 2*delay!=w[n]): continue
                v=xs+xs[::-1]
                if valid(v) and step(v)==w: out.add(v)
            else:
                for z in range(0 if L>1 else 2,19,2):
                    if (z+lo)//10!=hi: continue
                    y=2*((z+lo)%10) if ov==0 else (z+lo)%10+delay
                    if y!=w[n]: continue
                    v=xs+(z,)+xs[::-1]
                    if valid(v) and step(v)==w: out.add(v)
    return out

def run(m,mid,depth=8):
    B=(11,11)+(0,)*m+(11,11)
    w=B+tuple(mid)+B[::-1]
    layer={w}; report=[]
    for d in range(depth+1):
        report.append(dict(depth=d,count=len(layer),widths=sorted({len(x) for x in layer}),samples=[list(x) for x in sorted(layer)[:2]]))
        if not layer or d==depth: break
        layer=set().union(*(pred(x) for x in layer))
        if len(layer)>200000: raise RuntimeError('layer limit')
    return dict(gap=m,middle=list(mid),target=list(w),layers=report)

if __name__=='__main__':
    m=int(sys.argv[1]) if len(sys.argv)>1 else 4
    mid=tuple(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 and sys.argv[2] else ()
    print(json.dumps(run(m,mid),indent=2))
