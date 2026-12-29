"""Read the output side of the original folded transducer. No source guessed."""
from strip import *
from functools import lru_cache
from collections import deque
starts=((0,0,0,-1,False),(1,0,1,1,False))
centers=[None]+list(range(0,19,2))

@lru_cache(None)
def choices(s):
    h,a,b,d,t=s
    arcs=[]
    for x in range(0 if t else 1,19):
        for z in (0,1):
            if (x+z)//10!=b:continue
            y=(x+a)%10+(d if h else (x+z)%10)
            arcs.append((x,y,(h,(x+a)//10,z,(x+z)%10 if h else -1,True)))
    return arcs

@lru_cache(None)
def stop(s):
    h,a,b,d,t=s
    ts=[]
    for c in centers:
        if not t and not c:continue
        if c is None:
            if a==b: ts.append((c,None,2*d if h else None))
        elif (c+a)//10==b:
            if h:ts.append((c,(c+a)%10+d,None))
            else:ts.append((c,None,2*((c+a)%10)))
    return ts

@lru_cache(None)
def move(states,x):
    return frozenset(t for s in states for _,y,t in choices(s) if y==x)
def ancestors(w,full=False):
    xs,c=w
    q={s:[[]] for s in starts}
    for j,x in enumerate(xs):
        if j+1==len(xs):
            for s in q:
                for u,e,v in stop(s):
                    if e==x and v==c:
                        for p in q[s]: yield p,u
        r={}
        for s in q:
            for i,y,t in choices(s):
                if y==x:
                    if not full and t in r: continue
                    r.setdefault(t,[]).extend(p+[i] for p in q[s])
        q=r
    for s in q:
        for u,e,v in stop(s):
            if e is None and v==c:
                for p in q[s]: yield p,u

def image(w):
    states=frozenset(starts)
    p,c=w
    for j,x in enumerate(p):
        if j+1==len(p) and any((e,v)==(x,c) for s in states for u,e,v in stop(s)):return True
        states=move(states,x)
    return any((e,v)==(None,c) for s in states for u,e,v in stop(s))

def dfa():
    start=(frozenset(starts),False)
    discovered={start:0}
    rows=[]; mins=[0]
    queue=[start]
    for states,extra in queue:
        accepting={v for s in states for u,e,v in stop(s) if e is None}
        if extra:accepting.add(None)
        options={e for s in states for u,e,v in stop(s) if e is not None}
        row=[]
        for x in range(19):
            nxt=move(states,x),x in options
            if nxt not in discovered:
                discovered[nxt]=len(discovered)
                mins.append(mins[len(rows)]+1)
                queue.append(nxt)
            row.append(discovered[nxt])
        rows.append((row,accepting))
    return queue,rows,mins
if __name__=='__main__':
    states,rows,mins=dfa()
    print(len(rows),max(mins),max(len(s) for s,_ in states))
    for i,w in enumerate(actual(120)):
        assert image(w)==(next(ancestors(w),None)!=None)
        assert not i or image(w)
    for s in ['efoC','fsnE']:
        for m in range(1,14):
            w=padded(s,m)
            print(s,m,image(w),next(ancestors(w),None))
    import json
    def unpack(s):
        return [ord(x)-97 for x in s[:-1]],None if s[-1]=='A' else 2*(ord(s[-1])-66)
    for row in json.loads(Path('arrival-witnesses.json').read_text()):
        for r in row['changes']:
            w=unpack(r['after'])
            print(r['after'],image(w),next(ancestors(w),None))
