"""Exact arbitrary-period strict-FG prefix obstruction, no fixed body calendar."""
from itertools import product
from collections import defaultdict

def prefix(q,hi,g):
    """Exact first len(q) folded outputs, away from center; hi actual high-in at last cut."""
    low=[];c=0
    for a in q:c,d=divmod(a+c,10);low.append(d)
    high=[];c=hi
    for a in q[::-1]:c,d=divmod(a+c,10);high.append(d)
    if c!=g:return None
    high=high[::-1]
    if g:high=[1]+high[:-1]
    return tuple(a+b for a,b in zip(low,high))

def core(V,E):
    V=set(V)
    while True:
        incoming=set();outgoing=set()
        for a in V:
            for b in E.get(a,()):
                if b in V:outgoing.add(a);incoming.add(b)
        S=incoming&outgoing
        if S==V:return V
        V=S

def main():
    for head in (8,9):
        S={(head,)}
        for k in range(2,5):
            V=[q+(a,) for q in S for a in range(19)];E=defaultdict(set)
            for q in V:
                for x,y in product((0,1),repeat=2):
                    b=prefix(q,x,0)
                    if b is None or b[0]!=head+9:continue
                    c=prefix(b,y,1)
                    if c is not None and c in V:E[q].add(c)
            S=core(V,E)
            print(f'head={head} depth={k} vertices={len(V)} macro_edges={sum(map(len,E.values()))} retained={len(S)}')
            if len(S)<=20:print(sorted(S));print({a:sorted(E[a]&S) for a in sorted(S)})
            if not S:break
if __name__=='__main__':main()
