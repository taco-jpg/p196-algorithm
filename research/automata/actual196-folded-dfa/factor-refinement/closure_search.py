"""Search for arithmetic contradictions using repeated equal-observer substitutions."""
import argparse
import heapq
import json
from pathlib import Path

from exchange import palindrome_distance, projection, substitutions
from suffix_search import fold, ordinary, step
from window_bound import orbit


def closure(table, terms, depth, span, order, parity, prefix, suffix, cap, width):
    queue=[]
    reached=set()
    attempts=expanded=0
    modes=dict(terms=terms,depth=depth,span=span,order=order,parity=bool(parity),
               prefix=prefix,suffix=suffix,cap=cap,width=width)

    def push(word,index,trace):
        if len(word)-1>width or word in reached:
            return
        reached.add(word)
        # Earlier and shorter words get preference. This is a search order only.
        debt=sum(c>'j' for c in word[:-1])
        heapq.heappush(queue,(len(word),debt,len(trace),word,index,trace))

    for index,w in enumerate(orbit(terms)):
        push(w,index,())
    while queue and expanded<cap and attempts<cap*20:
        _,_,_,current,index,trace=heapq.heappop(queue)
        expanded+=1
        for _,_,w in substitutions(table,current,order,parity,span,prefix,suffix):
            attempts+=1
            steps=palindrome_distance(w,depth)
            if steps:
                return dict(**modes,status="REFUTED",tested=attempts,expanded=expanded,
                            reached=len(reached),index=index,path=trace+(w,),steps=steps)
            successor=fold(step(ordinary(w)))
            push(successor,index,trace+(w,))
            if attempts>=cap*20:
                break
        if trace:
            push(fold(step(ordinary(current))),index,trace+(current,))
    status="BOUNDED" if queue or attempts>=cap*20 else "EXHAUSTED_FINITE_SEARCH"
    return dict(**modes,status=status,tested=attempts,expanded=expanded,reached=len(reached))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path)
    for name in ("terms","depth","span","order","parity","prefix","suffix","cap","width"):
        p.add_argument(name,type=int)
    a=p.parse_args()
    print(json.dumps(closure(projection(a.table),a.terms,a.depth,a.span,a.order,a.parity,
                             a.prefix,a.suffix,a.cap,a.width),indent=2))
