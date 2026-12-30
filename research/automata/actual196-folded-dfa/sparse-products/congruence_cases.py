"""Use deterministic right congruence alongside arithmetic on unresolved cases."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
import json
import lzma
from pathlib import Path

from cases import CaseBudgetReached, earlier, inputs, start
from frontier import old_rows, trace
from guards import fold, step
from capacities import check
import discover


def word_set(basis, eqs):
    seeds = set(basis)
    seeds.update(w for pair in eqs for w in pair)
    return sorted({w[:i] for w in seeds for i in range(len(w)+1)})


def close(basis, eqs):
    """Return two distinct named prefixes forced to the same state, if any."""
    words=word_set(basis,eqs)
    parent={w:w for w in words}

    def root(w):
        while parent[w]!=w:
            parent[w]=parent[parent[w]]
            w=parent[w]
        return w

    def join(a,b):
        a,b=root(a),root(b)
        if a==b:
            return False
        first,last=sorted((a,b))
        parent[last]=first
        return True

    for a,b in eqs:
        join(a,b)
    while True:
        known={}
        changed=False
        for w in words[1:]:
            label=root(w[:-1]),w[-1]
            if label in known:
                changed|=join(w,known[label])
            else:
                known[label]=w
        if not changed:
            break
    seen={}
    for w in basis:
        q=root(w)
        if q in seen:
            return [seen[q],w]
        seen[q]=w
    return None


def attempt(basis, initial, cap, limit):
    fixed={a for a,b in initial}
    domains={}
    for p in discover.active:
        if p in basis or p in fixed:
            continue
        candidates=discover.available(p,basis)
        if len(candidates)<=8:
            domains[p]=candidates
    direct={}

    def search(eqs,remaining,depth):
        if collision:=close(basis,eqs):
            return {"collapse":collision}
        if arithmetic:=discover.walk(eqs,15000,75):
            return arithmetic
        if not remaining:
            return None
        proposals=[]
        for p in sorted(remaining,key=lambda w:(len(domains[w]),len(w),w)):
            leaves={}
            open_options=[]
            for q in domains[p]:
                now=eqs+((p,q),)
                if collision:=close(basis,now):
                    leaves[q]={"collapse":collision}
                elif arithmetic:=discover.walk(now,cap,60):
                    leaves[q]=arithmetic
                else:
                    open_options.append(q)
            proposals.append((len(open_options),p,leaves,open_options))
            if len(open_options)<=1:
                break
        for n,p,leaves,open_options in sorted(proposals,key=lambda x:(x[0],len(x[1]),x[1]))[:(4 if depth<2 else 2)]:
            if n>1 and depth>=limit:
                return None
            extended=dict(leaves)
            for q in open_options:
                child=search(eqs+((p,q),),remaining-{p},depth+(n>1))
                if child is None:
                    break
                extended[q]=child
            else:
                for q in basis:
                    if q in extended or q in old_rows.get(p,{}):
                        continue
                    t,ops=discover.direct(p,q)
                    moves="".join("F" if a==["F"] else "L" if a==[p,q] else "R" for a in ops)
                    direct[f"{p}:{q}"]=f"{t}:{moves}"
                return {p:extended}
        return None

    tree=search(initial,set(domains),0)
    return tree,direct


def known_cases(branches,arith,records):
    resolved={k for k,v in earlier(branches,arith).items() if v is not None}
    for file in records:
        with lzma.open(file,"rt") as f:
            data=json.load(f)
        for k,v in data.get("aliases",{k:k for k in data["trees"]}).items():
            if data["trees"][v] is not None:
                resolved.add(k)
    return resolved


def check_cases(branches,arith,data,last=190):
    count={"arithmetic":0,"collapse":0,"closed":0}
    direct=data["additional"]
    def visit(tree,basis,eqs):
        if isinstance(tree,list):
            trace(tree,eqs,arith,last)
            count["arithmetic"]+=1
            return
        if set(tree)=={"collapse"}:
            assert tree["collapse"]==close(basis,eqs)
            assert tree["collapse"] is not None
            count["collapse"]+=1
            return
        (p,children),=tree.items()
        assert p not in basis and set(children)<=set(basis)
        for q in basis:
            if q in children:
                visit(children[q],basis,eqs+((p,q),))
            else:
                code=old_rows.get(p,{}).get(q) or direct[f"{p}:{q}"]
                check(p,q,code,arith,last)
    for label,tree in data["trees"].items():
        if tree is not None:
            basis,eqs=branches[label]
            assert len(basis)==len(set(basis))==50
            visit(tree,basis,eqs)
            count["closed"]+=1
    return count


def initialize(shared,last,pool):
    start(shared,True,last)
    for w in pool:
        if w not in discover.active:
            discover.active.append(w)


def attempt_bounded(task):
    label,basis,eqs,budget=task
    original=discover.walk
    calls=0
    def capped(*args,**kwargs):
        nonlocal calls
        calls+=1
        if budget and calls>budget:
            raise CaseBudgetReached
        return original(*args,**kwargs)
    discover.walk=capped
    try:
        tree,edges=attempt(basis,eqs,2200,5)
    except CaseBudgetReached:
        tree,edges=None,{}
    finally:
        discover.walk=original
    if original.cache_info().currsize>95000:
        original.cache_clear()
    return label,tree,edges


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result",type=Path)
    parser.add_argument("earlier",type=Path,nargs="+")
    parser.add_argument("--shared")
    parser.add_argument("--count",type=int,default=24)
    parser.add_argument("--budget",type=int,default=0)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--last",type=int,default=190)
    parser.add_argument("--pool",type=Path)
    args=parser.parse_args()
    branches,arith=inputs()
    if args.last>190:
        n=196
        for t in range(args.last+1):
            if t>=len(arith):
                arith.append(fold(n))
            n=step(n)
    pending=sorted(set(branches)-known_cases(branches,arith,args.earlier))
    pending=pending[:args.count]
    if args.shared:
        pool_words=json.loads(args.pool.read_text()) if args.pool else []
        cases={}
        edges={}
        tasks=[(label,*branches[label],args.budget) for label in pending]
        with ProcessPoolExecutor(max_workers=args.jobs,initializer=initialize,
                                 initargs=(args.shared,args.last,pool_words)) as pool:
            for label,tree,more in pool.map(attempt_bounded,tasks):
                cases[label]=tree
                if tree is not None:
                    edges.update(more)
                print(label,"CLOSED" if tree is not None else "OPEN",flush=True)
        with lzma.open(args.result,"wt",preset=3) as f:
            json.dump({"trees":cases,"additional":edges},f,separators=(",",":"))
    with lzma.open(args.result,"rt") as f:
        data=json.load(f)
    assert set(data["trees"])==set(pending)
    print(check_cases(branches,arith,data,args.last))
