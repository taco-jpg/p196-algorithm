"""Continue the 50-state case proof, sharing equivalent basis obligations."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import lzma
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"congruence-search"))
from advance import inputs
from case_search import discover
from frontier import generate, verify_layer
from guards import fold, step

PREVIOUS = HERE.parent/"congruence-search"


def equality_key(basis, equalities):
    return tuple(sorted(basis)), tuple(sorted({tuple(sorted(pair)) for pair in equalities}))


def earlier(branches, arith):
    results = {}
    for file, offset, count in (("first50.json",0,40),("next50.json",40,360)):
        trees = json.loads((PREVIOUS/file).read_text())
        assert len(trees["trees"]) == count and not results.keys() & trees["trees"].keys()
        labels = sorted(branches,key=lambda k:(-len(branches[k][1]),k))[offset:offset+count]
        assert set(labels)==set(trees["trees"])
        check(labels,trees["trees"],trees["additional"],branches,arith)
        results.update(trees["trees"])
    return results


def obligations(branches, omitted):
    labels = [k for k in sorted(branches,key=lambda k:(-len(branches[k][1]),k)) if k not in omitted]
    representatives = {}
    aliases = {}
    for label in labels:
        basis, eqs = branches[label]
        key = equality_key(basis,eqs)
        canonical = representatives.setdefault(key,label)
        aliases[label] = canonical
    return labels,list(representatives.values()),aliases


def start(shared, extra, last=190):
    discover.initialize(shared)
    discover.last_time=last
    if extra:
        for p in json.loads((HERE.parent/"sixth-state/extra.json").read_text()):
            if p not in discover.active:
                discover.active.append(p)


class CaseBudgetReached(Exception):
    pass


def solve_batch(args):
    cases,cap,depth,budget=args
    if budget==0:
        return generate(cases,cap,depth)
    original=discover.walk
    trees={}
    edges={}
    for k,case in cases.items():
        checks=0
        def bounded(*args,**kwargs):
            nonlocal checks
            checks+=1
            if checks>budget:
                raise CaseBudgetReached
            return original(*args,**kwargs)
        bounded.cache_info=original.cache_info
        bounded.cache_clear=original.cache_clear
        discover.walk=bounded
        try:
            result=generate({k:case},cap,depth)
        except CaseBudgetReached:
            trees[k]=None
        else:
            trees.update(result["trees"])
            edges.update(result["additional"])
        finally:
            discover.walk=original
    return dict(trees=trees,additional=edges)


def check(representatives, trees, edges, branches, arith, last=190):
    layer=[(k,trees[k],*branches[k]) for k in representatives]
    return verify_layer(layer,{"additional":edges},50,arith,last)


def run(args):
    branches, arith = inputs()
    omit=earlier(branches,arith)
    if args.last>190:
        n=196
        for i in range(args.last+1):
            if i>=len(arith):
                arith.append(fold(n))
            n=step(n)
    for path in args.resume:
        with lzma.open(path,"rt") as f:
            predecessor=json.load(f)
        for label, root in predecessor["aliases"].items():
            if predecessor["trees"][root] is not None:
                omit[label] = predecessor["trees"][root]
        omit = {k:t for k,t in omit.items() if t is not None}
    labels,reps,aliases = obligations(branches,omit)
    picked = set(reps[args.offset:args.offset+args.count])
    chosen = [k for k in reps if k in picked]
    actual_aliases = {k:v for k,v in aliases.items() if v in picked}
    print("New histories",len(actual_aliases),"representatives",len(chosen),flush=True)
    if args.shared:
        trees, edges = {},{}
        slices=[chosen[i:i+16] for i in range(0,len(chosen),16)]
        batches=[({k:branches[k] for k in chunk},args.cap,args.depth,args.budget) for chunk in slices]
        with ProcessPoolExecutor(max_workers=args.jobs,initializer=start,
                                 initargs=(args.shared,args.extra,args.last)) as pool:
            for i,data in enumerate(pool.map(solve_batch,batches)):
                trees.update(data["trees"])
                edges.update(data["additional"])
                if i%8==0 or i+1==len(batches):
                    print("Searched",len(trees),"open",sum(t is None for t in trees.values()),flush=True)
        with lzma.open(args.file,"wt",preset=3) as f:
            json.dump({"trees":trees,"additional":edges,"aliases":actual_aliases},
                      f,separators=(",",":"))
    with lzma.open(args.file,"rt") as f:
        data=json.load(f)
    assert data["aliases"]==actual_aliases and set(data["trees"])==picked
    for label,rep in actual_aliases.items():
        assert equality_key(*branches[label])==equality_key(*branches[rep])
    counts=check(chosen,data["trees"],data["additional"],branches,arith,args.last)
    print("Closed histories",sum(data["trees"][v] is not None for v in actual_aliases.values()),
          "of",len(actual_aliases),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--shared")
    parser.add_argument("--resume",type=Path,action="append",default=[])
    parser.add_argument("--last",type=int,default=190)
    parser.add_argument("--offset",type=int,default=0)
    parser.add_argument("--count",type=int,default=10000)
    parser.add_argument("--jobs",type=int,default=3)
    parser.add_argument("--cap",type=int,default=1400)
    parser.add_argument("--budget",type=int,default=0)
    parser.add_argument("--depth",type=int,default=3)
    parser.add_argument("--extra",action="store_true")
    run(parser.parse_args())
