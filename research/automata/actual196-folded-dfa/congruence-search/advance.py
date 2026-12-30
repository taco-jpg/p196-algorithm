"""Enumerate the fresh-state alternatives using every verified 49-state proof."""
import argparse
import json
from pathlib import Path

from case_search import HERE, previous, discover
from frontier import next_layer, roots, verify_layer
from guards import fold, step


def inputs():
    sixth = HERE.parent/"sixth-state"
    layer = list(roots())
    for file in ("next-state.json","further.json","third.json","fourth.json"):
        branches = next_layer(layer)
        data = json.loads((sixth/file).read_text())["trees"]
        assert set(branches)==set(data)
        layer = [(k,data[k],b,e) for k,(b,e) in branches.items()]
    repairs = [json.loads((HERE/file).read_text()) for file in ("branches.json","final-branch.json")]
    repairs = json.loads((sixth/"revisit.json").read_text()) + repairs
    arith = []
    n = 196
    for _ in range(191):
        arith.append(fold(n))
        n = step(n)
    for data,last in zip(repairs,(95,190,190,190),strict=True):
        actual_cases = [(k,data["trees"][k],b,e) for k,_,b,e in layer if k in data["trees"]]
        assert {k for k,_,_,_ in actual_cases}==set(data["trees"])
        verify_layer(actual_cases,data,49,arith,last)
    completed = []
    for label, tree, basis, eqs in layer:
        if tree is None:
            for data in repairs:
                if (tree:=data["trees"].get(label)) is not None:
                    break
        assert tree is not None,label
        completed.append((label,tree,basis,eqs))
    return next_layer(completed), arith


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases",type=Path)
    parser.add_argument("--shared")
    parser.add_argument("--offset",type=int,default=0)
    parser.add_argument("--count",type=int,default=40)
    args = parser.parse_args()
    branches,arith = inputs()
    assert args.offset>=0 and args.count>0
    labels = sorted(branches,key=lambda k:(-len(branches[k][1]),k))[args.offset:args.offset+args.count]
    assert labels
    if args.shared:
        from frontier import generate
        discover.initialize(args.shared)
        discover.last_time = 190
        results = generate({k:branches[k] for k in labels},1400,3)
        args.cases.write_text(json.dumps(results,separators=(",",":"))+"\n")
    hits = json.loads(args.cases.read_text())
    assert set(hits["trees"])==set(labels)
    layer = [(k,hits["trees"][k],*branches[k]) for k in labels]
    print("50-state fresh alternatives",len(branches),flush=True)
    verify_layer(layer,hits,50,arith,190)
