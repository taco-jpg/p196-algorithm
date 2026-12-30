"""Use additional short prefix extensions in the unresolved 49-state cases."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"sixth-state"))
from frontier import generate, verify_layer
from guards import actual, fold, step
from revisit import pending
import discover


def previous():
    records = json.loads((HERE.parent/"sixth-state/revisit.json").read_text())
    return {label: data for label,data in pending().items()
            if all(record["trees"][label] is None for record in records)}


def discover_cases(branches, aggressive=False):
    discover.last_time = 190
    original = list(discover.active)
    if aggressive:
        for p in json.loads((HERE.parent/"sixth-state/extra.json").read_text()):
            if p not in discover.active:
                discover.active.append(p)
        original = list(discover.active)
    closure = {w[:i] for w in actual[:96] for i in range(min(len(w),7))}
    for basis, _ in branches.values():
        closure.update(p + c for p,c in product(basis, "abcdefghijklmnopqrs") if len(p)<7)
    all_reps = sorted(set.intersection(*(set(b) for b,_ in branches.values())))
    # A small domain prior to branching makes the prefix a useful candidate.
    # Rank candidates with bounded tests against stable representatives.
    rank = []
    for p in sorted(closure-set(original)-set(all_reps),key=lambda p:(len(p),p)):
        misses = 0
        for q in all_reps:
            if discover.walk(((p,q),),320,42) is not None:
                continue
            misses += 1
            if misses>7:
                break
        if misses<=7:
            rank.append((misses,p))
    distinct = [p for _,p in sorted(rank)]
    discover.active += distinct
    print("New prefixes",len(distinct),flush=True)
    data = generate(branches,5500,9) if aggressive else generate(branches,1900,6)
    data["pool"] = distinct
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record",type=Path)
    parser.add_argument("--shared")
    parser.add_argument("--focus")
    parser.add_argument("--aggressive",action="store_true")
    args = parser.parse_args()
    remaining = previous()
    assert len(remaining)==9
    if args.focus:
        remaining = {args.focus:remaining[args.focus]}
    if args.shared:
        discover.initialize(args.shared)
        data = discover_cases(remaining,args.aggressive)
        args.record.write_text(json.dumps(data,separators=(",",":"))+"\n")
    outcome = json.loads(args.record.read_text())
    assert set(remaining)==set(outcome["trees"])
    seeds = list(actual)
    n = 196
    for t in range(191):
        if t >= len(seeds):
            seeds.append(fold(n))
        n = step(n)
    layer = [(label,outcome["trees"][label],basis,eqs) for label,(basis,eqs) in remaining.items()]
    verify_layer(layer,outcome,49,seeds,190)
    print("Open cases", [label for label,tree,*_ in layer if tree is None])
