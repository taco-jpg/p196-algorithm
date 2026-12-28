"""Derive extra separation constraints under a named branch's prefix equalities."""
import argparse
from itertools import combinations
import json
from pathlib import Path

from case_search import discover, previous
from frontier import trace
from guards import fold, step


def synthesize(label, shared):
    discover.initialize(shared)
    discover.last_time = 190
    basis, equalities = previous()[label]
    pool = {}
    for p in discover.active:
        if p in basis:
            continue
        options = [q for q in basis if not discover.walk(equalities+((p,q),),1300,55)]
        if len(options) <= 6:
            pool[p] = options
    cuts = {}
    for p, options in sorted(pool.items()):
        for q in basis:
            if q not in options:
                cuts[p+":"+q] = discover.walk(equalities+((p,q),),1300,55)
    for (p,a),(q,b) in combinations(sorted(pool.items()),2):
        if set(a).intersection(b):
            proof = discover.walk(equalities+((p,q),),1500,60)
            if proof:
                cuts[p+":"+q] = proof
    return cuts


def read(file, label):
    basis, equalities = previous()[label]
    n, seeds = 196, []
    for t in range(191):
        seeds.append(fold(n))
        n = step(n)
    cuts = json.loads(file.read_text())
    for key, proof in cuts.items():
        p,q = key.split(":")
        assert p!=q
        trace(proof,equalities+((p,q),),seeds,190)
    return dict(sorted(cuts.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("branch")
    parser.add_argument("--shared")
    args = parser.parse_args()
    if args.shared:
        cuts = synthesize(args.branch,args.shared)
        args.file.write_text(json.dumps(cuts,separators=(",",":"))+"\n")
    cuts = read(args.file,args.branch)
    print("Checked",len(cuts),"conditional separations")
