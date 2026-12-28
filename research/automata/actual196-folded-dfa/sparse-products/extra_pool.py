"""Find promising queries among prefixes of the longer real trajectory."""
import argparse
import json
from pathlib import Path

from cases import inputs
from congruence_cases import known_cases, start
from guards import fold, step
import discover


def pool_file(args):
    branches,arith=inputs()
    remaining=sorted(set(branches)-known_cases(branches,arith,args.previous))
    bases=[set(branches[k][0]) for k in remaining]
    common=sorted(set.intersection(*bases),key=lambda w:(len(w),w))
    n=196
    observed=set()
    for t in range(381):
        w=fold(n)
        observed.update(w[:i] for i in range(min(12,len(w))))
        n=step(n)
    start(args.shared,True,380)
    ranked=[]
    for p in sorted(observed-set(discover.active)-set(common),key=lambda w:(len(w),w)):
        misses=0
        for q in common:
            if not discover.walk(((p,q),),850,52):
                misses+=1
                if misses>10:
                    break
        if misses<=10:
            ranked.append((misses,p))
    chosen=[p for _,p in sorted(ranked)]
    args.file.write_text(json.dumps(chosen,indent=2)+"\n")
    print("Open histories",len(remaining),"additional queries",len(chosen))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("previous",type=Path,nargs="+")
    parser.add_argument("--shared",required=True)
    pool_file(parser.parse_args())
