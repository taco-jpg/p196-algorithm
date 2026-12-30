"""Count exhaustively covered histories and independently refuted tables."""
from collections import Counter
from contextlib import redirect_stdout
import json
import lzma
from pathlib import Path
import sys

from cases import HERE, earlier, inputs
from filter_refinement import lookup, transition_digest
from guards import actual, canonical, fold, ordinary, rows, run, step, verify_path


def tally(work):
    known,_=lookup(work)
    fingerprints={transition_digest(t) for t in known}
    proof_counts=Counter()
    runs={}
    for directory in sorted(work.glob("next-trial-*")):
        stats=Counter()
        for file in sorted((directory/"models").glob("*.json")):
            model=json.loads(file.read_text())
            if model.get("skip"):
                continue
            table=model["transition"]
            key=canonical(table)[0]
            assert key==tuple(map(tuple,table))
            digest=transition_digest(key)
            assert digest not in fingerprints
            fingerprints.add(digest)
            report=file.with_suffix(".quotient").read_text()
            head=report.splitlines()[0].split()
            assert head[0::2]==["product","arcs","blocked","complete"]
            stats["largest_product"]=max(stats["largest_product"],int(head[1]))
            stats["tables"]+=1
            stats["complete"]+=int(head[-1])
            for t,path in rows(report):
                verify_path(table,actual,t,path,(fold,ordinary,run,step))
                stats["paths"]+=1
                proof_counts[len(path)-1]+=1
        runs[directory.name[11:]]=dict(stats)
    return dict(runs=runs,path_lengths=dict(proof_counts),
                total=sum(row["tables"] for row in runs.values()))


def coverage():
    with redirect_stdout(sys.stderr):
        branches, arith=inputs()
        closed={k for k,v in earlier(branches,arith).items() if v is not None}
    for name in ("cases","retry","retry-first","bounded","capped190","longer","congruence-early","congruence","congruence-next","targeted"):
        path=HERE/f"{name}.json.xz"
        if not path.is_file():
            continue
        with lzma.open(path,"rt") as f:
            data=json.load(f)
        mapping=data.get("aliases",{k:k for k in data["trees"]})
        assert set(mapping)<=set(branches)
        closed.update(k for k,v in mapping.items() if data["trees"][v] is not None)
    return dict(total=len(branches),closed=len(closed),open=sorted(set(branches)-closed))


if __name__=="__main__":
    data=tally(Path(sys.argv[1])) if len(sys.argv)==2 else coverage()
    print(json.dumps(data,sort_keys=True,indent=2))
