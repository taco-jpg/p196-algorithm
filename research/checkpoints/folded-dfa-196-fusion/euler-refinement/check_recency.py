"""Replay exact mark recency and prefix identities without materializing DFA rows."""
import argparse
from pathlib import Path

from campaign import EARLIER, prior_tables, ranks, jsonl, split
from suffix_search import actual, edge_path, fold, ordinary, projection, step


class View:
    def __init__(self, table, markers, prefixes):
        self.table=table
        self.markers={tuple(m):i for i,m in enumerate(markers,1)}
        self.length=len(markers[0])
        self.factor_prefixes={tuple(m[:j]) for m in markers for j in range(1,len(m)+1)}
        self.guards={p[:j] for p in prefixes for j in range(1,len(p)+1)}
        self.guards.add("")

    def cell(self, word):
        tokens=edge_path(self.table,word)
        end=self.table[tokens[-1]] if tokens else 0
        last=0
        k=self.length
        for i in range(0,len(tokens)-k+1):
            hit=self.markers.get(tuple(tokens[i:i+k]))
            if hit:
                last=hit
        tail=()
        for j in range(1,min(len(tokens),k)+1):
            suffix=tuple(tokens[-j:])
            if suffix in self.factor_prefixes:
                tail=suffix
        source=word[:-1]
        return end,last,tail,source if source in self.guards else None,word[-1]


def replay(base, trace, level, continuation, evidence):
    q=projection(base/f"filter{level}.dfa")
    records=jsonl(trace)
    saved=EARLIER/"results"
    reports=[saved/"witness2.json",saved/"witness-phase.json"]
    options=[p for k in (3,4,2) for p in ranks(q,reports,k)[:4]]
    late=[p for k in (3,4,2) for p in ranks(q,reports+[evidence],k)[:4]] if evidence else []
    known,sizes=prior_tables()
    for lev in (5,6):
        known.update(r["sha256"] for r in jsonl(saved/f"order{lev}.log") if "sha256" in r)
    prefixes=set((saved/f"next-prefixes{level}.txt").read_text().splitlines())
    count=0
    for i,row in enumerate(records):
        markers=late[(i-7)%len(late)] if late and i>=7 else options[i%len(options)]
        assert row["round"]==i and row["prefixes"]==len(prefixes)
        assert row["markers"]==[list(p) for p in markers]
        if row["status"]=="DUPLICATE_OR_BASE":
            assert row["sha256"] in known or row["states"] in sizes or row["states"]<=len(q)//19
            known.add(row["sha256"])
            continue
        assert row["status"]=="REFUTED"
        assert row["sha256"] not in known and row["states"] not in sizes
        assert len(q)//19 < row["states"] <= 2500000
        known.add(row["sha256"])
        model=View(q,markers,prefixes)
        cut=set()
        proofs=row["direct_proofs"] if "direct_proofs" in row else [row["proof"]]
        for proof in proofs:
            index,offset,*path=proof.split()
            assert 0<=int(index)<126 and 0<=int(offset)<=100 and path
            w=actual[int(index)]
            for substitute in path:
                assert model.cell(w)==model.cell(substitute)
                w=fold(step(ordinary(substitute)))
            n=ordinary(path[-1])
            for _ in range(int(offset)+1):
                n=step(n)
            assert str(n)==str(n)[::-1]
            cut.update(split(proof))
            count+=1
        assert sorted(cut-prefixes)==row["isolated"]
        prefixes.update(cut)
    assert sorted(prefixes)==continuation.read_text().splitlines()
    print(f"Depth {level}: {len(records)} recipes, {count} arithmetic paths, {len(prefixes)} guarded prefixes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("trace",type=Path)
    p.add_argument("level",type=int,choices=(5,6))
    p.add_argument("continuation",type=Path)
    p.add_argument("--evidence",type=Path)
    a=p.parse_args()
    replay(a.base,a.trace,a.level,a.continuation,a.evidence)
