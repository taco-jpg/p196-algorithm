"""Confirm the recorded refutations directly in the observer semantics."""
import argparse
import json
from pathlib import Path

from search import history, jsonl, move_front, path_proofs, short_seed_guards, split
from check_recency import View
from suffix_search import actual, edge_path, fold, ordinary, projection, step


class PrecedenceView(View):
    def __init__(self, table, markers, guards, cutoff):
        super().__init__(table,markers,guards)
        self.cutoff=cutoff

    def cell(self, word):
        state,_,tail,guard,center=super().cell(word)
        tokens=edge_path(self.table,word)
        order=(1,2,3)
        for i in range(len(tokens)-self.length+1):
            event=self.markers.get(tuple(tokens[i:i+self.length]),0)
            order=move_front(order,event)
        return state,order,tail,guard,center,min(self.cutoff,len(tokens))


def check_path(view, proof):
    origin,offset,*path=proof.split()
    assert 0<=int(origin)<126 and 0<=int(offset)<=100 and path
    current=actual[int(origin)]
    for alias in path:
        assert view.cell(current)==view.cell(alias)
        current=fold(step(ordinary(alias)))
    n=ordinary(path[-1])
    for _ in range(int(offset)+1):
        n=step(n)
    assert str(n)==str(n)[::-1]


def check(base, level, trace, continuation, resume):
    table=projection(base/f"filter{level}.dfa")
    seen,sizes,_,guards=history(base,level)
    count=refuted=0
    rows=jsonl(trace)
    for index,row in enumerate(rows):
        assert row["round"]==index and row["prefixes"]==len(guards)
        pre_cut=set(row.get("pre_isolated",[]))
        assert not guards&pre_cut and "" not in pre_cut
        if "pre_isolated" in row:
            assert pre_cut==short_seed_guards(row["length_cutoff"])-guards
        guards.update(pre_cut)
        if resume and resume["round"]==index:
            assert resume["sha256"]==row["sha256"] and row["status"]=="INCOMPLETE"
            assert resume["cap"]>3000000
            if resume["status"]=="REFUTED":
                view=PrecedenceView(table,[tuple(p) for p in row["markers"]],guards,row["length_cutoff"])
                check_path(view,resume["proof"])
                count+=1
                refuted+=1
            else:
                assert resume["status"] in ("TIMEOUT","INCOMPLETE","RESOURCE_LIMIT")
        if row["status"] in ("STATE_LIMIT","DUPLICATE_OR_BASE","TIMEOUT","INCOMPLETE","RESOURCE_LIMIT"):
            assert not path_proofs(row) and "isolated" not in row
            if "sha256" in row:
                seen.add(row["sha256"])
            continue
        assert row["status"]=="REFUTED"
        refuted+=1
        assert row["sha256"] not in seen and row["states"] not in sizes
        assert len(table)//19<row["states"]<=2500000
        seen.add(row["sha256"])
        markers=[tuple(p) for p in row["markers"]]
        assert sorted(set(markers))==markers and len(markers)==3
        assert len({len(x) for x in markers})==1
        view=PrecedenceView(table,markers,guards,row.get("length_cutoff",0))
        learned=set()
        for proof in path_proofs(row):
            check_path(view,proof)
            learned.update(split(proof))
            count+=1
        assert sorted(learned-guards)==row["isolated"]
        guards.update(learned)
    assert sorted(guards)==continuation.read_text().splitlines()
    print(f"Depth {level}: {refuted}/{len(rows)} refutations, {count} exact arithmetic paths, "
          f"{len(guards)} retained prefix guards")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("level",type=int,choices=(5,6))
    p.add_argument("trace",type=Path)
    p.add_argument("continuation",type=Path)
    p.add_argument("--resume",type=Path)
    a=p.parse_args()
    check(a.base,a.level,a.trace,a.continuation,json.loads(a.resume.read_text()) if a.resume else None)
