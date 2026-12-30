"""Replay refutations by independently evaluating the folded acceptance cells."""
import argparse
from collections import defaultdict
import json
from pathlib import Path

from search_resets import inherited, jsonl, path_proofs, projection, short_seed_guards, split
from check import PrecedenceView, check_path, history
from suffix_search import edge_path


class ResetView(PrecedenceView):
    def __init__(self,table,markers,guards,cutoff,mode):
        super().__init__(table,markers,guards,cutoff)
        self.mode=mode

    def cell(self,word):
        tokens=edge_path(self.table,word)
        active=0
        for i in range(len(tokens)-self.length+1):
            marker=self.markers.get(tuple(tokens[i:i+self.length]))
            if marker==1:
                active=0
            elif marker==3:
                active=(active+1)%2 if self.mode=="parity" else min(active+1,2)
        return super().cell(word),active


def check_prior(base, records, data, table):
    _,_,_,guards=history(base,6)
    results={n:json.loads((data/f"prior-{n}.json").read_text()) for n in (10,11)}
    for i,row in enumerate(records):
        assert len(guards)==row["prefixes"]
        guards.update(row.get("pre_isolated",[]))
        if i in results:
            result=results[i]
            assert row["status"]=="INCOMPLETE" and result["sha256"]==row["sha256"]
            assert result["round"]==i and result["cap"]==12000000
            if result["status"]=="REFUTED":
                view=PrecedenceView(table,[tuple(x) for x in row["markers"]],guards,row["length_cutoff"])
                check_path(view,result["proof"])
            else:
                assert result["status"] in ("INCOMPLETE","TIMEOUT","RESOURCE_LIMIT")
        guards.update(row.get("isolated",[]))
    return sum(r["status"]=="REFUTED" for r in results.values())


def check_resets(base, data, table):
    hashes,sizes,_,guards=inherited(base)
    rows=jsonl(data/"reset.log")
    retries=defaultdict(list)
    for path in ("reset-resume.log","reset-hinted.log"):
        for row in jsonl(data/path):
            retries[row["round"]].append(row)
    previous=[json.loads((data/f"prior-{n}.json").read_text()) for n in (10,11)]
    borrowed=sorted({w.split()[-1] for row in previous for w in path_proofs(row)})
    refuted=paths=retried=0
    for i,row in enumerate(rows):
        assert i==row["round"] and len(guards)==row["prefixes"]
        markers=[tuple(x) for x in row["markers"]]
        assert len(set(markers))==3 and len({len(x) for x in markers})==1
        cutoff=row["length_cutoff"]
        assert row["mode"] in ("parity","bounded") and cutoff>=7
        new=set(row["pre_isolated"])
        assert new==short_seed_guards(cutoff)-guards
        guards.update(new)
        for retry in retries[i]:
            assert retry["sha256"]==row["sha256"]
            assert row["status"] in ("INCOMPLETE","TIMEOUT","RESOURCE_LIMIT")
            if "borrowed_hints" in retry:
                assert retry["borrowed_hints"]==borrowed
            if retry["status"]=="REFUTED":
                view=ResetView(table,markers,guards,cutoff,row["mode"])
                check_path(view,retry["proof"])
                retried+=1
                paths+=1
            else:
                assert retry["status"] in ("INCOMPLETE","TIMEOUT","RESOURCE_LIMIT")
        if row["status"]=="REFUTED":
            assert row["sha256"] not in hashes and row["states"] not in sizes
            view=ResetView(table,markers,guards,cutoff,row["mode"])
            added=set()
            for proof in path_proofs(row):
                check_path(view,proof)
                added.update(split(proof))
                paths+=1
            assert added and sorted(added-guards)==row["isolated"]
            guards.update(added)
            refuted+=1
        else:
            assert row["status"] in ("INCOMPLETE","TIMEOUT","RESOURCE_LIMIT","STATE_LIMIT","DUPLICATE_OR_BASE")
        if "sha256" in row:
            hashes.add(row["sha256"])
    assert sorted(guards)==(data/"next-prefixes.txt").read_text().splitlines()
    return refuted+retried,len(rows),paths


def verify_refined(data):
    paths=[json.loads((data/f"prior-{n}.json").read_text()) for n in (10,11)]
    paths.extend(jsonl(data/"reset-resume.log"))
    paths.extend(jsonl(data/"reset-hinted.log"))
    prefixes=set((data/"next-prefixes.txt").read_text().splitlines())
    for row in paths:
        for proof in path_proofs(row):
            prefixes.update(split(proof))
    assert sorted(prefixes)==(data/"refined-prefixes.txt").read_text().splitlines()


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("prior",type=Path)
    p.add_argument("data",type=Path)
    a=p.parse_args()
    table=projection(a.base/"filter6.dfa")
    old=check_prior(a.base,jsonl(a.prior),a.data,table)
    refuted,total,paths=check_resets(a.base,a.data,table)
    verify_refined(a.data)
    print(f"Previously incomplete tables: {old}/2 independently refuted")
    print(f"Reset-register tables: {refuted}/{total} independently refuted with {paths} exact paths")
