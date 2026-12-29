"""Replay exact projected product cells without assigning numeric state IDs."""
import argparse
from pathlib import Path

from ordered_search import PARENT, jsonl, prior_tables, ranked_landmarks, split
from suffix_search import actual, fold, ordinary, projection, step, witnesses


def cell(table, landmarks, trie, word):
    q=k=0
    prefix=word[:-1]
    for ch in prefix:
        edge=19*q+ord(ch)-97
        if k<len(landmarks) and edge==landmarks[k]:
            k+=1
        q=table[edge]
    return q,k,prefix if prefix in trie else None,word[-1]


def check(base, archive, level, next_prefixes):
    table=projection(base/f"filter{level}.dfa")
    recipes=ranked_landmarks(table,level)
    known,sizes=prior_tables()
    remembered=[r["proof"] for r in jsonl(PARENT/"interior-refinement/results"/f"sticky{level}.log")
                if "proof" in r]
    isolated={p for proof in remembered for p in split(proof)}
    excluded={pair for proof in remembered for pair in witnesses(proof)}
    count=0
    for i,row in enumerate(jsonl(archive)):
        marks=recipes[(i//4)%len(recipes)]
        assert row["round"]==i and row["landmarks"]==list(marks)
        assert row["prefixes"]==len(isolated)
        trie={p[:i] for p in isolated for i in range(len(p)+1)}
        assert all(cell(table,marks,trie,a)!=cell(table,marks,trie,b) for a,b in excluded)
        if row["status"]!="REFUTED":
            assert row["status"]=="DUPLICATE_OR_BASE"
            assert row["sha256"] in known or row["states"] in sizes or row["states"]<=len(table)//19
            known.add(row["sha256"])
            continue
        assert row["sha256"] not in known and row["states"] not in sizes
        assert len(table)//19 < row["states"] <= 2200000
        known.add(row["sha256"])
        proofs=[row["proof"]] if "proof" in row else row["direct_proofs"]
        blocked=set()
        for proof in proofs:
            t,d,*path=proof.split()
            assert 0<=int(t)<126 and 0<=int(d)<=100 and path
            source=actual[int(t)]
            for word in path:
                assert cell(table,marks,trie,source)==cell(table,marks,trie,word)
                source=fold(step(ordinary(word)))
            n=ordinary(path[-1])
            for _ in range(int(d)+1):
                n=step(n)
            assert str(n)==str(n)[::-1]
            blocked.update(split(proof))
            excluded.update(witnesses(proof))
            count+=1
        learned=blocked-isolated
        assert learned and sorted(learned)==row["isolated"]
        isolated.update(learned)
    assert sorted(isolated)==next_prefixes.read_text().splitlines()
    print(f"Depth {level}: replayed {count} literal paths and checked {len(isolated)} retained prefixes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("archive",type=Path)
    p.add_argument("level",type=int,choices=(5,6))
    p.add_argument("next_prefixes",type=Path)
    a=p.parse_args()
    check(a.base,a.archive,a.level,a.next_prefixes)
