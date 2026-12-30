"""Try an unresolved reset-register table with a new terminal-product bound."""
import argparse
import hashlib
import json
from pathlib import Path

from search_resets import (check_proof,emit_reset,inherited,jsonl,native_completion,
                           path_proofs,register,short_seed_guards)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("work",type=Path)
    p.add_argument("engine")
    p.add_argument("emitter")
    p.add_argument("trace",type=Path)
    p.add_argument("round",type=int)
    p.add_argument("cap",type=int)
    p.add_argument("--prior-hints",type=Path)
    a=p.parse_args()
    _,_,negatives,guards=inherited(a.base)
    rows=jsonl(a.trace)
    for row in rows[:a.round]:
        assert len(guards)==row["prefixes"]
        guards.update(row.get("pre_isolated",[]))
        guards.update(row.get("isolated",[]))
        negatives.update(w.split()[-1] for w in path_proofs(row))
    row=rows[a.round]
    assert row["round"]==a.round and row["status"] in ("INCOMPLETE","TIMEOUT","RESOURCE_LIMIT")
    assert len(guards)==row["prefixes"]
    cut=short_seed_guards(row["length_cutoff"])-guards
    assert sorted(cut)==row["pre_isolated"]
    guards.update(cut)
    a.work.mkdir(parents=True,exist_ok=True)
    matrix=a.work/"table.bin"
    marks=[tuple(x) for x in row["markers"]]
    n=emit_reset(a,marks,guards,matrix,register(row["length_cutoff"],row["mode"]))
    with matrix.open("rb") as f:
        stamp=hashlib.file_digest(f,"sha256").hexdigest()
    assert n==row["states"] and stamp==row["sha256"]
    result=dict(round=a.round,sha256=stamp,cap=a.cap)
    if a.prior_hints:
        added=set()
        for n in (10,11):
            previous=json.loads((a.prior_hints/f"prior-{n}.json").read_text())
            added.update(w.split()[-1] for w in path_proofs(previous))
        result["borrowed_hints"]=sorted(added)
        negatives.update(added)
    native_completion(a,matrix,negatives,result,a.cap)
    for proof in path_proofs(result):
        check_proof({"status":"REFUTED","proof":proof},matrix)
    matrix.unlink()
    print(json.dumps(result,separators=(",",":")))


if __name__=="__main__":
    main()
