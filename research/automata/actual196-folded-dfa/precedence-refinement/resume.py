"""Increase the exact terminal-product cap for a saved incomplete table."""
import argparse
import hashlib
import json
from pathlib import Path

from search import (check_proof, emit, history, jsonl, length_register, native_completion,
                    path_proofs, projection)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("work",type=Path)
    p.add_argument("engine")
    p.add_argument("trace",type=Path)
    p.add_argument("round",type=int)
    p.add_argument("cap",type=int)
    a=p.parse_args()
    _,_,negatives,guards=history(a.base,6)
    rows=jsonl(a.trace)
    for row in rows[:a.round]:
        guards.update(row.get("pre_isolated",[]))
        guards.update(row.get("isolated",[]))
        negatives.update(w.split()[-1] for w in path_proofs(row))
    row=rows[a.round]
    assert row["round"]==a.round and row["status"]=="INCOMPLETE" and a.cap>3000000
    assert len(guards)==row["prefixes"]
    guards.update(row.get("pre_isolated",[]))
    a.work.mkdir(parents=True,exist_ok=True)
    matrix=a.work/"table.bin"
    table=projection(a.base/"filter6.dfa")
    marks=[tuple(x) for x in row["markers"]]
    n=emit(table,marks,guards,matrix,2500000,register=length_register(row["length_cutoff"]))
    with matrix.open("rb") as f:
        stamp=hashlib.file_digest(f,"sha256").hexdigest()
    assert n==row["states"] and stamp==row["sha256"]
    result=dict(round=a.round,sha256=stamp,cap=a.cap)
    native_completion(a,matrix,negatives,result,a.cap)
    for proof in path_proofs(result):
        check_proof({"status":"REFUTED","proof":proof},matrix)
    matrix.unlink()
    print(json.dumps(result,separators=(",",":")))


if __name__=="__main__":
    main()
