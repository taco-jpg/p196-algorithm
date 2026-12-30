"""Search new ordered registers that count marker hits since a distinct reset marker."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PRECEDENCE=HERE.parent/"precedence-refinement"
sys.path.insert(0,str(PRECEDENCE))
from search import (EULER,FACTOR,REGISTER,check_proof,history,jsonl,native_completion,
                    path_proofs,projection,rank_triples,screen,short_seed_guards,split)
from recency import automaton


def register(cutoff,mode):
    width=2 if mode=="parity" else 3

    def value(count,event):
        if event==1:
            return 0
        if event==3:
            return 1-count if mode=="parity" else min(count+1,2)
        return count

    return tuple(
        tuple((min(length+1,cutoff)*len(REGISTER)+advance[event])*width+value(count,event)
              for event in range(4))
        for length in range(cutoff+1) for advance in REGISTER for count in range(width)
    )


def inherited(base):
    seen,sizes,negatives,guards=history(base,6)
    for name in ("precedence6","precedence6-length","precedence6-cover","precedence6-cover7"):
        for row in jsonl(PRECEDENCE/f"results/{name}.log"):
            assert row["prefixes"]==len(guards)
            guards.update(row.get("pre_isolated",[]))
            guards.update(row.get("isolated",[]))
            if "sha256" in row:
                seen.add(row["sha256"])
            negatives.update(p.split()[-1] for p in path_proofs(row))
    assert guards==set((PRECEDENCE/"results/next-prefixes6.txt").read_text().splitlines())
    return seen,sizes,negatives,guards


def emit_reset(args,markers,guards,matrix,memory):
    graph=automaton(markers)
    recipe=args.work/"recipe.txt"
    with recipe.open("w") as out:
        print(len(memory),len(graph),file=out)
        for row in memory:
            print(*row,file=out)
        for row in graph:
            print(len(row),file=out)
            for token,(dest,event) in sorted(row.items()):
                print(token,dest,event,file=out)
        print(len(guards),file=out)
        for word in sorted(guards):
            print(word,file=out)
    status=subprocess.check_output([args.emitter,str(args.base/"filter6.dfa"),str(recipe),
                                    str(matrix),"2500000"],text=True).strip()
    return None if status=="STATE_LIMIT" else int(status)


def search(args):
    table=projection(args.base/"filter6.dfa")
    evidence=[FACTOR/"results"/p for p in ("witness2.json","witness-phase.json")]
    evidence.extend(EULER/"results"/p for p in
                    ("witness-phase.json","witness-phase3.json","witness-phase4.json"))
    ranks={k:rank_triples(table,evidence,k) for k in (2,3,4)}
    seen,sizes,negatives,guards=inherited(args.base)
    args.work.mkdir(parents=True,exist_ok=True)
    matrix=args.work/"table.bin"
    expected=jsonl(args.replay) if args.replay else None
    recipes=[(2,7,"parity"),(3,7,"bounded"),(4,8,"parity"),
             (2,8,"bounded"),(3,9,"parity"),(4,9,"bounded")]
    for i,(k,cutoff,mode) in enumerate(recipes[:len(expected) if expected is not None else args.rounds]):
        # Start beyond the triples already used by the uncoupled register.
        marks=list(ranks[k][4+i//3])
        if i%2:
            marks=marks[1:]+marks[:1]
        row=dict(round=i,markers=[list(m) for m in marks],prefixes=len(guards),
                 length_cutoff=cutoff,mode=mode,native_cap=args.cap)
        row["pre_isolated"]=sorted(short_seed_guards(cutoff)-guards)
        guards.update(row["pre_isolated"])
        count=emit_reset(args,marks,guards,matrix,register(cutoff,mode))
        if count is None:
            row["status"]="STATE_LIMIT"
        else:
            assert matrix.stat().st_size==76*count
            with matrix.open("rb") as f:
                stamp=hashlib.file_digest(f,"sha256").hexdigest()
            row.update(states=count,sha256=stamp)
            if stamp in seen or count in sizes or count<=len(table)//19:
                row["status"]="DUPLICATE_OR_BASE"
            else:
                paths,tested,cut=screen(matrix,pairs=5,depth=65,limit=768)
                row.update(tested=tested,cut=cut)
                if paths:
                    row.update(status="REFUTED",direct_proofs=paths)
                elif expected is not None:
                    row.update({k:v for k,v in expected[i].items() if k in ("status","proof")})
                else:
                    native_completion(args,matrix,negatives,row,args.cap)
            seen.add(stamp)
            additions=set()
            for proof in path_proofs(row):
                check_proof({"status":"REFUTED","proof":proof},matrix)
                additions.update(split(proof))
                negatives.add(proof.split()[-1])
            if additions:
                assert "" not in additions and not additions<=guards
                row["isolated"]=sorted(additions-guards)
                guards.update(additions)
        matrix.unlink()
        if expected is not None:
            assert row==expected[i]
        print(json.dumps(row,separators=(",",":")),flush=True)
        if row["status"]=="EXACT_COMPLETION":
            break
    (args.work/"next-prefixes.txt").write_text("".join(w+"\n" for w in sorted(guards)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("work",type=Path)
    p.add_argument("engine")
    p.add_argument("emitter")
    p.add_argument("--rounds",type=int,default=6,choices=range(1,7))
    p.add_argument("--cap",type=int,default=8000000)
    p.add_argument("--replay",type=Path)
    search(p.parse_args())
