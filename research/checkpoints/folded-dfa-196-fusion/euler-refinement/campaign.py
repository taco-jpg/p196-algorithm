"""Search complete recency-tag transition tables with arithmetic refinements."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
EARLIER=HERE.parent/"factor-refinement"
sys.path.insert(0,str(EARLIER))
from ordered_search import prior_tables, jsonl, split
from direct_screen import screen
from suffix_search import check_proof, projection, seed_hints
from recency import emit, ranks


def search(args):
    args.work.mkdir(parents=True,exist_ok=True)
    path=args.base/f"filter{args.level}.dfa"
    source=projection(path)
    earlier=jsonl(EARLIER/f"results/order{args.level}.log")
    expected=jsonl(args.replay) if args.replay else None
    limit=len(expected) if expected is not None else args.rounds
    saved=EARLIER/"results"
    report=[saved/"witness2.json",saved/"witness-phase.json"]
    target=report+([args.evidence] if args.evidence else [])
    options=[]
    late=[]
    for k in (3,4,2):
        options.extend(ranks(source,report,k)[:4])
        if args.evidence:
            late.extend(ranks(source,target,k)[:4])
    assert len(options)>=2
    histories,sizes=prior_tables()
    for lev in (5,6):
        histories.update(r["sha256"] for r in jsonl(saved/f"order{lev}.log") if "sha256" in r)
    prefixes=set((saved/f"next-prefixes{args.level}.txt").read_text().splitlines())
    negatives=set(seed_hints(args.base,args.level))
    for row in earlier:
        for proof in row.get("direct_proofs", [row["proof"]] if "proof" in row else []):
            negatives.add(proof.split()[-1])
    matrix=args.work/"table.bin"
    hints=args.work/"hints"
    offset=0
    if args.extend:
        assert expected is None
        prior=jsonl(args.extend)
        for row in prior:
            assert row["prefixes"]==len(prefixes)
            if "sha256" in row:
                histories.add(row["sha256"])
            prefixes.update(row.get("isolated",[]))
            negatives.update(p.split()[-1] for p in row.get("direct_proofs",[row["proof"]] if "proof" in row else []))
        offset=len(prior)
    for i in range(offset,limit):
        marks=late[(i-args.late_from)%len(late)] if late and i>=args.late_from else options[i%len(options)]
        row=dict(round=i,markers=[list(p) for p in marks],prefixes=len(prefixes))
        n=emit(source,marks,prefixes,matrix,2500000)
        if n is None:
            row["status"]="STATE_LIMIT"
        else:
            assert matrix.stat().st_size==76*n
            with matrix.open("rb") as stream:
                stamp=hashlib.file_digest(stream,"sha256").hexdigest()
            row.update(states=n,sha256=stamp)
            if stamp in histories or n in sizes or n<=len(source)//19:
                row["status"]="DUPLICATE_OR_BASE"
            else:
                batch=args.batch if i>=args.late_from else 112
                direct,tested,truncated=screen(matrix,pairs=5,depth=65,limit=batch)
                row.update(tested=tested,cut=truncated)
                if direct:
                    row.update(status="REFUTED",direct_proofs=direct)
                elif expected is not None and not args.native:
                    row.update({k:v for k,v in expected[i].items() if k in ("status","proof")})
                else:
                    hints.write_text("".join(w+"\n" for w in sorted(negatives)))
                    try:
                        result=subprocess.check_output([args.engine,str(matrix),str(hints),"126","3000000"],
                                                       timeout=105,text=True)
                    except subprocess.TimeoutExpired:
                        row["status"]="TIMEOUT"
                    except subprocess.CalledProcessError as err:
                        if err.returncode!=-9:
                            raise
                        row["status"]="RESOURCE_LIMIT"
                    else:
                        head,*rest=result.splitlines()
                        if head.startswith("REFUTED "):
                            row.update(status="REFUTED",proof=head[8:])
                        else:
                            assert head in ("INCOMPLETE","EXACT_COMPLETION")
                            row["status"]=head
                            if head=="EXACT_COMPLETION":
                                (args.work/"candidate.dfa").write_text("\n".join(rest)+"\n")
            paths=row.get("direct_proofs",[row["proof"]] if "proof" in row else [])
            if paths:
                learned=set()
                for proof in paths:
                    check_proof({"status":"REFUTED","proof":proof},matrix)
                    learned.update(split(proof))
                    negatives.add(proof.split()[-1])
                added=learned-prefixes
                assert added and "" not in added
                prefixes.update(added)
                row["isolated"]=sorted(added)
            histories.add(stamp)
        if expected is not None:
            assert row==expected[i]
        print(json.dumps(row,separators=(",",":")),flush=True)
        if row["status"]=="EXACT_COMPLETION":
            break
    (args.work/"next-prefixes.txt").write_text("".join(w+"\n" for w in sorted(prefixes)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("work",type=Path)
    p.add_argument("engine")
    p.add_argument("level",type=int,choices=(5,6))
    p.add_argument("--rounds",type=int,default=8)
    p.add_argument("--replay",type=Path)
    p.add_argument("--native",action="store_true")
    p.add_argument("--extend",type=Path)
    p.add_argument("--evidence",type=Path)
    p.add_argument("--late-from",type=int,default=7)
    p.add_argument("--batch",type=int,default=112)
    search(p.parse_args())
