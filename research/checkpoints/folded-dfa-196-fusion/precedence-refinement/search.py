"""Search DFA tables carrying the full recency order of three fixed factors."""
import argparse
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
EULER=HERE.parent/"euler-refinement"
FACTOR=HERE.parent/"factor-refinement"
sys.path[:0]=[str(EULER),str(FACTOR)]
from ordered_search import jsonl, prior_tables, split
from direct_screen import screen
from recency import emit, ranks
from suffix_search import actual, check_proof, edge_path, projection, seed_hints


def move_front(order, marker):
    if marker:
        return (marker,)+tuple(x for x in order if x!=marker)
    return order


ORDERS=tuple(permutations((1,2,3)))
REGISTER=tuple(tuple(ORDERS.index(move_front(order,event)) for event in range(4))
               for order in ORDERS)


def length_register(cutoff):
    return tuple(tuple(len(ORDERS)*min(length+1,cutoff)+j for j in advance)
                 for length in range(cutoff+1) for advance in REGISTER)


def rank_triples(table, reports, k):
    pool=[]
    for pair in ranks(table,reports,k)[:12]:
        for marker in pair:
            if marker not in pool:
                pool.append(marker)
    stats=[]
    for path in reports:
        for row in json.loads(path.read_text())["rows"]:
            if row["source"]==row["substitute"]:
                continue
            positions=[]
            for field in ("source","substitute"):
                tokens=edge_path(table,row[field])
                positions.append({tuple(tokens[i:i+k]):i for i in range(len(tokens)-k+1)})
            stats.append(positions)

    def priority(triple):
        separated=second=0
        for left,right in stats:
            a,b=(sorted(triple,key=lambda x:-pos.get(x,-1)) for pos in (left,right))
            if a!=b:
                separated+=1
                second+=a[0]==b[0]
        return -second,-separated,triple

    return sorted(combinations(sorted(pool),3),key=priority)


def history(base, level):
    hashes,sizes=prior_tables()
    negatives=set(seed_hints(base,level))
    for prefix,pattern in ((FACTOR,"order"),(EULER,"recency")):
        for lev in (5,6):
            for row in jsonl(prefix/f"results/{pattern}{lev}.log"):
                if "sha256" in row:
                    hashes.add(row["sha256"])
                if lev==level:
                    negatives.update(p.split()[-1] for p in path_proofs(row))
    prefix_file=EULER/f"results/next-prefixes{level}.txt"
    return hashes,sizes,negatives,set(prefix_file.read_text().splitlines())


def path_proofs(row):
    return row.get("direct_proofs",[row["proof"]] if "proof" in row else [])


def short_seed_guards(cutoff):
    """Isolate sampled actual words in the exact part of the length register."""
    return {word[:-1] for word in actual[:126] if 2<=len(word)<=cutoff}


def native_completion(args, matrix, negatives, result, product_cap=3000000):
    hints=args.work/"hints"
    hints.write_text("".join(w+"\n" for w in sorted(negatives)))
    try:
        lines=subprocess.check_output([args.engine,str(matrix),str(hints),"126",str(product_cap)],
                                      text=True,timeout=105).splitlines()
    except subprocess.TimeoutExpired:
        result["status"]="TIMEOUT"
        return
    except subprocess.CalledProcessError as err:
        if err.returncode!=-9:
            raise
        result["status"]="RESOURCE_LIMIT"
        return
    header,*rows=lines
    if header.startswith("REFUTED "):
        result.update(status="REFUTED",proof=header[8:])
    else:
        assert header in ("INCOMPLETE","EXACT_COMPLETION")
        result["status"]=header
        if header=="EXACT_COMPLETION":
            (args.work/"candidate.dfa").write_text("\n".join(rows)+"\n")


def search(args):
    table=projection(args.base/f"filter{args.level}.dfa")
    witnesses=[FACTOR/"results"/p for p in ("witness2.json","witness-phase.json")]
    witnesses.extend(EULER/"results"/p for p in
                     ("witness-phase.json","witness-phase3.json","witness-phase4.json"))
    candidates=[rank_triples(table,witnesses,k) for k in (2,3,4)]
    hashes,sizes,negatives,guards=history(args.base,args.level)
    expected=jsonl(args.replay) if args.replay else None
    prior=jsonl(args.extend) if args.extend else []
    for row in prior:
        assert row["prefixes"]==len(guards)
        guards.update(row.get("pre_isolated",[]))
        guards.update(row.get("isolated",[]))
        if "sha256" in row:
            hashes.add(row["sha256"])
        negatives.update(p.split()[-1] for p in path_proofs(row))
    rounds=len(prior)+len(expected) if expected is not None else args.rounds
    register=length_register(args.length_cutoff)
    args.work.mkdir(parents=True,exist_ok=True)
    matrix=args.work/"table.bin"
    for i in range(len(prior),rounds):
        choices=candidates[i%len(candidates)]
        markers=choices[i//len(candidates)]
        row=dict(round=i,markers=[list(m) for m in markers],prefixes=len(guards))
        if args.length_cutoff:
            row["length_cutoff"]=args.length_cutoff
        if args.pre_isolate:
            assert args.length_cutoff>=6
            cut=short_seed_guards(args.length_cutoff)-guards
            row["pre_isolated"]=sorted(cut)
            guards.update(cut)
        n=emit(table,markers,guards,matrix,2500000,register=register)
        if n is None:
            row["status"]="STATE_LIMIT"
        else:
            assert matrix.stat().st_size==76*n
            with matrix.open("rb") as f:
                stamp=hashlib.file_digest(f,"sha256").hexdigest()
            row.update(states=n,sha256=stamp)
            if stamp in hashes or n in sizes or n<=len(table)//19:
                row["status"]="DUPLICATE_OR_BASE"
            else:
                paths,tested,truncated=screen(matrix,pairs=5,depth=65,limit=args.batch)
                row.update(tested=tested,cut=truncated)
                if paths:
                    row.update(status="REFUTED",direct_proofs=paths)
                else:
                    native_completion(args,matrix,negatives,row)
            hashes.add(stamp)
            added=set()
            for proof in path_proofs(row):
                check_proof({"status":"REFUTED","proof":proof},matrix)
                added.update(split(proof))
                negatives.add(proof.split()[-1])
            if added:
                assert "" not in added and not added<=guards
                row["isolated"]=sorted(added-guards)
                guards.update(added)
        matrix.unlink()
        if expected is not None:
            assert row==expected[i-len(prior)]
        print(json.dumps(row,separators=(",",":")),flush=True)
        if row["status"]=="EXACT_COMPLETION":
            break
    (args.work/"next-prefixes.txt").write_text("".join(w+"\n" for w in sorted(guards)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("work",type=Path)
    p.add_argument("engine")
    p.add_argument("level",type=int,choices=(5,6))
    p.add_argument("--batch",type=int,default=768)
    p.add_argument("--rounds",type=int,default=6)
    p.add_argument("--length-cutoff",type=int,default=0,choices=range(8))
    p.add_argument("--pre-isolate",action="store_true")
    p.add_argument("--replay",type=Path)
    p.add_argument("--extend",type=Path)
    search(p.parse_args())
