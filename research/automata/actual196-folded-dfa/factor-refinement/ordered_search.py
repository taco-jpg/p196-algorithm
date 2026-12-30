"""Refine a projected filter by ordered landmarks and checked prefix splits."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import lzma
import mmap
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT / "monitor-refinement"))
from suffix_search import check_proof, edge_path, equality_run, projection, seed_hints, witnesses
from window_bound import orbit
from direct_screen import screen
from emit_ordered import emit


def jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def prior_tables():
    hashes = set()
    sizes = set()
    for path in (PARENT / "trace-refinements").glob("*/records.jsonl"):
        hashes.update(row["sha256"] for row in jsonl(path))
    for path in (PARENT / "monitor-refinement").glob("suffix*/records.jsonl.gz"):
        with gzip.open(path,"rt") as f:
            hashes.update(json.loads(row)["sha256"] for row in f)
    for path in (PARENT / "interior-refinement/results").glob("*[56]*.log"):
        if path.stem.startswith(("sticky","ordered")):
            hashes.update(row["sha256"] for row in jsonl(path) if "sha256" in row)
    for path in (PARENT / "sparse-products").glob("trial-*/models.jsonl.xz"):
        with lzma.open(path,"rt") as f:
            sizes.update(json.loads(line)[0]["states"] for line in f)
    return hashes,sizes


def ordered_pairs(path):
    """All ordered length-two subsequences that occur in an edge path."""
    seen = set()
    result = set()
    for b in path:
        result.update((a,b) for a in seen)
        seen.add(b)
    return result


def ranked_landmarks(table, level):
    report = PARENT / "interior-refinement/results" / ("short-loop6.log" if level==6 else "cycle5.log")
    header,*records = report.read_text().splitlines()
    actual = orbit(int(header.split()[0]))
    ranks = Counter()
    for record in records:
        t, _, _, _, _, word = record.split()
        x,y = edge_path(table,actual[int(t)]),edge_path(table,word)
        ranks.update(ordered_pairs(x)^ordered_pairs(y))
    return sorted(ranks,key=lambda p:(-ranks[p],p))


def split(proof):
    return {b[:-1] or a[:-1] for a,b in witnesses(proof)}


def campaign(args):
    args.work.mkdir(parents=True,exist_ok=True)
    base = args.base / f"filter{args.level}.dfa"
    projected = projection(base)
    base_states=len(projected)//19
    recipes = ranked_landmarks(projected,args.level)
    earlier = PARENT / "interior-refinement/results" / f"sticky{args.level}.log"
    remembered = [r["proof"] for r in jsonl(earlier) if "proof" in r]
    exact_prefixes = {p for proof in remembered for p in split(proof)}
    hints = set(seed_hints(args.base,args.level))
    hints.update(proof.split()[-1] for proof in remembered)
    known, old_sizes = prior_tables()
    recipe = args.work/"recipe.txt"
    hint_file = args.work/"hints.txt"
    matrix = args.work/"table.bin"
    expected = jsonl(args.replay) if args.replay else None
    limit = len(expected) if expected is not None else args.rounds
    exclusions={pair for proof in remembered for pair in witnesses(proof)}
    offset=0
    if args.extend:
        assert expected is None
        prior=jsonl(args.extend)
        for r in prior:
            assert r["prefixes"]==len(exact_prefixes) and r["status"]=="REFUTED"
            paths=[r["proof"]] if "proof" in r else r["direct_proofs"]
            assert sorted(set().union(*(split(p) for p in paths))-exact_prefixes)==r["isolated"]
            exact_prefixes.update(r["isolated"])
            hints.update(p.split()[-1] for p in paths)
            exclusions.update(pair for proof in paths for pair in witnesses(proof))
            known.add(r["sha256"])
        offset=len(prior)
    for i in range(offset,limit):
        landmarks = recipes[(i//4) % len(recipes)]
        recipe.write_text(f"{len(landmarks)} 2200000\n"+
            " ".join(map(str,landmarks))+"\n"+
            "".join(word+"\n" for word in sorted(exact_prefixes)))
        row = dict(round=i,landmarks=landmarks,prefixes=len(exact_prefixes))
        count=emit(projected,landmarks,exact_prefixes,matrix,2200000)
        state_count = "STATE_LIMIT" if count is None else str(count)
        if state_count == "STATE_LIMIT":
            row["status"]="STATE_LIMIT"
        else:
            n=int(state_count)
            assert matrix.stat().st_size==n*19*4
            with matrix.open("rb") as stream:
                stamp=hashlib.file_digest(stream,"sha256").hexdigest()
            row.update(states=n,sha256=stamp)
            with matrix.open("rb") as file, mmap.mmap(file.fileno(),0,access=mmap.ACCESS_READ) as data:
                assert all(equality_run(data,a)!=equality_run(data,b) for a,b in exclusions)
            if stamp in known or n in old_sizes or n<=base_states:
                row["status"]="DUPLICATE_OR_BASE"
            else:
                if i>=args.screen_from:
                    proofs,count,truncated=screen(matrix)
                    row.update(direct_tested=count,direct_truncated=truncated)
                    if proofs:
                        row.update(status="REFUTED",direct_proofs=proofs)
                if "status" not in row:
                    if expected is not None and not args.native:
                        row.update({k:v for k,v in expected[i].items() if k in ("status","proof")})
                    else:
                        hint_file.write_text("".join(w+"\n" for w in sorted(hints)))
                        cmd=[args.engine,"check",str(base),str(recipe),str(hint_file),"126","3000000"]
                        try:
                            report=subprocess.check_output(cmd,timeout=100,text=True)
                        except subprocess.TimeoutExpired:
                            row["status"]="TIMEOUT"
                        except subprocess.CalledProcessError as err:
                            if err.returncode!=-9:
                                raise
                            row["status"]="RESOURCE_LIMIT"
                        else:
                            head,*rest=report.splitlines()
                            if head.startswith("REFUTED "):
                                row.update(status="REFUTED",proof=head[8:])
                            else:
                                assert head in ("EXACT_COMPLETION","INCOMPLETE","STATE_LIMIT")
                                row["status"]=head
                                if head=="EXACT_COMPLETION":
                                    (args.work/"candidate.dfa").write_text("\n".join(rest)+"\n")
            paths=[row["proof"]] if "proof" in row else row.get("direct_proofs",[])
            if paths:
                added=set()
                for proof in paths:
                    check_proof({"status":"REFUTED","proof":proof},matrix)
                    added.update(split(proof))
                    exclusions.update(witnesses(proof))
                    hints.add(proof.split()[-1])
                added-=exact_prefixes
                assert added and "" not in added
                exact_prefixes.update(added)
                row["isolated"]=sorted(added)
            known.add(stamp)
        if expected is not None:
            assert row==expected[i]
        print(json.dumps(row,separators=(",",":")),flush=True)
        if row["status"] in ("EXACT_COMPLETION","RESOURCE_LIMIT","INCOMPLETE","TIMEOUT"):
            break
    (args.work/"next-prefixes.txt").write_text("".join(w+"\n" for w in sorted(exact_prefixes)))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base",type=Path)
    parser.add_argument("work",type=Path)
    parser.add_argument("engine")
    parser.add_argument("level",type=int,choices=(5,6))
    parser.add_argument("--rounds",type=int,default=16)
    parser.add_argument("--replay",type=Path)
    parser.add_argument("--native",action="store_true")
    parser.add_argument("--screen-from",type=int,default=999999)
    parser.add_argument("--extend",type=Path)
    campaign(parser.parse_args())
