"""Generate complete projected products with persistent edge bits."""
import argparse
from collections import Counter
from itertools import combinations
import gzip
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "monitor-refinement"
sys.path.insert(0, str(OLD))
from suffix_search import edge_path, witnesses, projection, seed_hints, check_proof
from window_bound import orbit


def trials(table, level, prior):
    """Rank edge identifiers by separation counts on earlier arithmetic paths."""
    with gzip.open(OLD / f"suffix{level}/records.jsonl.gz", "rt") as stream:
        records = [json.loads(row) for row in stream]
    scores = [Counter(),Counter()]
    for record in records:
        for proof in record.get("proofs", [record["proof"]] if "proof" in record else []):
            for a,b in witnesses(proof):
                left, right = Counter(edge_path(table,a)), Counter(edge_path(table,b))
                scores[0].update(left.keys() ^ right.keys())
                scores[1].update(edge for edge in left.keys() | right.keys()
                                 if (left[edge]-right[edge])%2)
    for path in prior:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if "proof" not in row:
                continue
            for a,b in witnesses(row["proof"]):
                left,right = Counter(edge_path(table,a)),Counter(edge_path(table,b))
                for edge in left.keys() ^ right.keys():
                    scores[0][edge] += 100000
                for edge in left.keys() | right.keys():
                    if (left[edge]-right[edge])%2:
                        scores[1][edge] += 100000
    ranked = [sorted(c,key=lambda e:(-c[e],e)) for c in scores]
    for mode, edges in zip(("or","xor"),ranked):
        for start, n in [(0,1),(1,1),(2,1),(0,2),(1,2),(0,3)]:
            yield mode, edges[start:start+n]


def ordered_trials(table, archive):
    header,*records = archive.read_text().splitlines()
    actual = orbit(int(header.split()[0]))
    ranks = {"first":Counter(),"last":Counter()}
    for record in records:
        t, _, _, _, _, word = record.split()
        a,b = edge_path(table,actual[int(t)]),edge_path(table,word)
        assert Counter(a)==Counter(b)
        for mode, left, right in (("first",a,b),("last",a[::-1],b[::-1])):
            x = list(dict.fromkeys(left))
            y = {edge:i for i,edge in enumerate(dict.fromkeys(right))}
            ranks[mode].update(tuple(sorted((u,v))) for u,v in combinations(x,2) if y[u]>y[v])
    for mode, rank in ranks.items():
        for pair in sorted(rank,key=lambda p:(-rank[p],p))[:2]:
            yield mode,list(pair)


def campaign(args):
    base = args.root / "base"
    original = base / f"filter{args.level}.dfa"
    projected = projection(original)
    args.work.mkdir(parents=True, exist_ok=True)
    # Products with old canonical hashes or matching historical state
    # counts in differently serialized archives are skipped before checking.
    known = set()
    sizes = set()
    for path in sorted((HERE.parent / "trace-refinements").glob("*/records.jsonl")):
        for row in path.read_text().splitlines():
            known.add(json.loads(row)["sha256"])
    for level in (5,6):
        with gzip.open(OLD / f"suffix{level}/records.jsonl.gz","rt") as source:
            known.update(json.loads(row)["sha256"] for row in source)
    for path in sorted((HERE.parent / "sparse-products").glob("trial-*/models.jsonl.xz")):
        with lzma.open(path,"rt") as source:
            sizes.update(json.loads(row)[0]["states"] for row in source)
    hint_file, spec, binary = [args.work / name for name in ("hints","recipe","table.bin")]
    hints = set(seed_hints(base,args.level))
    expected = [json.loads(row) for row in args.replay.read_text().splitlines()] if args.replay else None
    for path in args.prior:
        known.update(r["sha256"] for r in map(json.loads,path.read_text().splitlines()) if "sha256" in r)
    recipes = ordered_trials(projected,args.order) if args.order else trials(projected,args.level,args.prior)
    for i, (operation, edges) in enumerate(recipes):
        if i >= (len(expected) if expected is not None else args.rounds):
            break
        limit = 2300000 if args.order else 1500000
        spec.write_text(f"{len(edges)} {limit} {operation}\n" +
                        "".join(f"{e} {b}\n" for b,e in enumerate(edges)))
        result = subprocess.check_output([args.engine,"emit",str(original),str(spec),str(binary)],text=True).strip()
        status = dict(round=i, mode=operation, edges=edges)
        if result == "STATE_LIMIT":
            status.update(result=result)
        else:
            n = int(result)
            with binary.open("rb") as stream:
                stamp = hashlib.file_digest(stream,"sha256").hexdigest()
            status.update(states=n,sha256=stamp)
            assert binary.stat().st_size == n*19*4
            if stamp in known or n in sizes or n<=len(projected)//19:
                status.update(result="DUPLICATE_OR_BASE")
            elif expected is not None and not args.native:
                status.update({k:v for k,v in expected[i].items() if k in ("result","proof")})
            else:
                hint_file.write_text("".join(w+"\n" for w in sorted(hints)))
                cmd = [args.engine,"check",str(original),str(spec),str(hint_file),"126","3000000"]
                try:
                    report = subprocess.check_output(cmd,timeout=110,text=True)
                except subprocess.TimeoutExpired:
                    status.update(result="TIMEOUT")
                else:
                    head,*lines = report.splitlines()
                    if head.startswith("REFUTED "):
                        status.update(result="REFUTED",proof=head[8:])
                    else:
                        assert head in ("EXACT_COMPLETION","INCOMPLETE","STATE_LIMIT")
                        status.update(result=head)
                        if head=="EXACT_COMPLETION":
                            (args.work / "candidate.dfa").write_text("\n".join(lines)+"\n")
            if "proof" in status:
                check_proof({"status":"REFUTED","proof":status["proof"]},binary)
                hints.add(status["proof"].split()[-1])
            known.add(stamp)
        if expected is not None:
            assert status == expected[i]
        print(json.dumps(status,separators=(",",":")),flush=True)
        if status["result"]=="EXACT_COMPLETION":
            break


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root",type=Path)
    cli.add_argument("work",type=Path)
    cli.add_argument("engine")
    cli.add_argument("level",type=int,choices=(5,6))
    cli.add_argument("--replay",type=Path)
    cli.add_argument("--native",action="store_true")
    cli.add_argument("--rounds",type=int,default=12)
    cli.add_argument("--prior",type=Path,nargs="*",default=[])
    cli.add_argument("--order",type=Path)
    campaign(cli.parse_args())
