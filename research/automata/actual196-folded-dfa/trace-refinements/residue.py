"""Construct full-state residue refinements and replay literal refutations."""
import argparse
from array import array
import hashlib
from itertools import product
import json
import lzma
import mmap
from pathlib import Path
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"sixth-state"))
from guards import actual, fold, ordinary, step

FILTERS=(5,6)
PREVIOUS=HERE.parent/"sparse-products"


def projection(path):
    with path.open() as f:
        size=int(next(f))
        table=array("I")
        for line in f:
            row=list(map(int,line.split()))
            assert len(row)==20 and all(0<=j<size for j in row[1:])
            table.extend(row[1:])
    assert len(table)==19*size
    return table


def inherited():
    hints=set()
    for name in ("4","5","5-adaptive"):
        with lzma.open(PREVIOUS/f"trial-{name}/models.jsonl.xz","rt") as f:
            for line in f:
                _,report=json.loads(line)
                if not report:
                    continue
                for row in report.splitlines()[1:]:
                    if row.startswith(("edges ","symbols ")):
                        hints.add(row.split()[-1])
    return hints


def visit_states(table, word, result):
    i=0
    for letter in word:
        i=table[19*i+ord(letter)-97]
        if i:
            result.add(i)


def equality_run(binary,word):
    q=0
    for c in word[:-1]:
        off=4*(q*19+ord(c)-97)
        q=struct.unpack_from("<I",binary,off)[0]
    return q,word[-1]


def check_proof(record, file):
    assert record["status"]=="REFUTED"
    t,d,*path=record["proof"].split()
    t,d=int(t),int(d)
    assert 0<=t<126 and 0<=d<=100 and path
    w=actual[t]
    with file.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as binary:
        for v in path:
            assert equality_run(binary,w)==equality_run(binary,v)
            w=fold(step(ordinary(v)))
    n=ordinary(path[-1])
    for _ in range(d+1):
        n=step(n)
    assert str(n)==str(n)[::-1]


def seed_hints(base,level):
    hints=inherited()
    # Include all saved single-substitution negatives from the archival
    # filter under refinement. Their decimal behavior is checked again.
    for line in (base/f"filter{level}.refutations").read_text().splitlines():
        hints.add(line.split()[-1])
    negative_words=sorted(hints)
    for w in negative_words:
        ordinary(w)
    return negative_words


def generate_negatives(pairs,depth):
    results=[]
    alphabet="abcdefghijklmnopqrs"
    for length in range(pairs+1):
        if not length:
            words=map(chr,range(67,76))
        else:
            words=(first+"".join(rest)+center
                   for first in alphabet[1:]
                   for rest in product(alphabet,repeat=length-1)
                   for center in "ABCDEFGHIJK")
        for w in words:
            n=ordinary(w)
            for d in range(depth+1):
                n=step(n)
                digits=str(n)
                if digits==digits[::-1]:
                    results.append((w,d))
                    break
    return results


def direct_collisions(table,negatives,terms):
    with table.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as binary:
        seeds={}
        for t,w in enumerate(actual[:terms]):
            seeds.setdefault(equality_run(binary,w),t)
        return [f"{seeds[key]} {d} {w}" for w,d in negatives
                if (key:=equality_run(binary,w)) in seeds]


def emitter(executable,base,recipe,temp):
    target=temp/"table.bin"
    n=int(subprocess.check_output([executable,"emit",str(base),str(recipe),str(target)]))
    assert target.stat().st_size==n*19*4
    with target.open("rb") as f:
        digest=hashlib.file_digest(f,"sha256").hexdigest()
    return n,digest,target


def launch(args):
    root=Path(args.work)
    root.mkdir(parents=True,exist_ok=True)
    base=Path(args.base)
    config=json.loads(Path(args.config).read_text())
    assert config["level"] in FILTERS
    original=base/f'filter{config["level"]}.dfa'
    q=projection(original)
    hints=seed_hints(base,config["level"])
    learned=set()
    negatives=generate_negatives(config["batch_pairs"],config["batch_depth"]) if config.get("batch_pairs") else []
    active=set()
    for w in actual[:config["terms"]]:
        visit_states(q,w[:-1],active)
    for w in hints:
        visit_states(q,w[:-1],active)
    out=Path(args.records)
    if args.mode=="replay":
        evidence=[json.loads(line) for line in out.read_text().splitlines()]
        assert len(evidence)<=len(config["recipes"])
    else:
        assert not out.exists()
        evidence=[]
    seen={json.loads(line)["sha256"] for path in args.history for line in Path(path).read_text().splitlines()}
    isolated=set(config.get("isolate",[]))
    for i,(colors,mode,bias) in enumerate(config["recipes"]):
        if args.mode=="replay" and i==len(evidence):
            break
        recipe=root/"recipe"
        cutoff=config.get("cutoffs",[0]*len(config["recipes"]))[i]
        text=f"{colors} {mode} {bias} {cutoff}\n"+"\n".join(map(str,sorted(active)))+"\n"
        if isolated:
            text+="-1\n"+"\n".join(sorted(isolated))+"\n"
        recipe.write_text(text)
        hfile=root/"hints"
        hfile.write_text("\n".join(sorted(set(hints)|learned))+"\n")
        n,digest,table=emitter(args.exe,original,recipe,root)
        record=dict(round=i,states=n,sha256=digest,active=len(active),hints=len(set(hints)|learned))
        if cutoff:
            record["cutoff"]=cutoff
        if "isolate" in config:
            record["isolated"]=len(isolated)
        if n<=len(q)//19 or digest in seen:
            record.update(status="SKIP")
        elif negatives and (hits:=direct_collisions(table,negatives,config["terms"])):
            record.update(status="BATCH_REFUTED",proofs=hits)
        elif args.mode=="replay" and not args.native:
            previous=evidence[i]
            record.update(status=previous["status"])
            if "proof" in previous:
                record["proof"]=previous["proof"]
        else:
            try:
                run=subprocess.run([args.exe,"check",str(original),str(recipe),str(hfile),
                                    str(config["terms"]),str(config["cap"])],
                                   timeout=config["seconds"],stdout=subprocess.PIPE,check=True)
            except subprocess.TimeoutExpired:
                record.update(status="TIMEOUT")
            else:
                head,*rest=run.stdout.decode().splitlines()
                if head.startswith("REFUTED "):
                    record.update(status="REFUTED",proof=head[8:])
                else:
                    assert head in ("INCOMPLETE","EXACT_COMPLETION")
                    record.update(status=head)
                    if head=="EXACT_COMPLETION":
                        (root/"candidate.dfa").write_text("\n".join(rest)+"\n")
        if args.mode=="replay":
            assert record==evidence[i]
        else:
            with out.open("a") as f:
                f.write(json.dumps(record,separators=(",",":"))+"\n")
        print(json.dumps(record,separators=(",",":")),flush=True)
        seen.add(digest)
        if record["status"]=="BATCH_REFUTED":
            for proof in record["proofs"]:
                check_proof({"status":"REFUTED","proof":proof},table)
                t,_,v=proof.split()
                assert actual[int(t)]!=v and v[:-1] and v[:-1] not in isolated
                visit_states(q,actual[int(t)][:-1],active)
                visit_states(q,v[:-1],active)
                learned.add(v)
            isolated.update(proof.split()[-1][:-1] for proof in record["proofs"])
        elif record["status"]=="REFUTED":
            check_proof(record,table)
            t,_,*path=record["proof"].split()
            w=actual[int(t)]
            changes=[]
            for v in path:
                if w!=v:
                    changes.append(v[:-1])
                visit_states(q,w[:-1],active)
                visit_states(q,v[:-1],active)
                w=fold(step(ordinary(v)))
            learned.add(path[-1])
            if "isolate" in config:
                # Keep all earlier trie prefixes. Giving a prefix
                # its own trie state breaks this exact substitution forever.
                assert changes and changes[-1] and changes[-1] not in isolated
                isolated.add(changes[-1])
        elif record["status"] in ("INCOMPLETE","EXACT_COMPLETION","TIMEOUT") and (record["status"]=="EXACT_COMPLETION" or "isolate" in config):
            return


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("search","replay"))
    parser.add_argument("config")
    parser.add_argument("records")
    parser.add_argument("work")
    parser.add_argument("base")
    parser.add_argument("exe")
    parser.add_argument("--native",action="store_true")
    parser.add_argument("--history",nargs="*",default=[])
    launch(parser.parse_args())
