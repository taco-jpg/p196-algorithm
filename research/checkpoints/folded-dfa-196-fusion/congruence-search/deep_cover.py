"""Synthesize nonuniform refinements of the archived three-step safety filter."""
import argparse
from collections import defaultdict
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

from search import HERE, actual, canonical, check_native, discover, encode, fold, ordinary, prior, rows, run, solve, step, verify_path
from capacities import check

for folder in ("budget-covers","fiber-covers","color-covers"):
    sys.path.insert(0,str(HERE.parent/folder))
from budget_cover import cover_type
from permutation_cover import PermutationCover
from fiber_cliques import largest_clique
from letter_cover import cover_class


def read_filter(work):
    path = work/"base/filter3.dfa"
    lines = path.read_text().splitlines()
    transitions = [list(map(int,line.split()[1:])) for line in lines[1:]]
    assert len(transitions)==int(lines[0])==523
    return canonical(transitions)[0]


def name_fibers(table,shared):
    discover.initialize(shared)
    words = sorted({w[:i] for w in actual[:96] for i in range(len(w))})
    fibers = defaultdict(list)
    for w in words:
        fibers[run(table,w+"A")[0]].append(w)
    result = {}
    for q, pool in sorted(fibers.items()):
        graph = defaultdict(set)
        proofs = {}
        for a,b in combinations(pool,2):
            evidence = discover.walk(((a,b),),650,50)
            if evidence:
                graph[a].add(b)
                graph[b].add(a)
                t, sections = evidence
                moves = "".join("F" if z==["F"] else "L" if z==[a,b] else "R" for z in sections)
                proofs[a+":"+b] = f"{t}:{moves}"
        clique = largest_clique(graph)
        if len(clique)>1:
            result[str(q)] = {"names":clique,
                             "proofs":{a+":"+b:proofs[a+":"+b] for a,b in combinations(clique,2)}}
    return result


def build(table,cliques,spare,full_paths):
    widths = [1]*len(table)
    for q,row in sorted(cliques.items(),key=lambda x:int(x[0])):
        q = int(q)
        words = row["names"]
        assert words==sorted(set(words)) and len(words)>1 and q!=0
        widths[q] = len(words)
        assert all(run(table,w+"A")[0]==q for w in words)
        assert set(row["proofs"])=={a+":"+b for a,b in combinations(words,2)}
        for pair,proof in row["proofs"].items():
            check(*pair.split(":"),proof)
    # Spare slots are assigned to fibers seen on the real orbit.
    for q in sorted({run(table,w)[0] for w in actual}):
        if q!=0:
            widths[q] += spare
    parent = cover_class(PermutationCover,(),()) if full_paths else PermutationCover
    cover = cover_type(parent)(table,widths,0,canonical,fold,ordinary,step)
    for q,row in sorted(cliques.items(),key=lambda x:int(x[0])):
        for slot,w in enumerate(row["names"]):
            cell,labels = cover.at(w)
            assert cell==int(q)
            cover.add(labels[slot])
    return cover


def query(args):
    work,trial = Path(args.work),Path(args.trial)
    table = read_filter(work)
    known,previous = prior(HERE.parent,work)
    known.add(table)
    for folder in args.history:
        for file in Path(folder).glob("*.json"):
            record = json.loads(file.read_text())
            if "transition" in record:
                known.add(canonical(record["transition"])[0])
    config = json.loads((trial/"config.json").read_text())
    data_file = trial/"cliques.json"
    if args.shared:
        data = encode(name_fibers(table,args.shared))
        if data_file.exists():
            assert data_file.read_text()==data
        else:
            data_file.write_text(data)
    cliques = json.loads(data_file.read_text())
    cover = build(table,cliques,config["spare"],config.get("full_paths",False))
    if config.get("full_paths"):
        for folder in args.history:
            for report in sorted(Path(folder).glob("*.quotient")):
                text = report.read_text()
                if "INCOMPLETE" not in text and "EXACT_COMPLETION" not in text:
                    previous.update((t,tuple(path)) for t,path in rows(text))
    for t,path in sorted(previous):
        cover.exclude_path(t,path,actual)
    print("base",len(table),"slots",sum(cover.widths),"cliques",len(cliques),
          "inherited cuts",len(cover.cuts),"known",len(known),flush=True)
    output = trial/"models"
    output.mkdir(exist_ok=True)
    checked = count = 0
    for i in range(config["rounds"]+args.additional):
        stem = output/f"{i:03}"
        data = cover.dimacs()
        digest = hashlib.sha256(data).hexdigest()
        file = stem.with_suffix(".json")
        if file.exists():
            record = json.loads(file.read_text())
            assert record["cnf"]==digest
            choices = record["choice"]
        elif args.mode=="search":
            result,assignment = solve(args.solver,trial,data,cover.n,config["seed"]+i,config["seconds"])
            if result!="MODEL":
                print(result,i,cover.n,len(cover.cnf),digest,flush=True)
                return
            assert all(any(assignment[abs(v)]==(v>0) for v in clause) for clause in cover.cnf)
            choices = []
            for options in cover.rows.values():
                selected, = (j for j,v in enumerate(options) if assignment[v])
                choices.append(selected)
            candidate = cover.assign(choices,canonical)
            record = dict(cnf=digest,choice=choices,transition=candidate)
            if candidate in known:
                record["skip"] = True
            else:
                stem.with_suffix(".quotient").write_text(check_native(args.native,candidate))
            file.write_text(encode(record))
        else:
            print("NEXT",i,cover.n,len(cover.cnf),digest)
            return
        assert len(choices)==len(cover.rows)
        assert all(type(j) is int and 0<=j<len(opts)
                   for j,opts in zip(choices,cover.rows.values()))
        candidate = cover.assign(choices,canonical)
        assert candidate==tuple(map(tuple,record["transition"]))
        cover.exclude_assignment(choices)
        if record.get("skip"):
            assert candidate in known
            continue
        assert candidate not in known
        known.add(candidate)
        report = stem.with_suffix(".quotient").read_text()
        if args.mode=="replay" and args.native:
            assert report==check_native(args.native,candidate)
        head, first, *_ = report.splitlines()
        print(i,len(candidate),digest,head,flush=True)
        if first in ("EXACT_COMPLETION","INCOMPLETE"):
            print(first,flush=True)
            return
        paths = list(rows(report))
        assert paths
        additions = 0
        for t,path in paths:
            verify_path(candidate,actual,t,path,(fold,ordinary,run,step))
            additions += cover.exclude_path(t,path,actual)
        print("new prefix cuts",additions,flush=True)
        checked += 1
        count += len(paths)
    data = cover.dimacs()
    (trial/"next.cnf").write_bytes(data)
    print("ROUND_LIMIT",checked,count,cover.n,len(cover.cnf),hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("search","replay"))
    parser.add_argument("trial")
    parser.add_argument("work")
    parser.add_argument("--shared")
    parser.add_argument("--solver")
    parser.add_argument("--native")
    parser.add_argument("--history",nargs="*",default=[])
    parser.add_argument("--additional",type=int,default=0)
    query(parser.parse_args())
