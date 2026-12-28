"""Conditional separations and exact path learning in the open 50-state cases."""
import argparse
import base64
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys
import zlib

HERE=Path(__file__).resolve().parent
for folder in ("sixth-state","congruence-search","sparse-products"):
    sys.path.insert(0,str(HERE.parent/folder))

from advance import inputs
from filter_refinement import lookup
from frontier import trace
from guards import actual,canonical,check_native,encode,fold,ordinary,rows,run,solve,step,verify_path
from search import ALPHABET,TrieFormula,select_paths
import discover


def cases():
    branches,arith=inputs()
    unresolved=json.loads((HERE.parent/"sparse-products/coverage.json").read_text())["open"]
    equivalent={}
    for label in unresolved:
        b,e=branches[label]
        key=tuple(sorted(b)),tuple(sorted(tuple(sorted(p)) for p in e))
        equivalent.setdefault(key,[]).append(label)
    records=[]
    for labels in sorted(equivalent.values()):
        b,e=branches[labels[0]]
        records.append((labels,b,e))
    return records,arith


def generate(basis,eqs,shared,limit):
    discover.initialize(shared)
    pool=list(dict.fromkeys(discover.active+
            json.loads((HERE.parent/"sixth-state/extra.json").read_text())+
            json.loads((HERE.parent/"sparse-products/extra-pool.json").read_text())))
    excluded={}
    try_size={}
    for p in pool:
        if p in basis or any(p in e for e in eqs):
            continue
        remaining=len(basis)
        impossible={}
        for q in basis:
            if proof:=discover.walk(eqs+((p,q),),560,47,last=190):
                impossible[q]=proof
                remaining-=1
        try_size[p]=remaining
        if remaining<=10:
            excluded[p]=impossible
    names=sorted(excluded,key=lambda p:(try_size[p],len(p),p))[:limit]
    cuts={f"{p}:{q}":v for p in names for q,v in excluded[p].items()}
    domains={p:set(basis)-set(excluded[p]) for p in names}
    for p,q in combinations(names,2):
        if domains[p] & domains[q]:
            if proof:=discover.walk(eqs+((p,q),),1600,55,last=190):
                cuts[f"{p}:{q}"]=proof
    return cuts


def make_formula(basis,eqs,cuts,arith,paths,terms):
    domain={p+x:list(range(len(basis))) for p in basis for x in ALPHABET}
    for w in set(domain)&set(basis):
        domain[w]=[basis.index(w)]
    form=TrieFormula(basis,domain)
    for p,q in eqs:
        form.equal(p,q)
    for k,proof in cuts.items():
        p,q=k.split(":")
        trace(proof,eqs+((p,q),),arith,190)
        left=form.prefix(p)
        right=form.prefix(q)
        for i in sorted(left.keys()&right.keys()):
            form.add(-left[i],-right[i])
    for w in actual[:terms]:
        form.imply(form.membership(w))
    for t,words in select_paths(paths):
        form.add_path(t,words)
    return form


def hypotheses(table,basis,eqs,cuts):
    pool=sorted({pair.split(":")[0] for pair in cuts}-set(basis),key=lambda p:(len(p),p))
    return eqs+tuple((p,basis[run(table,p+"A")[0]]) for p in pool)


def enforce_trace(formula,proof,basis,eqs,table,cuts,arith):
    reps = {p:i for i,p in enumerate(basis)}
    assumed = {tuple(sorted(e)) for e in eqs}
    options=hypotheses(table,basis,eqs,cuts)
    trace(proof,options,arith,190)
    literals=set()
    for op in proof[1]:
        if len(op)!=2 or tuple(sorted(op)) in assumed:
            continue
        a,b=op
        p,q=(b,a) if a in reps else (a,b)
        assert p not in reps and q in reps
        literals.add(-formula.prefix(p)[reps[q]])
    formula.imply(*sorted(literals))


def config_known(work,extra):
    known,paths=lookup(work)
    for folder in extra:
        for f in sorted(Path(folder).glob("*.json")):
            record=json.loads(f.read_text())
            table=record.get("transition")
            if table is not None:
                known.add(canonical(table)[0])
            r=f.with_suffix(".quotient")
            if r.exists():
                paths.update((t,tuple(w)) for t,w in rows(r.read_text()))
    return known,paths


def query(config,work,trial,mode,shared,native,solver,extra,additional,seconds):
    records,arith=cases()
    labels,basis,eqs=records[config["case"]]
    assert labels==config["labels"]
    filename=trial/"separations.json"
    if shared:
        source=encode(generate(basis,eqs,shared,config["pool"]))
        if filename.exists():
            assert filename.read_text()==source
        else:
            filename.write_text(source)
    cuts=json.loads(filename.read_text())
    if mode=="search" and config.get("joint"):
        discover.initialize(shared)
    known,paths=config_known(work,extra)
    formula=make_formula(basis,eqs,cuts,arith,paths,config["terms"])
    print("Histories",len(labels),"separations",len(cuts),"variables",formula.n,
          "clauses",len(formula.clauses),"known",len(known),flush=True)
    models=trial/"models"
    models.mkdir(exist_ok=True)
    rounds=config["rounds"]+additional
    for i in range(rounds):
        stem=models/f"{i:03}"
        filename=stem.with_suffix(".json")
        data=formula.dimacs()
        digest=hashlib.sha256(data).hexdigest()
        if filename.exists():
            model=json.loads(filename.read_text())
            assert model["cnf"]==digest
            a=zlib.decompress(base64.b64decode(model["assignment"]))
            table=formula.extract(a)
            assert table==model["transition"]
        elif mode=="search":
            result,a=solve(solver,trial,data,formula.n,config["seed"]+i,seconds or config["seconds"])
            if result!="MODEL":
                (trial/"next.cnf").write_bytes(data)
                print(result,i,formula.n,len(formula.clauses),digest,flush=True)
                return
            table=formula.extract(a)
            if canonical(table)[0] in known:
                (trial/"next.cnf").write_bytes(data)
                print("DUPLICATE",i,formula.n,len(formula.clauses),digest,flush=True)
                return
            model=dict(cnf=digest,assignment=base64.b64encode(zlib.compress(a)).decode(),
                       transition=table)
            if config.get("joint"):
                options=hypotheses(table,basis,eqs,cuts)
                model["joint"]=discover.walk(options,14000,68,last=190)
            stem.with_suffix(".quotient").write_text(check_native(native,table))
            filename.write_text(encode(model))
        else:
            (trial/"next.cnf").write_bytes(data)
            print("NEXT",i,formula.n,len(formula.clauses),digest,flush=True)
            return
        key=canonical(table)[0]
        assert len(key)==len(basis) and key not in known
        known.add(key)
        for p,q in eqs:
            assert run(table,p+"A")==run(table,q+"A")
        for irep,p in enumerate(basis):
            assert run(table,p+"A")[0]==irep
        report=stem.with_suffix(".quotient").read_text()
        if mode=="replay" and native:
            assert check_native(native,table)==report
        line,first,*_=report.splitlines()
        print(i,digest,line,flush=True)
        if first in ("INCOMPLETE","EXACT_COMPLETION"):
            print(first,flush=True)
            return
        witness=list(rows(report))
        assert witness
        before=len(formula.clauses)
        if model.get("joint") is not None:
            enforce_trace(formula,model["joint"],basis,eqs,table,cuts,arith)
        if config.get("joint"):
            print("joint trace",int(model.get("joint") is not None),flush=True)
        for t,words in witness:
            verify_path(table,actual,t,words,(fold,ordinary,run,step))
            formula.add_path(t,words)
        assert len(formula.clauses)>before
    data=formula.dimacs()
    (trial/"next.cnf").write_bytes(data)
    print("ROUND_LIMIT",rounds,formula.n,len(formula.clauses),
          hashlib.sha256(data).hexdigest(),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("search","replay"))
    parser.add_argument("work",type=Path)
    parser.add_argument("trial",type=Path)
    parser.add_argument("--shared")
    parser.add_argument("--native")
    parser.add_argument("--solver")
    parser.add_argument("--additional",type=int,default=0)
    parser.add_argument("--seconds",type=int)
    parser.add_argument("--history",nargs="*",default=[])
    args=parser.parse_args()
    config=json.loads((args.trial/"config.json").read_text())
    query(config,args.work,args.trial,args.mode,args.shared,args.native,args.solver,args.history,args.additional,args.seconds)
