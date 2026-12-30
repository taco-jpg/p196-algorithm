"""Refine deeper safety filters with reachable, selectively named fibers."""
import argparse
from collections import defaultdict
import hashlib
from itertools import accumulate, combinations
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
for folder in ("congruence-search","sixth-state","color-covers"):
    sys.path.insert(0,str(HERE.parent/folder))
from search import prior
from guards import actual, canonical, encode, fold, ordinary, rows, run, solve, step, verify_path
from capacities import check
from fiber_cliques import largest_clique
import discover


def check_native(executable,table,cap):
    payload=[str(len(table))]+["0 "+" ".join(map(str,row)) for row in table]
    return subprocess.run([executable,str(cap),"125"],text=True,
                          input="\n".join(payload)+"\n",capture_output=True,check=True).stdout


def filter_table(work,level):
    path = work/"base"/f"filter{level}.dfa"
    lines=path.read_text().splitlines()
    table=[tuple(map(int,line.split()[1:])) for line in lines[1:]]
    assert len(table)==int(lines[0]) and all(len(row)==19 for row in table)
    return canonical(table)[0]


def groups(table,shared,previous,spare,selective):
    """Name states by verified incompatibilities of literal prefixes."""
    discover.initialize(shared)
    literal={w[:i] for w in actual[:96] for i in range(len(w))}
    words=literal | {w[:-1] for _,path in previous for w in path if len(w)<=5}
    fibers=defaultdict(list)
    # Keep the pool small and independent of the proposed transition table.
    for w in sorted(words,key=lambda w:(w not in literal,len(w),w)):
        q=run(table,w+"A")[0]
        if q and len(fibers[q])<22:
            fibers[q].append(w)
    named={}
    for q,group in sorted(fibers.items()):
        graph=defaultdict(set)
        traces={}
        for a,b in combinations(sorted(group),2):
            if hit:=discover.walk(((a,b),),650,50):
                t,ops=hit
                code="".join("F" if move==["F"] else "L" if move==[a,b] else "R" for move in ops)
                graph[a].add(b)
                graph[b].add(a)
                traces[f"{a}:{b}"]=f"{t}:{code}"
        clique=largest_clique(graph)
        if len(clique)>1:
            named[q]={"prefixes":clique,"traces":{f"{a}:{b}":traces[f"{a}:{b}"]
                         for a,b in combinations(clique,2)}}
    active={run(table,w)[0] for w in actual} - {0}
    # Provide choices in output fibers of old forbidden paths whose cells
    # still coincide at every step in this deeper projection.
    for t,path in previous:
        u=actual[t]
        states=[]
        for v in path:
            if run(table,u)!=run(table,v):
                break
            if u!=v:
                states.append(run(table,u)[0])
            u=fold(step(ordinary(v)))
        else:
            active.update(q for q in states if q)
    result=dict(cliques=named,active=sorted(active),spare=spare)
    if selective:
        prefixes={w[:-1] for w in actual}
        prefixes.update(p for row in named.values() for p in row["prefixes"])
        for t,path in previous:
            u=actual[t]
            used=[]
            for v in path:
                if run(table,u)!=run(table,v):
                    break
                used.extend((u[:-1],v[:-1]))
                u=fold(step(ordinary(v)))
            else:
                prefixes.update(used)
        enabled=set()
        for p in prefixes:
            q=0
            for c in p:
                x=ord(c)-97
                enabled.add((q,x))
                q=table[q][x]
        result["enabled"]=sorted(enabled)
    return result


class SplitCover:
    def __init__(self,table,data):
        self.base=table
        self.widths=[1]*len(table)
        self.n=1
        self.cnf=[(1,)]
        self.variable_rows={}
        self.words={"":(0,(1,))}
        self.learned=set()
        self.diffs={}
        for index,row in sorted(data["cliques"].items(),key=lambda item:int(item[0])):
            q=int(index)
            names=row["prefixes"]
            assert q and names==sorted(set(names)) and len(names)>1
            assert all(run(table,w+"A")[0]==q for w in names)
            assert set(row["traces"])=={f"{a}:{b}" for a,b in combinations(names,2)}
            for pair,code in row["traces"].items():
                check(*pair.split(":"),code)
            self.widths[q]=len(names)
        for q in data["active"]:
            assert 0<q<len(table)
            self.widths[q]+=data["spare"]
        self.offsets=[0]+list(accumulate(self.widths))
        enabled=set(map(tuple,data["enabled"])) if "enabled" in data else None
        for q,row in enumerate(table):
            for x,dest in enumerate(row):
                if self.widths[dest]>1 and (enabled is None or (q,x) in enabled):
                    self.variable_rows[q,x]=[self.onehot(self.widths[dest]) for _ in range(self.widths[q])]
        for index,row in sorted(data["cliques"].items(),key=lambda item:int(item[0])):
            for i,w in enumerate(row["prefixes"]):
                q,labels=self.at(w)
                assert q==int(index)
                self.add(labels[i])

    def add(self,*lit):
        if 1 in lit:
            return
        self.cnf.append(tuple(x for x in lit if x!=-1))

    def var(self):
        self.n+=1
        return self.n

    def onehot(self,k):
        if k==1:
            return (1,)
        lits=tuple(self.var() for _ in range(k))
        self.add(*lits)
        for a,b in combinations(lits,2):
            self.add(-a,-b)
        return lits

    def at(self,w):
        if w not in self.words:
            q,parent=self.at(w[:-1])
            x=ord(w[-1])-97
            dest=self.base[q][x]
            if (q,x) not in self.variable_rows:
                labels=(1,)+(-1,)*(self.widths[dest]-1)
            else:
                labels=self.onehot(self.widths[dest])
                for flag,options in zip(parent,self.variable_rows[q,x],strict=True):
                    for v,r in zip(options,labels,strict=True):
                        self.add(-flag,-v,r)
            self.words[w]=(dest,labels)
        return self.words[w]

    def different(self,a,b):
        if a==b or len(a)==1:
            return -1
        pair=tuple(sorted((a,b)))
        if pair not in self.diffs:
            v=self.var()
            for x,y in zip(a,b,strict=True):
                self.add(-v,-x,-y)
            self.diffs[pair]=v
        return self.diffs[pair]

    def path(self,t,words):
        u=actual[t]
        eqs=set()
        for w in words:
            assert u[-1]==w[-1]
            if u!=w:
                p,q=sorted((u[:-1],w[:-1]))
                if run(self.base,u)!=run(self.base,w):
                    return False
                eqs.add((p,q))
            u=fold(step(ordinary(w)))
        n=str(step(ordinary(words[-1])))
        assert n==n[::-1]
        flags=set()
        for p,q in sorted(eqs):
            a,x=self.at(p)
            b,y=self.at(q)
            assert a==b
            flags.add(self.different(x,y))
        clause=tuple(sorted(flags-{-1}))
        if clause in self.learned:
            return False
        self.learned.add(clause)
        self.add(*clause)
        return True

    def dimacs(self):
        return (f"p cnf {self.n} {len(self.cnf)}\n"+
                "".join(" ".join(map(str,clause))+" 0\n" for clause in self.cnf)).encode()

    def from_assignment(self,values):
        assert len(values)==self.n+1 and set(values)<={0,1}
        assert all(any(values[abs(v)]==(v>0) for v in clause) for clause in self.cnf)
        return [next(i for i,v in enumerate(row) if values[v])
                for rows in self.variable_rows.values() for row in rows]

    def transition(self,choices):
        outputs={}
        flags=[]
        it=iter(choices)
        for k,rows in self.variable_rows.items():
            indexes=[]
            for row in rows:
                j=next(it)
                assert type(j) is int and 0<=j<len(row)
                indexes.append(j)
                flags.append(-row[j])
            outputs[k]=indexes
        assert next(it,None) is None
        table=[]
        for q,row in enumerate(self.base):
            for i in range(self.widths[q]):
                table.append(tuple(self.offsets[dest]+(outputs[q,x][i] if (q,x) in outputs else 0)
                                   for x,dest in enumerate(row)))
        return canonical(table)[0],flags


def lookup(work):
    known,paths=prior(HERE.parent,work)
    for folder in sorted((work/"last-trials").glob("*")):
        for f in sorted((folder/"models").glob("*.json")):
            row=json.loads(f.read_text())
            known.add(canonical(row["transition"])[0])
            path=f.with_suffix(".quotient")
            if path.is_file():
                paths.update((t,tuple(words)) for t,words in rows(path.read_text()))
    return known,paths


def transition_digest(table):
    digest=hashlib.sha256()
    for row in table:
        digest.update(encode(row).encode())
    return digest.hexdigest()


def experiment(args):
    work,trial=Path(args.work),Path(args.trial)
    config=json.loads((trial/"config.json").read_text())
    table=filter_table(work,config["level"])
    known,paths=lookup(work)
    known.add(table)
    for earlier in args.history:
        for f in sorted(Path(earlier).glob("*.json")):
            model=json.loads(f.read_text())
            known.add(canonical(model["transition"])[0])
            report=f.with_suffix(".quotient")
            if report.is_file():
                paths.update((t,tuple(words)) for t,words in rows(report.read_text()))
    desc=trial/"fibers.json"
    if args.shared:
        data=encode(groups(table,args.shared,paths,config["spare"],config.get("selective",False)))
        if desc.exists():
            assert desc.read_text()==data
        else:
            desc.write_text(data)
    cover=SplitCover(table,json.loads(desc.read_text()))
    for t,words in sorted(paths):
        cover.path(t,words)
    print("base",len(table),"allocated",sum(cover.widths),"variable rows",len(cover.variable_rows),
          "inherited cuts",len(cover.learned),"known",len(known),flush=True)
    out=trial/"models"
    out.mkdir(exist_ok=True)
    models=hits=0
    for i in range(config["rounds"]+args.additional):
        f=out/f"{i:03}.json"
        data=cover.dimacs()
        digest=hashlib.sha256(data).hexdigest()
        if f.exists():
            record=json.loads(f.read_text())
            assert record["cnf"]==digest
            choices=record["choice"]
            candidate,flags=cover.transition(choices)
            if "transition" in record:
                assert candidate==tuple(map(tuple,record["transition"]))
            else:
                assert record["states"]==len(candidate)
                assert record["transition_sha256"]==transition_digest(candidate)
                if args.restore:
                    record["transition"]=candidate
                    f.write_text(encode(record))
        elif args.mode=="search":
            status,values=solve(args.solver,trial,data,cover.n,config["seed"]+i,config["seconds"])
            if status!="MODEL":
                print(status,i,cover.n,len(cover.cnf),digest,flush=True)
                return
            choices=cover.from_assignment(values)
            candidate,flags=cover.transition(choices)
            record=dict(cnf=digest,choice=choices,transition=candidate)
            if candidate in known:
                record["skip"]=True
            else:
                f.with_suffix(".quotient").write_text(check_native(args.native,candidate,config.get("product_cap",1500000)))
            f.write_text(encode(record))
        else:
            (trial/"next.cnf").write_bytes(data)
            print("NEXT",i,cover.n,len(cover.cnf),digest)
            return
        cover.add(*flags)
        if record.get("skip"):
            assert candidate in known
            continue
        assert candidate not in known
        known.add(candidate)
        report=f.with_suffix(".quotient").read_text()
        if args.mode=="replay" and args.native:
            assert report==check_native(args.native,candidate,config.get("product_cap",1500000))
        header,first,*_=report.splitlines()
        print(i,len(candidate),digest,header,flush=True)
        if first in ("EXACT_COMPLETION","INCOMPLETE"):
            print(first,flush=True)
            return
        learned=0
        for t,words in rows(report):
            verify_path(candidate,actual,t,words,(fold,ordinary,run,step))
            learned+=cover.path(t,words)
            hits+=1
        models+=1
        print("new cuts",learned,flush=True)
    data=cover.dimacs()
    (trial/"next.cnf").write_bytes(data)
    print("ROUND_LIMIT",models,hits,cover.n,len(cover.cnf),hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("search","replay"))
    parser.add_argument("trial")
    parser.add_argument("work")
    parser.add_argument("--solver")
    parser.add_argument("--native")
    parser.add_argument("--shared")
    parser.add_argument("--history",nargs="*",default=[])
    parser.add_argument("--additional",type=int,default=0)
    parser.add_argument("--restore",action="store_true")
    experiment(parser.parse_args())
