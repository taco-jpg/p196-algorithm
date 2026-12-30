"""Encode shared runs on a prefix trie and learn exact arithmetic implications."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "sixth-state"))
import discover
from guards import Formula, actual, canonical, check_native, encode, fold, ordinary, rows, run, solve, step, verify_path
from revisit import pending

ALPHABET = "abcdefghijklmnopqrs"


def history(root, work):
    local = root / "sixth-state"
    return [
        root / "shortest-terminal-paths/models", root / "terminal-saturation/models",
        root / "transition-images/models", root / "power-refinement/models",
        root / "fifth-state/models", work / "lower", root / "parity-covers/covers",
        root / "fiber-covers/models", root / "letter-covers/models", root / "color-covers/models",
        root / "budget-covers/models", root / "prefix-covers/edges/models",
        root / "row-covers/edges/models", work / "rows", root / "anchored-covers/models",
        local / "models", local / "projected/models", local / "expanded/models",
        *[work / "history" / trial for trial in (
            "trie-58", "trie-typed", "trie-two", "trie-pair", "sparse-49")],
    ]


def prior(root, work):
    known, paths = set(), set()
    for folder in history(root, work):
        for file in sorted(folder.glob("*/*.json")):
            table = json.loads(file.read_text()).get("transition")
            if table is None:
                continue
            known.add(canonical(table)[0])
            report = file.with_suffix(".quotient")
            if report.is_file():
                for t, path in rows(report.read_text()):
                    paths.add((t, tuple(path)))
    return known, paths


def setup_constraints(reps, shared):
    discover.initialize(shared)
    # These necessary constraints depend only on the named states and arithmetic.
    options = {}
    for p in reps:
        for c in ALPHABET:
            w = p + c
            if w in reps:
                options[w] = [reps.index(w)]
            else:
                options[w] = [i for i, q in enumerate(reps)
                              if discover.walk(((w, q),),480,45) is None]
    return options


class TrieFormula(Formula):
    def __init__(self, reps, allowed):
        if any(not dest for dest in allowed.values()):
            raise ValueError("A representative extension has no destination")
        super().__init__(reps, allowed)
        self.reps = {w: i for i, w in enumerate(reps)}
        self.access = {"": {0: self.var()}}
        self.add(self.access[""][0])
        for w in reps:
            self.prefix(w)

    def prefix(self, word):
        if word not in self.access:
            before = self.prefix(word[:-1])
            x = ord(word[-1])-97
            states = [self.reps[word]] if word in self.reps else sorted(
                {j for i in before for j in self.edges[i,x]})
            values = {j:self.var() for j in states}
            self.access[word] = values
            self.add(*values.values())
            # Routing from exactly one parent state forces exactly one child.
            # At-most-one at the child also excludes unsupported assignments.
            last = None
            for j, v in values.items():
                if last is not None:
                    self.add(-last,-v)
                if j != states[-1]:
                    partial = self.var()
                    self.add(-v,partial)
                    if last is not None:
                        self.add(-last,partial)
                    last = partial
            for i, at in before.items():
                for j, edge in self.edges[i,x].items():
                    target = values.get(j)
                    self.add(-at,-edge,target) if target is not None else self.add(-at,-edge)
        return self.access[word]

    def membership(self, word):
        if word not in self.labels:
            self.labels[word] = out = self.var()
            z = ord(word[-1])-65
            for i, v in self.prefix(word[:-1]).items():
                bit = self.accept[i,z]
                self.add(-v,-out,bit)
                self.add(-v,out,-bit)
        return self.labels[word]

    def add_path(self, t, path):
        self.imply(self.membership(actual[t]))
        for w in path[:-1]:
            self.imply(-self.membership(w), self.membership(fold(step(ordinary(w)))))
        n = str(step(ordinary(path[-1])))
        assert n == n[::-1]
        self.imply(-self.membership(path[-1]))

    def equal(self, left, right):
        for i, v in self.prefix(left).items():
            other = self.prefix(right).get(i)
            self.add(-v,other) if other is not None else self.add(-v)


def filter_safety(formula):
    """Require accepting cells to pass the exact two-step safety filter."""
    reference = HERE.parent/"sixth-state/trie-two/filter2.dfa"
    lines = reference.read_text().splitlines()
    monitor = [list(map(int,row.split())) for row in lines[1:]]
    assert len(monitor) == int(lines[0]) == 36
    # Positive numbers with at least one pair cannot start at pair sum zero.
    starts = [monitor[0][x+1] for x in range(1,19)]
    reached = set(starts)
    todo = list(starts)
    for m in todo:
        for successor in monitor[m][1:]:
            if successor not in reached:
                reached.add(successor)
                todo.append(successor)
    reach = {(q,m):formula.var() for q in range(formula.k) for m in sorted(reached)}
    for x,m in enumerate(starts,start=1):
        for q,v in formula.edges[0,x].items():
            formula.add(-v,reach[q,m])
    for z in range(2,11):
        if not (monitor[0][0] >> z)&1:
            formula.add(-formula.accept[0,z])
    for (q,m),at in reach.items():
        mask,*destinations = monitor[m]
        for z in range(11):
            if not (mask >> z)&1:
                formula.add(-at,-formula.accept[q,z])
        for x,m_next in enumerate(destinations):
            for p,v in formula.edges[q,x].items():
                formula.add(-at,-v,reach[p,m_next])


def select_paths(paths):
    # Prefer short words and early forcing times when loading previous arithmetic.
    groups = {}
    for t, path in sorted(paths,key=lambda v:(len(v[1]),v[0],sum(map(len,v[1])),v[1])):
        key = t,len(path)
        if len(groups.get(key, [])) < 2 and t <= 36 and sum(map(len,path)) <= 20:
            groups.setdefault(key, []).append((t,path))
    return [p for key in groups for p in groups[key]][:84]


def run_trial(args):
    trial = Path(args.trial)
    work = Path(args.work)
    config = json.loads((trial / "config.json").read_text())
    reps, pairs = pending()[config["branch"]]
    reps = reps + config.get("extensions",[])
    assert reps[0] == "" and len(reps) == len(set(reps)) == config["states"]
    domains_file = trial / "domains.json"
    if args.shared:
        allowed = setup_constraints(reps,args.shared)
        data = encode(allowed)
        if domains_file.exists():
            assert data == domains_file.read_text()
        else:
            domains_file.write_text(data)
    else:
        allowed = json.loads(domains_file.read_text())
    if any(not values for values in allowed.values()):
        print("EMPTY_DOMAIN", [word for word, values in allowed.items() if not values])
        return
    known, paths = prior(HERE.parent, work)
    for earlier in args.history:
        for file in sorted(Path(earlier).glob("*.json")):
            model = json.loads(file.read_text()).get("transition")
            if model is not None:
                known.add(canonical(model)[0])
    formula = TrieFormula(reps,allowed)
    if config.get("filter_safety"):
        filter_safety(formula)
    for a, b in pairs:
        formula.equal(a,b)
    if config.get("separations"):
        from separations import read
        for pair in read(trial/"separations.json",config["branch"]):
            a,b = map(formula.prefix,pair.split(":"))
            for i in a.keys() & b.keys():
                formula.add(-a[i],-b[i])
    for w in actual[:config["actual_terms"]]:
        formula.imply(formula.membership(w))
    for t, path in select_paths(paths):
        assert len(path) and t < len(actual)
        for w in path:
            ordinary(w)
        formula.add_path(t,path)
    print("states",len(reps),"variables",formula.n,"clauses",len(formula.clauses),
          "known",len(known),flush=True)
    output = trial / "models"
    output.mkdir(exist_ok=True)
    tested = hits = 0
    for i in range(config["rounds"]+args.additional):
        filename = output / f"{i:03}.json"
        data = formula.dimacs()
        digest = hashlib.sha256(data).hexdigest()
        if filename.exists():
            model = json.loads(filename.read_text())
            assert model["cnf"] == digest
            table = formula.extract(zlib.decompress(base64.b64decode(model["assignment"])))
            assert table == model["transition"]
        elif args.mode == "search":
            status, assignment = solve(args.solver,trial,data,formula.n,
                                       config["seed"]+i,config["seconds"])
            if status != "MODEL":
                print(status,i,formula.n,len(formula.clauses),digest,flush=True)
                return
            table = formula.extract(assignment)
            model = dict(cnf=digest, transition=table, assignment=base64.b64encode(
                zlib.compress(assignment,9)).decode())
            if canonical(table)[0] in known:
                model["skip"] = True
            else:
                filename.with_suffix(".quotient").write_text(check_native(args.native,table))
            filename.write_text(encode(model))
        else:
            assert args.mode == "replay"
            print("NEXT",i,formula.n,len(formula.clauses),digest)
            return
        key = canonical(table)[0]
        assert len(key) == len(reps) and all(run(table,w+"A")[0]==i for i,w in enumerate(reps))
        if model.get("skip"):
            assert key in known
            formula.skip(table)
            continue
        assert key not in known
        known.add(key)
        report = filename.with_suffix(".quotient").read_text()
        if args.mode == "replay" and args.native:
            assert report == check_native(args.native,table)
        head, first, *_ = report.splitlines()
        if first in ("INCOMPLETE","EXACT_COMPLETION"):
            print(first,i,digest,flush=True)
            return
        assert head.endswith("complete 1")
        witnesses = list(rows(report))
        assert witnesses
        before = len(formula.clauses)
        for t, path in witnesses:
            verify_path(table,actual,t,path,(fold,ordinary,run,step))
            formula.add_path(t,path)
        assert len(formula.clauses) > before
        print(i,digest,head,flush=True)
        tested += 1
        hits += len(witnesses)
    final = formula.dimacs()
    (trial / "next.cnf").write_bytes(final)
    print("ROUND_LIMIT",tested,hits,formula.n,len(formula.clauses),hashlib.sha256(final).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("search","replay"))
    parser.add_argument("trial")
    parser.add_argument("work")
    parser.add_argument("--shared")
    parser.add_argument("--native")
    parser.add_argument("--solver")
    parser.add_argument("--history",nargs="*",default=[])
    parser.add_argument("--additional",type=int,default=0)
    run_trial(parser.parse_args())
