"""Extend the checked 50-state cases with global safety and arithmetic cuts."""
import argparse
from array import array
from collections import deque
from itertools import islice
import hashlib
import json
from pathlib import Path
import sys
import subprocess
import zlib
import base64

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace-refinements"))
from prefix_sat import (actual, canonical, cases, config_known, encode, enforce_trace,
                        fold, make_formula, ordinary, rows, run, step,
                        verify_path, check_native)
from search import filter_safety


class PackedClauses:
    """Store signed literals and clause boundaries without per-literal objects."""
    def __init__(self, clauses):
        self.literals = array("i")
        self.count = 0
        for clause in clauses:
            self.append(clause)

    def append(self, clause):
        self.literals.extend(clause)
        self.literals.append(0)
        self.count += 1

    def __len__(self):
        return self.count

    def __iter__(self):
        clause = []
        for literal in self.literals:
            if literal:
                clause.append(literal)
            else:
                yield clause
                clause = []


def write_cnf(formula, target=None):
    """Return the canonical DIMACS digest, optionally saving the exact bytes."""
    chunks = iter(' '.join(map(str, clause)) + " 0\n" for clause in formula.clauses)
    header = f"p cnf {formula.n} {len(formula.clauses)}\n".encode("ascii")
    digest = hashlib.sha256(header)
    stream = target.open("wb") if target is not None else None
    if stream:
        stream.write(header)
    try:
        while lines := list(islice(chunks, 8192)):
            data = "".join(lines).encode("ascii")
            digest.update(data)
            if stream:
                stream.write(data)
    finally:
        if stream:
            stream.close()
    return digest.hexdigest()


def solve_file(solver, path, size, seed, seconds):
    job = subprocess.run([solver, "-q", "-t", str(seconds), "--seed="+str(seed), str(path)],
                         capture_output=True, text=True)
    if job.returncode in (0, 20, -9):
        return ("UNSAT" if job.returncode == 20 else "UNKNOWN"), None
    assert job.returncode == 10, (job.returncode, job.stderr)
    assignment = bytearray(size+1)
    for line in job.stdout.splitlines():
        if line.startswith("v "):
            for literal in map(int, line[2:].split()):
                if literal > 0:
                    assignment[literal] = 1
    return "MODEL", bytes(assignment)


def load_filter(path):
    with path.open() as stream:
        size = int(next(stream))
        monitor = [tuple(map(int, line.split())) for line in stream]
    assert len(monitor) == size and all(len(row) == 20 for row in monitor)
    return monitor


def factored_safety(formula):
    """Share a monitor destination before combining it with row choices."""
    monitor = load_filter(HERE.parent / "sixth-state" / "trie-two" / "filter2.dfa")
    starts = monitor[0][2:]
    reachable = set(starts)
    todo = list(starts)
    for m in todo:
        for nxt in monitor[m][1:]:
            if nxt not in reachable:
                reachable.add(nxt)
                todo.append(nxt)
    ms = sorted(reachable)
    reach = {(q,m):formula.var() for q in range(formula.k) for m in ms}
    for x, m in enumerate(starts, start=1):
        for q, literal in formula.edges[0,x].items():
            formula.add(-literal, reach[q,m])
    for z in range(2, 11):
        if not monitor[0][0] & (1 << z):
            formula.add(-formula.accept[0,z])
    for q in range(formula.k):
        for m in ms:
            for z in range(11):
                if not monitor[m][0] & (1 << z):
                    formula.add(-reach[q,m], -formula.accept[q,z])
        for x in range(19):
            image = {}
            for m in ms:
                nxt = monitor[m][x+1]
                if nxt not in image:
                    image[nxt] = formula.var()
                formula.add(-reach[q,m], image[nxt])
            for nxt, lit in image.items():
                for p, edge in formula.edges[q,x].items():
                    formula.add(-lit, -edge, reach[p,nxt])


def read_model(path, formula, digest):
    model = json.loads(path.read_text())
    assert model["cnf"] == digest
    assignment = zlib.decompress(base64.b64decode(model["assignment"]))
    assert formula.extract(assignment) == model["transition"]
    return model, assignment


def forbidden(monitor, table, masks):
    """Shortest forbidden word per accepted state/slot in the reachable product."""
    def add(key, prefix):
        if key not in prefixes:
            prefixes[key] = prefix
            todo.append(key)

    prefixes = {}
    todo = deque()
    for x in range(1, 19):
        add((table[0][x], monitor[0][x + 1]), chr(97 + x))
    blocked = {}
    for z in range(2, 11):
        if masks[0] & ~monitor[0][0] & (1 << z):
            blocked[0, z] = chr(65 + z)
    while todo:
        state, q = todo.popleft()
        p = prefixes[state, q]
        mask, *destinations = monitor[q]
        wrong = masks[state] & ~mask
        for z in range(11):
            if wrong & (1 << z):
                blocked.setdefault((state, z), p + chr(65 + z))
        for x, m in enumerate(destinations):
            add((table[state][x], m), p + chr(97 + x))
    return len(prefixes), sorted(blocked.values())


def cutoff(word):
    value = ordinary(word)
    for depth in range(1, 5):
        value = step(value)
        digits = str(value)
        if digits == digits[::-1]:
            return depth
    raise ValueError(f"Missing four-step arithmetic witness for {word}")


def mask_assignment(formula, assignment):
    return [sum(assignment[formula.accept[q, z]] << z for z in range(11))
            for q in range(formula.k)]


def ingest(formula, path, model, basis, eqs, cuts, arith):
    table = model["transition"]
    assert all(run(table, p+"A") == run(table, q+"A") for p, q in eqs)
    assert all(run(table, p+"A")[0] == i for i, p in enumerate(basis))
    if model.get("joint") is not None:
        enforce_trace(formula, model["joint"], basis, eqs, table, cuts, arith)
    report = path.with_suffix(".quotient").read_text()
    head, first, *_ = report.splitlines()
    if first in ("INCOMPLETE", "EXACT_COMPLETION"):
        return first
    proofs = list(rows(report))
    assert proofs and head.endswith("complete 1")
    for t, words in proofs:
        verify_path(table, actual, t, words, (fold, ordinary, run, step))
        formula.add_path(t, words)
    return head


def experiment(args):
    previous = [args.work / "prior" / f"prefix-{i}" for i in range(5)]
    records, arith = cases()
    labels, basis, eqs = records[args.case]
    source = previous[args.case]
    config = json.loads((source / "config.json").read_text())
    assert labels == config["labels"]
    cuts = json.loads((source / "separations.json").read_text())
    known, paths = config_known(args.work, [p / "models" for p in previous[:args.case]] if args.case >= 2 else [])
    formula = make_formula(basis, eqs, cuts, arith, paths, config["terms"])
    formula.clauses = PackedClauses(formula.clauses)
    for path in sorted((source / "models").glob("*.json")):
        digest = write_cnf(formula)
        model, _ = read_model(path, formula, digest)
        key = canonical(model["transition"])[0]
        assert key not in known
        known.add(key)
        assert ingest(formula, path, model, basis, eqs, cuts, arith).endswith("complete 1")
    baseline = write_cnf(formula)
    status = (args.work / "prior" / f"expected-{args.case}").read_text().splitlines()[-1]
    assert baseline == status.split()[-1]
    # Prior tables from other groups stay out of the new native search. The
    # necessary arithmetic formula is unaffected by this identity set.
    known, _ = config_known(args.work, [p / "models" for p in previous] + args.history)
    if args.safety == "eager":
        filter_safety(formula)
    else:
        factored_safety(formula)
    monitor = load_filter(args.work / "base" / "filter4.dfa")
    print("BASE", args.case, baseline, "known", len(known), flush=True)
    args.trial.mkdir(parents=True, exist_ok=True)
    models = args.trial / "models"
    models.mkdir(exist_ok=True)
    for i in range(args.rounds):
        path = models / f"{i:03}.json"
        cnf = args.trial / "next.cnf"
        digest = write_cnf(formula, None if path.exists() else cnf)
        if path.exists():
            model, assignment = read_model(path, formula, digest)
        elif args.mode == "search":
            status, assignment = solve_file(args.solver, cnf, formula.n, args.seed+i, args.seconds)
            if status != "MODEL":
                print(status, i, formula.n, len(formula.clauses), digest, flush=True)
                return
            table = formula.extract(assignment)
            duplicate = canonical(table)[0] in known
            if duplicate:
                print("DUPLICATE", i, formula.n, len(formula.clauses), digest, flush=True)
                return
            path.with_suffix(".quotient").write_text(check_native(args.native, table))
            model = {"cnf":digest, "transition":table, "duplicate":duplicate,
                     "assignment":base64.b64encode(zlib.compress(assignment)).decode("ascii")}
            path.write_text(encode(model))
        else:
            print("NEXT", i, formula.n, len(formula.clauses), digest, flush=True)
            return
        table = model["transition"]
        key = canonical(table)[0]
        duplicate = key in known
        assert duplicate == model["duplicate"]
        if duplicate:
            print("DUPLICATE", i, formula.n, len(formula.clauses), digest, flush=True)
            return
        if args.mode == "replay" and args.native:
            assert check_native(args.native, table) == path.with_suffix(".quotient").read_text()
        product, forbidden_words = forbidden(monitor, table, mask_assignment(formula, assignment))
        assert all(cutoff(w) for w in forbidden_words)
        head = ingest(formula, path, model, basis, eqs, cuts, arith)
        print(i, digest, "four-step product", product, "cuts", len(forbidden_words), head, flush=True)
        if head in ("EXACT_COMPLETION", "INCOMPLETE"):
            return
        for w in forbidden_words:
            formula.imply(-formula.membership(w))
        known.add(key)
    digest = write_cnf(formula, args.trial / "next.cnf")
    print("ROUND_LIMIT", args.rounds, formula.n, len(formula.clauses), digest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("search", "replay"))
    parser.add_argument("work", type=Path)
    parser.add_argument("trial", type=Path)
    parser.add_argument("case", type=int, choices=range(5))
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--seconds", type=int, default=65)
    parser.add_argument("--seed", type=int, default=26789)
    parser.add_argument("--safety", choices=("eager", "factored"), default="factored")
    parser.add_argument("--solver")
    parser.add_argument("--native")
    parser.add_argument("--history", type=Path, nargs="*", default=[])
    experiment(parser.parse_args())
