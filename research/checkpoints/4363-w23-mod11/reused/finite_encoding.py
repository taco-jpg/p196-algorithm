"""Exact finite-relation CNF adapted from 3543/cap_sat/solve_caps.py.
Credited source SHA151ca08cc91be2ebc59a9e675d9dadef76e0b47a40caec3322eedb3d424cb727.
Infer functional input arity from each frozen relation; preserve repeated
physical variable IDs. Untrusted candidate producer, not a Lean proof.
"""
from itertools import product
from pathlib import Path
import sys
RUNTIME = Path('/workspace/scratch/3543b220ba5b/runtime_python')
sys.path.insert(0, str(RUNTIME))
from pysat.formula import CNF
from pysat.card import CardEnc, EncType

def values(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit

def functional_arity(rows):
    assert rows and len(set(map(tuple, rows))) == len(rows)
    size = len(rows[0])
    assert all(len(row) == size for row in rows)
    return next(k for k in range(size+1)
                if len({tuple(row[:k]) for row in rows}) == len(rows))

class Encoding:
    def __init__(self, model, clause_sink=None):
        self.model, self.cnf = model, CNF()
        self.clause_sink, self.clause_count = clause_sink, 0
        self.lits, self.nv, self.arities = [], 0, {}
        for mask in model.dom:
            row = {}
            for x in values(mask):
                self.nv += 1
                row[x] = self.nv
            self.lits.append(row)
        for row in self.lits:
            lits = list(row.values())
            if len(lits) <= 6:
                self.add(lits)
                for i, a in enumerate(lits):
                    for b in lits[i+1:]: self.add([-a, -b])
            else:
                card = CardEnc.equals(lits=lits, bound=1, top_id=self.nv,
                                      encoding=EncType.seqcounter)
                self.nv = card.nv
                for clause in card.clauses: self.emit(clause)
        lookups = []
        for rel in model.rels:
            arity = functional_arity(rel['rows'])
            self.arities[rel['name']] = arity
            lookups.append((arity, {tuple(row[:arity]): tuple(row[arity:])
                                    for row in rel['rows']}))
        for rid, vs, phase, kind in model.cons:
            arity, lookup = lookups[rid]
            for key in product(*(self.lits[v] for v in vs[:arity])):
                bindings = dict(zip(vs[:arity], key))
                if any(bindings[v] != x for v, x in zip(vs[:arity], key)): continue
                neg = [-self.lits[v][x] for v, x in zip(vs[:arity], key)]
                out = lookup.get(key)
                if out is None:
                    self.add(neg)
                    continue
                for v, x in zip(vs[arity:], out):
                    lit = self.lits[v].get(x)
                    self.add(neg + ([lit] if lit is not None else []))
        self.cnf.nv = self.nv

    def add(self, clause):
        s = set(clause)
        if any(-x in s for x in s): return
        self.emit(sorted(s, key=lambda x: (abs(x), x)))

    def emit(self, clause):
        self.clause_count += 1
        if self.clause_sink is None: self.cnf.append(clause)
        else: self.clause_sink(clause)

    def decode(self, assignment):
        positive = {x for x in assignment if x > 0}
        result = []
        for row in self.lits:
            xs = [x for x, lit in row.items() if lit in positive]
            assert len(xs) == 1
            result.append(xs[0])
        relation_sets = [set(map(tuple, r['rows'])) for r in self.model.rels]
        for rid, vs, phase, kind in self.model.cons:
            row = tuple(result[v] for v in vs)
            assert row in relation_sets[rid], (phase, kind, row)
        return result
