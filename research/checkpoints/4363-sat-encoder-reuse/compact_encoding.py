"""Compact encoding of the same24 finite relations; not a new cap domain.
Normalization/sum/Boolean circuits reuse the unchanged3543 Bits class.
Every added modular circuit requires exhaustive literal-relation controls.
"""
from itertools import product
from types import SimpleNamespace
from pinned_bits import Bits
from finite_encoding import values, functional_arity

class StreamBits(Bits):
    def __init__(self, sink=None):
        super().__init__()
        self.clauses = []
        self.sink, self.count = sink, 0
        self.emit([1])
    def emit(self, clause):
        self.count += 1
        if self.sink is None: self.clauses.append(clause)
        else: self.sink(clause)
    def clause(self, clause):
        s = set(clause)
        if 1 in s or any(-x in s for x in s): return
        s.discard(-1)
        self.emit(sorted(s, key=lambda x: (abs(x), x)))
    def ge_const(self, bits, value):
        assert 0 <= value < 1 << len(bits)
        result = 1
        for i, bit in enumerate(bits):
            result = self.land(bit, result) if value >> i & 1 else self.lor(bit, result)
        return result
    def subtract_if_ge(self, bits, modulus):
        bits = list(bits)+[-1]*max(0, 5-len(bits))
        assert len(bits) == 5
        ge = self.ge_const(bits, modulus)
        delta = [ge if ((32-modulus) >> i) & 1 else -1 for i in range(5)]
        return self.add(bits, delta, 5)[0]

class CompactEncoding:
    def __init__(self, model, clause_sink=None):
        self.model = model
        b = self.builder = StreamBits(clause_sink)
        self.bits = []
        for mask in model.dom:
            ds = list(values(mask)); assert ds and min(ds) >= 0 and max(ds) <= 18
            width = max(1, max(ds).bit_length())
            if len(ds) == 1: row = b.const(ds[0], width)
            else:
                row = [b.fresh() for _ in range(width)]
                for x in range(1 << width):
                    if x not in ds:
                        b.clause([-v if x >> i & 1 else v for i, v in enumerate(row)])
            self.bits.append(row)
        self.arities = {rel['name']: functional_arity(rel['rows']) for rel in model.rels}
        for number, (rid, vs, phase, kind) in enumerate(model.cons):
            rel = model.rels[rid]; name = rel['name']; row = [self.bits[v] for v in vs]
            if name == 'norm': b.norm(row[0], row[1][0], row[2], row[3][0])
            elif name == 'sum':
                low, carry = b.add(row[0], row[1], 4); b.eqbits(low+[carry], row[2])
            elif name in ('charge456_mod11_projection', 'necessary_midpoint_mass9_projection'):
                modulus = 11 if 'mod11' in name else 9
                result = b.subtract_if_ge(row[0], modulus)
                if modulus == 9: result = b.subtract_if_ge(result, 9)
                b.eqbits(result, row[1])
            elif name in ('charge456_mod11_plus', 'necessary_midpoint_mass9_plus'):
                modulus = 11 if 'mod11' in name else 9
                total = b.add(row[0], row[1], 5)[0]
                b.eqbits(b.subtract_if_ge(total, modulus), row[2])
            elif name == 'charge456_mod11_minus':
                right = row[1]+[-1]*(5-len(row[1]))
                diff = b.add(row[0], [-x for x in right], 5)[0]
                shifted = b.add(diff, b.const(12, 5), 5)[0]
                b.eqbits(b.subtract_if_ge(shifted, 11), row[2])
            elif name == 'necessary_word_difference_q_bits':
                for i, output in enumerate(row[1:]):
                    b.equal(row[0][i] if i < len(row[0]) else -1, output[0])
            elif name == 'necessary_word_difference_xor': b.equal(b.xor(row[0][0], row[1][0]), row[2][0])
            elif name == 'necessary_word_difference_or': b.equal(b.lor(row[0][0], row[1][0]), row[2][0])
            elif name == 'necessary_quarter_mass9_equal_pair_residues': b.eqbits(row[0], row[1])
            elif name == 'necessary_midpoint_coefficient_count_saturated2':
                n0 = row[0][0]; n1 = row[0][1] if len(row[0]) > 1 else -1
                bit = row[1][0]
                b.eqbits([b.land(-n1, b.xor(n0, bit)), b.lor(n1, b.land(n0, bit))], row[2])
            elif name.startswith(('pad_', 'bulk_rotation_')): self.table_relation(rel, vs)
            else: raise ValueError('Uncontrolled relation: '+name)
            if number % 1000 == 999: b.cache.clear()
        self.nv, self.clause_count = b.nv, b.count
        self.cnf = SimpleNamespace(nv=b.nv, clauses=b.clauses)
        b.cache.clear()

    def table_relation(self, rel, vs):
        b = self.builder; arity = self.arities[rel['name']]
        lookup = {tuple(r[:arity]): tuple(r[arity:]) for r in rel['rows']}
        for key in product(*(list(values(self.model.dom[v])) for v in vs[:arity])):
            bindings = dict(zip(vs[:arity], key))
            if any(bindings[v] != x for v, x in zip(vs[:arity], key)): continue
            neg = [(-bit if x >> i & 1 else bit) for v, x in zip(vs[:arity], key)
                   for i, bit in enumerate(self.bits[v])]
            output = lookup.get(key)
            if output is None:
                b.clause(neg); continue
            for v, x in zip(vs[arity:], output):
                if not (self.model.dom[v] >> x & 1): b.clause(neg); continue
                for i, bit in enumerate(self.bits[v]): b.clause(neg+[bit if x >> i & 1 else -bit])

    def decode(self, assignment):
        positive = {x for x in assignment if x > 0}
        def bit(v): return (v in positive) if v > 0 else (-v not in positive)
        result = [sum(1 << i for i, v in enumerate(row) if bit(v)) for row in self.bits]
        for value, domain in zip(result, self.model.dom): assert domain >> value & 1
        rels = [set(map(tuple, rel['rows'])) for rel in self.model.rels]
        for rid, vs, phase, kind in self.model.cons:
            assert tuple(result[v] for v in vs) in rels[rid], (phase, kind)
        return result
