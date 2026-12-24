"""Finite CNF for a declared transparent converter construction class.

No search, proof, or enumeration runs at import. Every time row is independent;
only the actual next-row equations connect it to the next time, including wrap.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from itertools import combinations


@dataclass
class Layout:
    width: int = 12
    period: int = 36
    variables: int = field(init=False, default=1)

    def __post_init__(self):
        if type(self.width) is not int or self.width < 1:
            raise ValueError('positive width required')
        if type(self.period) is not int or self.period < 4 or self.period % 4:
            raise ValueError('positive multiple-of-four period required')
        self.Q = [[self.allocate(19) for _ in range(self.width)]
                  for _ in range(self.period)]
        self.L = [[self.allocate(10) for _ in range(self.width)]
                  for _ in range(self.period)]
        self.H = [[self.allocate(10) for _ in range(self.width)]
                  for _ in range(self.period)]
        self.LC = [self.allocate(self.width + 1) for _ in range(self.period)]
        self.HC = [self.allocate(self.width + 1) for _ in range(self.period)]

    def allocate(self, count):
        out = list(range(self.variables + 1, self.variables + count + 1))
        self.variables += count
        return out

    def record(self):
        return {k: getattr(self, k) for k in
                ('width', 'period', 'variables', 'Q', 'L', 'H', 'LC', 'HC')}


def bit_literal(variable, value):
    if type(value) is not int or value not in (0, 1):
        raise ValueError('Boolean bit required')
    return variable if value else -variable


def exactly_one(group):
    yield tuple(group)
    yield from ((-a, -b) for a, b in combinations(group, 2))


def norm_clauses(q, digits, incoming, outgoing):
    """q=a and inlet=c force both actual quotient and actual remainder."""
    for a in range(19):
        for c in (0, 1):
            carry, digit = divmod(a + c, 10)
            condition = (-q[a], -bit_literal(incoming, c))
            yield condition + (digits[digit],)
            yield condition + (bit_literal(outgoing, carry),)


def sum_clauses(left, right, target):
    for a in range(10):
        for b in range(10):
            yield (-left[a], -right[b], target[a + b])


def clauses(layout, root_head_zero=True):
    """Yield stable tagged clauses; no propagation or native solver calls."""
    yield 'reserved_true', (1,)
    for kind in ('Q', 'L', 'H'):
        for row in getattr(layout, kind):
            for group in row:
                for clause in exactly_one(group):
                    yield 'domain_' + kind, clause
    if root_head_zero:
        yield 'construction_root_head_zero', (layout.Q[0][0][0],)
    n, period = layout.width, layout.period
    for t in range(period):
        e = 1 - t % 2
        c = int(t % 4 in (0, 3))
        for variable, value in ((layout.LC[t][0], e),
                                (layout.LC[t][n], c),
                                (layout.HC[t][n], 1-c),
                                (layout.HC[t][0], 1-e)):
            yield 'actual_port', (bit_literal(variable, value),)
        for i in range(n):
            for clause in norm_clauses(layout.Q[t][i], layout.L[t][i],
                                       layout.LC[t][i], layout.LC[t][i+1]):
                yield 'low_normalization', clause
            for clause in norm_clauses(layout.Q[t][i], layout.H[t][i],
                                       layout.HC[t][i+1], layout.HC[t][i]):
                yield 'high_normalization', clause
        successor = (t + 1) % period
        if e == 0:
            for i in range(n):
                for clause in sum_clauses(layout.L[t][i], layout.H[t][i],
                                          layout.Q[successor][i]):
                    yield 'unshifted_next_row', clause
        else:
            for a in range(10):
                yield 'shifted_first_cell', (-layout.L[t][0][a],
                                             layout.Q[successor][0][a+9])
            for i in range(1, n):
                for clause in sum_clauses(layout.L[t][i], layout.H[t][i-1],
                                          layout.Q[successor][i]):
                    yield 'shifted_next_row', clause
            high_last = 9 - (9 + c) % 10
            yield 'appended_neutral_nine', (layout.H[t][n-1][high_last],)


def decode(assignment, layout):
    if any(type(x) is not int for x in assignment):
        raise ValueError('SAT literals must be exact integers')
    if len(assignment) != layout.variables or {abs(x) for x in assignment} != set(range(1, layout.variables+1)):
        raise ValueError('incomplete or duplicate SAT assignment')
    truth = set(assignment)
    if 1 not in truth:
        raise ValueError('reserved true literal is false')
    def value(group):
        selected = [i for i, literal in enumerate(group) if literal in truth]
        if len(selected) != 1:
            raise ValueError('one-hot domain violation')
        return selected[0]
    return {
        'rows': [[value(group) for group in row] for row in layout.Q],
        'low_digits': [[value(group) for group in row] for row in layout.L],
        'high_digits': [[value(group) for group in row] for row in layout.H],
        'low_carries': [[int(v in truth) for v in row] for row in layout.LC],
        'high_carries': [[int(v in truth) for v in row] for row in layout.HC],
    }
