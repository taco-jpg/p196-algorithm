#!/usr/bin/env python3
"""Exact five-bit encoding of the frozen original RIGHT-cap row relation."""
from z3 import BitVecVal, BoolVal, If, ULE

def bv(n):
    assert isinstance(n, int) and 0 <= n < 32
    return BitVecVal(n, 5)

def bit(b):
    return If(b, bv(1), bv(0))

def word(words, t, cut):
    return [words[t % 114][(cut + i) % 3] for i in range(3)]

def right_frame(frames, words, t, cut):
    base = frames[t % 76]
    w, v = word(words, t, cut), word(words, t + 1, cut)
    high_a = (w[2] + w[0] // 10) % 10
    return dict(base, lowIn=w[2] // 10,
        highLeft0=[high_a] * len(base["highLeft0"]),
        highLeft1=[high_a] * len(base["highLeft0"]),
        prefix0=True, prefix1=True,
        targetLeft=[v[2]] * len(base["targetLeft"]))

def selected(f, stem, carry):
    zero, one = f[stem + "0"], f[stem + "1"]
    assert len(zero) == len(one)
    assert all(0 <= x <= 9 for x in zero + one)
    return [If(carry, bv(b), bv(a)) for a, b in zip(zero, one)]

def row_constraints(f, source, target, low, high):
    """low[i] enters source[i]; high[i+1] enters source[i] from the right."""
    n = len(source)
    assert len(target) == n and len(low) == n + 1 and len(high) == n + 1
    assert f["lowIn"] in (0, 1) and f["highIn"] in (0, 1)
    constraints = [low[0] == BoolVal(bool(f["lowIn"])),
                   high[n] == BoolVal(bool(f["highIn"]))]
    constraints += [ULE(x, bv(18)) for x in source]
    lo = [source[i] + bit(low[i]) - bv(10) * bit(low[i + 1]) for i in range(n)]
    hi = [source[i] + bit(high[i + 1]) - bv(10) * bit(high[i]) for i in range(n)]
    constraints += [ULE(x, bv(9)) for x in lo + hi]
    low_operand = lo + selected(f, "lowHead", low[n])
    high_operand = selected(f, "highLeft", high[0]) + hi + selected(f, "highRight", low[n])
    required = [bv(x) for x in f["targetLeft"]] + target + [bv(x) for x in f["targetRight"]]
    assert len(low_operand) == len(high_operand) == len(required) == n + 1
    constraints.append(If(high[0], BoolVal(f["prefix1"]), BoolVal(f["prefix0"])))
    constraints.append(If(low[n], BoolVal(f["suffix1"]), BoolVal(f["suffix0"])))
    constraints += [a + b == z for a, b, z in zip(low_operand, high_operand, required)]
    return constraints
