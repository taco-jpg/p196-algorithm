"""Exact original-ID provider for the checked Right228 zero-triple clauses.

This module is inert on import. It performs no file I/O, native query, model
mutation or residual transport. Signed map entries1/-1 are symbolic constants,
eliminated by the original circuit builder before DIMACS output. The append
producer verifies the native parent contains no literals of absolute value1.
The original variable map stores free-cap cells, not the physical collar.
"""
from typing import Iterable, Optional

PERIOD = 228
WIDTH = 17
BIT_WIDTH = 5
MAX_VARIABLE = 218112
HIGH_STATIONARY_EXCLUDED = frozenset((22, 30, 60, 68))
LEAN_MODULE = "P196.UniformCapGluing.RightZeroTripleEncoding"
LEAN_SOURCE_SHA256 = "453ed301322843846aeadf04c469d4a0d0844cc97369059728a09bb321ffbcc6"
LEAN_RECEIPT_SHA256 = "ffef9a42f3f2b0cd445a3036ad779a4cc96d538f9bae44afd654c7a73546fd29"
MAP_SHA256 = "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e"


def eligible_phases() -> tuple[int, ...]:
    return tuple(t for t in range(PERIOD)
                 if t % 2 == 0 and t % 76 not in HIGH_STATIONARY_EXCLUDED)


def validate_rows(rows: list) -> None:
    # The original physical map also retains an auxiliary closing row228.
    # This provider never reads it: actual target indices use modulo228.
    if len(rows) != PERIOD + 1:
        raise ValueError("expected228 original rows plus the unused closing auxiliary row")
    for t, row in enumerate(rows):
        if len(row) != WIDTH:
            raise ValueError(("row width", t))
        for j, cell in enumerate(row):
            if len(cell) != BIT_WIDTH:
                raise ValueError(("cell width", t, j))
            for bit, lit in enumerate(cell):
                if type(lit) is not int or lit == 0 or abs(lit) > MAX_VARIABLE:
                    raise ValueError(("invalid signed original literal", t, j, bit, lit))


def normalize_clause(literals: Iterable[int]) -> Optional[tuple[int, ...]]:
    """Interpret symbolic1=true/-1=false; return canonical clause or tautology."""
    unique: set[int] = set()
    for lit in literals:
        if type(lit) is not int or lit == 0 or abs(lit) > MAX_VARIABLE:
            raise ValueError(("invalid clause literal", lit))
        if lit == 1:
            return None
        if lit == -1:
            continue
        if -lit in unique:
            return None
        unique.add(lit)
    return tuple(sorted(unique))


def source_terms(i: int, k: int) -> tuple[tuple[int, int, int], ...]:
    """Each term is (source-cell offset from j, LSB bit, polarity)."""
    if not 0 <= i < 4 or not 0 <= k < 7:
        raise ValueError(("source clause index", i, k))
    if k == 0:
        return ((i, 4, -1),)
    if k == 1:
        return ((i, 2, -1),)
    if k == 2:
        return ((i, 1, -1),)
    if k == 3:
        return ((i, 3, -1), (i, 0, 1))
    if k == 4:
        return ((i, 3, 1), (i, 0, -1))
    if k == 5:
        return ((0, 0, -1), (i, 0, 1))
    return ((0, 0, 1), (i, 0, -1))


def instances(rows: list):
    """Yield exactly102*14*4*7 Lean clause instances with original-ID provenance."""
    validate_rows(rows)
    phases = eligible_phases()
    if len(phases) != 102:
        raise AssertionError("high-stationary clock count")
    for t in phases:
        target = (t + 1) % PERIOD
        for j in range(WIDTH - 3):
            # not(eq5(z1,0) and eq5(z2,0) and eq5(z3,0)):
            # each zero test is the conjunction of the five negated cell bits,
            # so its combined negation is these15 positive signed bit literals.
            guard_positions = tuple((target, j + offset, bit, 1)
                                    for offset in (1, 2, 3) for bit in range(BIT_WIDTH))
            for i in range(4):
                for k in range(7):
                    source_positions = tuple((t, j + offset, bit, sign)
                                             for offset, bit, sign in source_terms(i, k))
                    positions = guard_positions + source_positions
                    raw = tuple(sign * rows[phase][column][bit]
                                for phase, column, bit, sign in positions)
                    yield {
                        "phase": t, "target_phase": target, "j": j, "i": i, "k": k,
                        "width_hypothesis": j + 4,
                        "raw_literals": raw, "positions": positions,
                        "normalized_clause": normalize_clause(raw),
                    }
