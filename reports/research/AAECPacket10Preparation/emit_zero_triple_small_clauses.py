"""Original-ID clauses for the accepted small-neighbor zero-triple rules.

This provider is inert on import. It performs no I/O, model mutation, solver
query, residual transport or fresh-variable allocation. An append producer
must bind the exact accepted source, compiled object and native replay receipt
before using its instances. The source proof concerns actual physical caps;
the original-ID compiler correspondence is separately audited, not formalized
by this Python file.
"""
from emit_zero_triple_clauses import (
    PERIOD, WIDTH, BIT_WIDTH, MAX_VARIABLE, MAP_SHA256,
    eligible_phases, validate_rows, normalize_clause,
)

LEAN_SOURCES = {
    "zero_triple_after_small": {
        "module": "P196.UniformCapGluing.RightZeroTripleSmallEncoding",
        "source_sha256": "60a41298d0042497051a583b07ce83d197111a7aad42421801fca15c69341ce9",
        "endpoint": "N76RightZeroTripleSmallEncoding.right228_zero_triple_after_small_clause",
    },
    "zero_triple_before_small": {
        "module": "P196.UniformCapGluing.RightZeroTripleSmallEncoding",
        "source_sha256": "60a41298d0042497051a583b07ce83d197111a7aad42421801fca15c69341ce9",
        "endpoint": "N76RightZeroTripleSmallEncoding.right228_zero_triple_before_small_clause",
    },
}
RAW_INSTANCES_PER_FAMILY = 102 * 13 * 2
TOTAL_RAW_INSTANCES = 2 * RAW_INSTANCES_PER_FAMILY


def small_cube_negation_bits(k: int) -> tuple[int, ...]:
    """Negation of the exact leEightCube branch, as positive source bits."""
    if type(k) is not int or not 0 <= k < 2:
        raise ValueError(("small cube index", k))
    return (4, 3) if k == 0 else (4, 2, 1, 0)


def _instance(rows: list, family: str, t: int, target: int, j: int,
              k: int, small_offset: int, guard_offsets: tuple[int, ...],
              anchor_offset: int) -> dict:
    # Negated zero guards contribute all five positive signed map literals.
    # Negating the small-neighbor cube contributes positive source bits.
    # The conclusion is the negated least-significant bit of the anchor.
    small = tuple((t, j + small_offset, bit, 1)
                  for bit in small_cube_negation_bits(k))
    guards = tuple((target, j + offset, bit, 1)
                   for offset in guard_offsets for bit in range(BIT_WIDTH))
    anchor = ((t, j + anchor_offset, 0, -1),)
    positions = small + guards + anchor
    raw = tuple(sign * rows[phase][column][bit]
                for phase, column, bit, sign in positions)
    return {
        "family": family,
        "phase": t,
        "target_phase": target,
        "j": j,
        "k": k,
        "width_hypothesis": j + 5,
        "positions": positions,
        "raw_literals": raw,
        "normalized_clause": normalize_clause(raw),
    }


def instances(rows: list):
    """Yield exactly5304 clauses:102 phases*13 positions*2 cubes*2 sides."""
    validate_rows(rows)
    phases = eligible_phases()
    if len(phases) != 102 or WIDTH != 17 or PERIOD != 228 or BIT_WIDTH != 5:
        raise AssertionError("original phase or width contract changed")
    # The two guards address actual successor rows modulo228. The unused
    # auxiliary closing row228 and physical collar offsets are never read.
    for t in phases:
        target = (t + 1) % PERIOD
        for j in range(WIDTH - 4):
            for k in range(2):
                yield _instance(rows, "zero_triple_after_small", t, target,
                                j, k, 0, (2, 3, 4), 1)
    for t in phases:
        target = (t + 1) % PERIOD
        for j in range(WIDTH - 4):
            for k in range(2):
                yield _instance(rows, "zero_triple_before_small", t, target,
                                j, k, 4, (1, 2, 3), 0)
