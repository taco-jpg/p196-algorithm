"""Original-ID anchor clauses for the checked RIGHT17 boundary clock.

Inert on import. No I/O, model mutation, solver call, new variables or journal
transport. The exact native acceptance chain for source362b and its fc6 parent
must be bound by the producer before generation.
"""
from emit_zero_triple_clauses import (
    PERIOD, WIDTH, BIT_WIDTH, MAX_VARIABLE, MAP_SHA256,
    eligible_phases, validate_rows, normalize_clause,
)

LEAN_SOURCES = {
    "leading_zero_triple_boundary": {
        "module": "P196.UniformCapGluing.RightZeroTripleBoundaryClock",
        "source_sha256": "362b8b4e1eb7e24ccda01d9f0e102f2d238210b07752d8645be6fe37859cdce7",
        "endpoint": "N76RightZeroTripleBoundaryClock.right228_leading_boundary_instance",
    },
    "trailing_zero_triple_boundary": {
        "module": "P196.UniformCapGluing.RightZeroTripleBoundaryClock",
        "source_sha256": "362b8b4e1eb7e24ccda01d9f0e102f2d238210b07752d8645be6fe37859cdce7",
        "endpoint": "N76RightZeroTripleBoundaryClock.right228_trailing_boundary_instance",
    },
}
LEADING_PHASES = [0,2,6,8,12,14,18,20,24,26,32,36,38,42,44,48,50,54,56,62,66,72,74,78,80,84,86,90,92,96,102,104,108,110,114,116,120,122,126,128,132,134,138,140,146,150,152,156,158,162,164,168,170,176,180,186,188,192,194,198,200,204,206,210,216,218,222,224]
TRAILING_PHASES = [4,8,14,18,28,32,42,46,52,56,66,70,80,84,90,94,104,108,118,122,128,132,142,146,156,160,166,170,180,184,194,198,204,208,218,222]
LEADING_RAW_INSTANCES = 68
TRAILING_RAW_INSTANCES = 36
TOTAL_RAW_INSTANCES = 104


def _instance(rows: list, family: str, t: int, j: int) -> dict:
    target = (t + 1) % PERIOD
    guards = tuple((target, j + offset, bit, 1)
                   for offset in (1, 2, 3) for bit in range(BIT_WIDTH))
    anchor = ((t, j, 0, -1),)
    positions = guards + anchor
    raw = tuple(sign * rows[phase][column][bit]
                for phase, column, bit, sign in positions)
    return {
        "family": family, "phase": t, "target_phase": target,
        "j": j, "k": 0, "rotation": 0,
        "width_hypothesis": 17,
        "positions": positions, "raw_literals": raw,
        "normalized_clause": normalize_clause(raw),
    }


def instances(rows: list):
    """Instantiate the exact68 leading and36 trailing finite clock members."""
    validate_rows(rows)
    if WIDTH != 17 or PERIOD != 228 or BIT_WIDTH != 5:
        raise AssertionError("original clock or width contract changed")
    if len(LEADING_PHASES) != 68 or len(TRAILING_PHASES) != 36:
        raise AssertionError("proved boundary clock size changed")
    if len(set(LEADING_PHASES)) != 68 or len(set(TRAILING_PHASES)) != 36:
        raise AssertionError("repeated boundary phase")
    if not set(LEADING_PHASES + TRAILING_PHASES) <= set(eligible_phases()):
        raise AssertionError("phase outside original high-stationary clock")
    for t in LEADING_PHASES:
        yield _instance(rows, "leading_zero_triple_boundary", t, 0)
    for t in TRAILING_PHASES:
        yield _instance(rows, "trailing_zero_triple_boundary", t, 13)
