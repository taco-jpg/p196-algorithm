"""Original-ID clauses for the accepted low-frame neighbour-parity rule.

This provider is inert on import. It performs no I/O, model mutation, solver
query, residual transport or fresh-variable allocation. A separate producer
must bind the accepted source, compiled object, native replay receipt and the
real immutable parent model before using instances. The Lean theorem proves
the physical consequence; Python's original-ID correspondence is separately
audited and is not a formalization supplied by this file.
"""
from emit_zero_triple_clauses import (
    PERIOD, WIDTH, BIT_WIDTH, MAX_VARIABLE, MAP_SHA256,
    validate_rows, normalize_clause,
)

LEAN_SOURCES = {
    "aligned_neighbour_parity": {
        "module": "P196.UniformCapGluing.RightAlignedParityEncoding",
        "source_sha256": "b65874d7cce864af7a58da9a66ac473c3bb197f65cd56d2ade1373e4f8e36874",
        "endpoint": "N76RightAlignedParityEncoding.right228_low_neighbour_parity_clause",
    },
}
PHYSICAL_SOURCE_SHA256 = "3e5c3dcc391040b5b60ed8ea8269307264fc66d2c7254fc066dd013b934c66a3"
CLOCK_SOURCE_SHA256 = "2664169f9bb5a11464a19a77db19e1a1b5cc5c9a486da73a1d912b110be3f65a"
CLOCK_GEOMETRY_SOURCE_SHA256 = "47c67a74d3be4061e9a911a86740055d9ba8f5b667d0d32939e7473211f0091e"
NORMALIZER_SOURCE_SHA256 = "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392"
MOVING_RESIDUES = (7, 15, 22, 30, 37, 45, 53, 60, 68, 75)
TOTAL_RAW_INSTANCES = 114 * 15 * 25


def eligible_low_phases() -> tuple[int, ...]:
    """Six.high=false on the exact original 228-phase clock."""
    return tuple(t for t in range(PERIOD) if t % 2 == 1)


def moving_at(t: int) -> bool:
    if type(t) is not int or not 0 <= t < PERIOD:
        raise ValueError(("original phase", t))
    return t % 76 in MOVING_RESIDUES


def cube_class(k: int) -> int:
    if type(k) is not int or not 0 <= k < 5:
        raise ValueError(("neighbour cube", k))
    return 0 if k < 2 else 1


def negated_neighbour_cube_bits(k: int) -> tuple[tuple[int, int], ...]:
    """Exact negations of b658.neighbourCube, as (bit, literal sign)."""
    cube_class(k)
    return (
        ((4, 1), (3, 1)),
        ((4, 1), (2, 1), (1, 1), (0, 1)),
        ((4, -1),),
        ((3, -1), (2, -1)),
        ((3, -1), (1, -1)),
    )[k]


def instances(rows: list):
    """Yield 42750 raw clauses: 114 low phases * 15 positions * 25 pairs."""
    validate_rows(rows)
    phases = eligible_low_phases()
    if (PERIOD, WIDTH, BIT_WIDTH) != (228, 17, 5) or len(phases) != 114:
        raise AssertionError("original phase or width contract changed")
    if sum(moving_at(t) for t in phases) != 18:
        raise AssertionError("original moving-low phase contract changed")
    # rows[t][j] is the free cap coefficient j, not physical position j.
    # The physical collar offset is already handled by the accepted theorem.
    # Closing targets use row0; the retained auxiliary row228 is never read.
    for t in phases:
        target = (t + 1) % PERIOD
        moving = moving_at(t)
        for j in range(WIDTH - 2):
            target_column = j if moving else j + 1
            for k in range(5):
                for l in range(5):
                    classes = (cube_class(k), cube_class(l))
                    target_sign = -1 if classes[0] == classes[1] else 1
                    left = tuple((t, j, bit, sign)
                                 for bit, sign in negated_neighbour_cube_bits(k))
                    right = tuple((t, j + 2, bit, sign)
                                  for bit, sign in negated_neighbour_cube_bits(l))
                    output = ((target, target_column, 0, target_sign),)
                    positions = left + right + output
                    raw = tuple(sign * rows[phase][column][bit]
                                for phase, column, bit, sign in positions)
                    yield {
                        "family": "aligned_neighbour_parity",
                        "phase": t,
                        "target_phase": target,
                        "j": j,
                        "k": k,
                        "l": l,
                        "classes": classes,
                        "required_high": False,
                        "moving": moving,
                        "target_column": target_column,
                        "width_hypothesis": j + 3,
                        "positions": positions,
                        "raw_literals": raw,
                        "normalized_clause": normalize_clause(raw),
                    }
