"""Original-ID clauses for the low-frame nine-cell consequences.

Inert provider only. Both pinned Lean modules require successful native
compilation and official replay before this provider strengthens a model.
A separate producer must bind that accepted source/object/report and the
immutable parent before using these instances in any model or query.
No I/O, variable allocation, solver action or residual transport occurs here.
"""
from emit_zero_triple_clauses import (
    PERIOD, WIDTH, BIT_WIDTH, MAX_VARIABLE, MAP_SHA256,
    validate_rows, normalize_clause,
)
from emit_aligned_parity_clauses import eligible_low_phases, moving_at

LEAN_SOURCES = {
    "low_nine_image": {
        "module": "P196.UniformCapGluing.RightLowNineEncoding",
        "source_sha256": "784cc4401f7afde3ca76dda6073bd98679c0e9d95106f0dbef550688590fcacc",
        "endpoint": "N76RightLowNineEncoding.right228_low_nine_image_clause",
    },
    "low_nine_pair": {
        "module": "P196.UniformCapGluing.RightLowNineEncoding",
        "source_sha256": "784cc4401f7afde3ca76dda6073bd98679c0e9d95106f0dbef550688590fcacc",
        "endpoint": "N76RightLowNineEncoding.right228_low_nine_pair_clause",
    },
}
PHYSICAL_SOURCE_SHA256 = "e7acc9ce2c4876022c7cee2aa27e9f3b8f32e44d93102e516f4510279d80e15c"
TOTAL_RAW_INSTANCES = 114 * 15 * (6 + 10)
TOTAL_RAW_LITERALS = 114 * 15 * (41 + 120)


def negated_nine_cube_bits() -> tuple[tuple[int, int], ...]:
    """Negation of b0 && !b1 && !b2 && b3 && !b4."""
    return ((0, -1), (1, 1), (2, 1), (3, -1), (4, 1))


def image_literal_bits(k: int) -> tuple[tuple[int, int], ...]:
    if type(k) is not int or not 0 <= k < 6:
        raise ValueError(("nine image literal", k))
    return (
        ((2, -1),),
        ((0, -1), (3, 1)),
        ((0, 1), (3, -1)),
        ((1, -1), (4, 1)),
        ((1, 1), (4, -1)),
        ((0, -1), (1, -1)),
    )[k]


def instances(rows: list):
    """Yield 27360 raw clauses on original free-cap coefficient IDs."""
    validate_rows(rows)
    phases = eligible_low_phases()
    if (PERIOD, WIDTH, BIT_WIDTH) != (228, 17, 5) or len(phases) != 114:
        raise AssertionError("original phase or width contract changed")
    if sum(moving_at(t) for t in phases) != 18:
        raise AssertionError("original moving-low phase contract changed")
    for t in phases:
        target = (t + 1) % PERIOD
        moving = moving_at(t)
        for j in range(WIDTH - 2):
            first = j if moving else j + 1
            second = j + 1 if moving else j + 2
            guard1 = tuple((t, j + 1, bit, sign)
                           for bit, sign in negated_nine_cube_bits())
            guard2 = tuple((t, j + 2, bit, sign)
                           for bit, sign in negated_nine_cube_bits())
            for k in range(6):
                output = tuple((target, first, bit, sign)
                               for bit, sign in image_literal_bits(k))
                positions = guard1 + output
                raw = tuple(sign * rows[phase][column][bit]
                            for phase, column, bit, sign in positions)
                yield {
                    "family": "low_nine_image",
                    "phase": t, "target_phase": target, "j": j, "k": k,
                    "required_high": False, "moving": moving,
                    "target_column": first, "width_hypothesis": j + 3,
                    "positions": positions, "raw_literals": raw,
                    "normalized_clause": normalize_clause(raw),
                }
            for k in range(BIT_WIDTH):
                for direction in (False, True):
                    signs = (-1, 1) if direction else (1, -1)
                    output = ((target, first, k, signs[0]),
                              (target, second, k, signs[1]))
                    positions = guard1 + guard2 + output
                    raw = tuple(sign * rows[phase][column][bit]
                                for phase, column, bit, sign in positions)
                    yield {
                        "family": "low_nine_pair",
                        "phase": t, "target_phase": target, "j": j, "k": k,
                        "direction": direction,
                        "required_high": False, "moving": moving,
                        "target_column": first, "second_target_column": second,
                        "width_hypothesis": j + 3,
                        "positions": positions, "raw_literals": raw,
                        "normalized_clause": normalize_clause(raw),
                    }
