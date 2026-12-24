"""Original-ID five-cube clauses for the low-frame one-sided nine rule.

Inert on import. Bind accepted Lean source/object/native receipts before use.
The physical source needs two cells, so width17 has sixteen eligible windows.
This fragment introduces no variable and makes no claim about a parent model.
"""
from emit_zero_triple_clauses import (
    PERIOD, WIDTH, BIT_WIDTH, MAX_VARIABLE, MAP_SHA256,
    validate_rows, normalize_clause,
)
from emit_aligned_parity_clauses import (
    eligible_low_phases, moving_at, cube_class, negated_neighbour_cube_bits,
)
from emit_low_nine_clauses import negated_nine_cube_bits

LEAN_SOURCES = {
    "low_nine_one_sided": {
        "module": "P196.UniformCapGluing.RightLowNineOneSidedEncoding",
        "source_sha256": "582f3cb96bab058ba62c58810152c799830b84417fd3f8a245d34b04be9b2e9d",
        "endpoint": "N76RightLowNineOneSidedEncoding.right228_low_nine_one_sided_clause",
    },
}
PHYSICAL_SOURCE_SHA256 = "ec6c74d38eb61c8178b62a4635604cbbe0f512ddce866463b66978d3761a8b61"
NORMALIZER_SOURCE_SHA256 = "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392"
CLOCK_AND_CUBE_PROVIDER_SHA256 = "af87bfa92107627ce5a864bd5da0cb73a8b88cdd0b4ff8f6e6972a8bca069470"
NINE_PROVIDER_SHA256 = "7d0b2715d71de79302cf90bcbc2d71b795c7da561eeab54a0042e7380164693e"
TOTAL_RAW_INSTANCES = 114 * 16 * 5
TOTAL_RAW_LITERALS = 114 * 16 * 43

def instances(rows: list):
    """Yield9120 guarded clauses using existing variable IDs."""
    validate_rows(rows)
    phases = eligible_low_phases()
    if (PERIOD, WIDTH, BIT_WIDTH) != (228, 17, 5) or len(phases) != 114:
        raise AssertionError("original phase or width contract changed")
    if sum(moving_at(t) for t in phases) != 18:
        raise AssertionError("original moving-low clock changed")
    for t in phases:
        target = (t + 1) % PERIOD
        moving = moving_at(t)
        for j in range(WIDTH - 1):
            target_column = j if moving else j + 1
            middle = tuple((t, j + 1, bit, sign)
                           for bit, sign in negated_nine_cube_bits())
            for k in range(5):
                carry_class = cube_class(k)
                left = tuple((t, j, bit, sign)
                             for bit, sign in negated_neighbour_cube_bits(k))
                if carry_class == 0:
                    image = ((target, target_column, 0, 1),
                             (target, target_column, 1, 1))
                else:
                    image = ((target, target_column, 1, -1),)
                positions = left + middle + image
                raw = tuple(sign * rows[phase][column][bit]
                            for phase, column, bit, sign in positions)
                yield {
                    "family": "low_nine_one_sided",
                    "phase": t, "target_phase": target, "j": j, "k": k,
                    "carry_class": carry_class, "required_high": False,
                    "moving": moving, "target_column": target_column,
                    "width_hypothesis": j + 2,
                    "positions": positions, "raw_literals": raw,
                    "normalized_clause": normalize_clause(raw),
                }
