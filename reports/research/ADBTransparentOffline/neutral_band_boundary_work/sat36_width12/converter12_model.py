"""Exact finite implementation of the frozen TransparentStep/Cycle predicates.

This module performs no search at import time.  A positive computational trace
is only a candidate until its emitted Lean certificate passes the kernel.
"""
from __future__ import annotations

PERIOD = 36
WIDTHS = (12,)
RADIX = 19
TOTAL_STARTS = sum(RADIX ** w for w in WIDTHS)


def clock(t: int) -> tuple[int, int, int]:
    if type(t) is not int or t < 0:
        raise ValueError("natural time required")
    e = 1 - t % 2
    return e, e, int(t % 4 in (0, 3))


def word(values) -> tuple[int, ...]:
    out = tuple(values)
    if any(type(x) is not int or not 0 <= x < RADIX for x in out):
        raise ValueError("coefficients must be integers in [0,18]")
    return out


def normalize(values, carry: int) -> tuple[tuple[int, ...], int]:
    digits = []
    for value in values:
        carry, digit = divmod(value + carry, 10)
        digits.append(digit)
    return tuple(digits), carry


def successor(values, t: int):
    """Unique possible target, or a precise failure of a full physical guard."""
    source = word(values)
    g, e, c = clock(t)
    if normalize(source, e)[1] != c:
        return None, "low_exit"
    if normalize(reversed(source), 1 - c)[1] != 1 - e:
        return None, "high_exit"
    extended = source + (9,)
    low = normalize(extended, e)[0]
    high = normalize(reversed(extended), 1 - c)[0][::-1]
    aligned_high = high if g == 0 else (9 * e,) + high[:-1]
    if len(low) != len(aligned_high):
        raise RuntimeError("normalizer length invariant failed")
    raw = tuple(a + b for a, b in zip(low, aligned_high))
    if not raw or raw[-1] != 9:
        return None, "neutral_continuation"
    target = word(raw[:-1])
    if len(target) != len(source):
        raise RuntimeError("physical target width changed")
    return target, None


def _reference_low(xs: tuple[int, ...], inlet: int):
    if not xs:
        return (), inlet
    rest, exit_carry = _reference_low(xs[1:], (xs[0] + inlet) // 10)
    return ((xs[0] + inlet) % 10,) + rest, exit_carry


def _reference_high(xs: tuple[int, ...], inlet: int):
    if not xs:
        return (), inlet
    rest, carry = _reference_high(xs[1:], inlet)
    return ((xs[0] + carry) % 10,) + rest, (xs[0] + carry) // 10


def accepts_step(source, target, t: int) -> bool:
    """Independent recursive transcription of the exact Lean conjunction."""
    w, z = word(source), word(target)
    g, e, c = clock(t)
    if not (e <= 1 and c <= 1):
        return False
    if _reference_low(w, e)[1] != c:
        return False
    if _reference_high(w, 1 - c)[1] != 1 - e:
        return False
    low = _reference_low(w + (9,), e)[0]
    high = _reference_high(w + (9,), 1 - c)[0]
    selected = high if g == 0 else (9 * e,) + high[:-1]
    return tuple(a + b for a, b in zip(low, selected)) == z + (9,)


def cyclic_pairs(rows):
    if len(rows) != PERIOD:
        raise ValueError("exactly36 rows required")
    return tuple((rows[t], rows[(t + 1) % PERIOD]) for t in range(PERIOD))


def validate_cycle(rows, width: int):
    if type(width) is not int or width not in WIDTHS or len(rows) != PERIOD:
        return False, "shape"
    try:
        checked = tuple(word(r) for r in rows)
    except (TypeError, ValueError):
        return False, "coefficient_domain"
    if any(len(r) != width for r in checked):
        return False, "width"
    for t, (source, target) in enumerate(cyclic_pairs(checked)):
        if not accepts_step(source, target, t):
            return False, "edge_" + str(t)
    return True, None


def seed_at(index: int) -> tuple[int, int, tuple[int, ...]]:
    if type(index) is not int or not 0 <= index < TOTAL_STARTS:
        raise ValueError("initial-word index outside frozen domain")
    remaining = index
    for width in WIDTHS:
        count = RADIX ** width
        if remaining < count:
            rank = remaining
            values = [0] * width
            for j in range(width - 1, -1, -1):
                remaining, values[j] = divmod(remaining, RADIX)
            return width, rank, tuple(values)
        remaining -= count
    raise AssertionError("unreachable seed index")


def follow_seed(index: int):
    width, rank, initial = seed_at(index)
    rows = [initial]
    current = initial
    for t in range(PERIOD):
        target, reason = successor(current, t)
        if target is None:
            return {"width": width, "rank": rank, "edges": t + 1,
                    "outcome": "edge_" + str(t) + ":" + reason}
        if t + 1 < PERIOD:
            rows.append(target)
        current = target
    if current != initial:
        return {"width": width, "rank": rank, "edges": PERIOD,
                "outcome": "unclosed"}
    return {"width": width, "rank": rank, "edges": PERIOD,
            "outcome": "raw_candidate", "rows": [list(r) for r in rows]}


def lean_certificate(rows, width: int) -> str:
    ok, reason = validate_cycle(rows, width)
    if not ok:
        raise ValueError("cannot emit a certificate for invalid trace: " + str(reason))
    literals = ",\n  ".join("[" + ", ".join(map(str, r)) + "]" for r in rows)
    return """import P196.NeutralNineCap.TransparentCycle

namespace NeutralNineCap.Transparent36Width12Candidate
open NeutralNineCap.TransparentFour NeutralNineCap.TransparentCycle
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rows : List (List Nat) := [
  """ + literals + """
]
def row (t : Nat) : List Nat := (rows[t % 36]?).getD []

theorem actual_edges : ∀ t : Fin 36,
    TransparentStep (entryClock t.val) (entryClock t.val) (exitClock t.val)
      (row t.val) (row ((t.val + 1) % 36)) := by decide

theorem actual_cycle : Cycle 9 row := by
  intro t ht
  exact actual_edges ⟨t, ht⟩

theorem actual_width : ∀ t : Fin 36, (row t.val).length = """ + str(width) + """ := by decide
theorem bounded_coefficients : ∀ t : Fin 36,
    (row t.val).all (fun n => decide (n < 19)) = true := by decide

#print axioms actual_edges
#print axioms actual_cycle
#print axioms actual_width
#print axioms bounded_coefficients
end NeutralNineCap.Transparent36Width12Candidate
"""
