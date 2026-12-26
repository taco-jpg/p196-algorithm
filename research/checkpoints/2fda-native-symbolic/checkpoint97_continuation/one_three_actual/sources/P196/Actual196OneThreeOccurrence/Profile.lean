import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Actual196OneThreeOccurrence

open Lychrel196 DecimalDigits FoldedDecimal

/-- Decimal digits of an explicitly supplied natural number, low end first. -/
def literalDigit (n i : Nat) : Nat := (n / 10 ^ i) % 10

def fourCoefficients (q : Nat → Nat) : List Nat := [q 0,q 1,q 2,q 3]

/-- An actual row, its absolute time, its width and its four outer coefficients. -/
def RowAt (t L : Nat) (d : Nat → Nat) (pre : List Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ fourCoefficients (columnSum d L) = pre

/-- The finite value and leading-digit checks suffice for a canonical witness. -/
theorem literal_canonical (n L : Nat) (hL : 0 < L)
    (hlead : 0 < literalDigit n (L - 1))
    (hvalue : value (literalDigit n) L = n) :
    Canonical n (literalDigit n) L := by
  refine ⟨hL,?_,hlead,hvalue⟩
  intro i _hi
  unfold literalDigit
  omega

/-- The two canonical widths determine the actual outgoing carry.
The argument uses the same two consecutive rows. -/
theorem actual_exit_from_widths (t L M : Nat) (d e : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t + 1)) e M) :
    carry (columnSum d L) L = M - L := by
  change Canonical (step (orbit 196 t)) e M at he
  have hm := DecimalQuantitativeMass.decimalLength_of_canonical
    (step (orbit 196 t)) e M he
  rcases actual_overflow_cases d L hd.2.1 with hc | hc
  · have hn := canonical_next_no_overflow (orbit 196 t) d L hd hc
    have hl := DecimalQuantitativeMass.decimalLength_of_canonical
      (step (orbit 196 t)) (output (columnSum d L)) L hn
    omega
  · have hn := canonical_next_overflow (orbit 196 t) d L hd hc
    have hl := DecimalQuantitativeMass.decimalLength_of_canonical
      (step (orbit 196 t)) (extended (columnSum d L) L) (L + 1) hn
    omega

end Actual196OneThreeOccurrence

#print axioms Actual196OneThreeOccurrence.literal_canonical
#print axioms Actual196OneThreeOccurrence.actual_exit_from_widths
