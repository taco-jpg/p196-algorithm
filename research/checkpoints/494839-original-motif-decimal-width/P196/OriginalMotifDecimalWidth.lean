import P196.OriginalMotifCarryCoefficient

/-!
Exact decimal length of the CURRENT value represented by an original MotifEdge.
The complete input Word, coefficient width, exponent and original overflow bit
remain literal. The public qualified motif_edge_carry supplies the accepting
trace/carry equality; no trace or carry proof is repeated.

The admissible-row adapter composes the qualified realization, numeric-step,
canonical-successor and decimal-length theorems. It does not identify an edge's
overflow with growth from the current numeric value to its successor.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifDecimalWidth

open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifCarryCoefficient
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Normalize the same admissible coefficient row and count its decimal digits. -/
theorem admissible_value_decimalLength (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) :
    decimalLength (value q L) = nextWidth q L := by
  obtain ⟨n, d, _, hcan, hrep⟩ := valid_word_realizable q L
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨r, hnext, _⟩ := representation_next n d q L hcan hrep
  have hlen := decimalLength_of_canonical (Lychrel196.step n) r
    (nextWidth q L) hnext
  rw [step_eq_word_value n d q L hcan hrep] at hlen
  exact hlen

/-- The original edge bit counts the extra digit of its current complete value. -/
theorem motif_edge_value_decimalLength {a b : Frame}
    (e : MotifEdge a b) (k : Nat) :
    decimalLength (V (a.word k)) = width (a.word k) + e.overflow := by
  have hr : Ready (a.word k) := (motif_edge_sound e k).1
  have hw := admissible_value_decimalLength (width (a.word k))
    (columns (a.word k)) (ready_admissible hr)
  change decimalLength (V (a.word k)) =
    nextWidth (columns (a.word k)) (width (a.word k)) at hw
  have hc := motif_edge_carry e k
  have hb := e.start_valid
  have hcases : e.overflow = 0 ∨ e.overflow = 1 := by omega
  rcases hcases with hzero | hone
  · simpa only [nextWidth, hc, hzero, ite_true, Nat.add_zero] using hw
  · simpa only [nextWidth, hc, hone, Nat.one_ne_zero, ite_false] using hw

end P196.OriginalMotifDecimalWidth

#print axioms P196.OriginalMotifDecimalWidth.admissible_value_decimalLength
#print axioms P196.OriginalMotifDecimalWidth.motif_edge_value_decimalLength
