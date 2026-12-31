import P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary

namespace P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ImportedPublicTypes
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.CollaredNine
noncomputable section
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat) (t : State)
    (ht : Transition (initial 0) q t),
  2 ≤ emit (initial 0) q t.high :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.initial_flat_emit_lower

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hF : carry q L = 0),
  2 ≤ nextColumns q L 0 :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.flat_next_head_lower

example : ∀ (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (hF : carry (columns w) (width w) = 0)
    (hpairs : (stepWord w).pairs ≠ []),
  2 ≤ (stepWord w).pairs.getD 0 0 :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ready_flat_pair_head_lower

example : ∀ (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (hhead : (stepWord w).pairs.getD 0 0 = 1),
  carry (columns w) (width w) = 1 :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ready_pair_head_one_growing

example : ∀ (w z : Agent107.FoldedTransducer.Word) (hr : Ready z)
    (himage : stepWord z = stepWord w)
    (hhead : (stepWord w).pairs.getD 0 0 = 1),
  carry (columns z) (width z) = 1 :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.same_pair_head_one_growing

example : ∀ (w : Agent107.FoldedTransducer.Word) (hr : Ready w)
    (hF : carry (columns w) (width w) = 0) (b c n : Nat),
  stepWord w ≠ collarWord 1 b c n :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ready_flat_not_head_one_collar

example : ∀ (w : Agent107.FoldedTransducer.Word) (hr : Ready w) (k : Nat)
    (himage : stepWord w = collarWord 1 7 12 (2 * k) ∨
      stepWord w = collarWord 1 8 14 (2 * k)),
  carry (columns w) (width w) = 1 :=
  P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.even_caps_force_growing

#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.initial_flat_emit_lower
#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.flat_next_head_lower
#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ready_flat_pair_head_lower
#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ready_pair_head_one_growing
#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.same_pair_head_one_growing
#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ready_flat_not_head_one_collar
#print axioms P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.even_caps_force_growing

end
end P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary.ImportedPublicTypes
