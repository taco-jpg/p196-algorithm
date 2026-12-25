import P196.Direct196Overflow.AZeroTenLayerActual
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.AZeroTenLayerActual
open Direct196Overflow.AZeroTenLayerStrip (Excluded)
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t L m b : Nat) (d e f : Nat → Nat)
    (_ht : 110 ≤ t) (_hm : 4 ≤ m) (_hb : b=0 ∨ b=11)
    (_hwidth : 2*m+13 ≤ L)
    (_he : Canonical (orbit 196 (t-1)) e L)
    (_hf : Canonical (orbit 196 (t-2)) f (L-1))
    (_hce : DecimalDigits.carry (columnSum e L) L = 0)
    (_hcf : DecimalDigits.carry (columnSum f (L-1)) (L-1) = 1)
    (_hpd : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m b)
    (_hpe : wordPrefix (columnSum e L) (m+5) =
      ZeroGapA.source m (if b=0 then 10 else 15))
    (_hpf : wordPrefix (columnSum f (L-1)) (m+5) =
      ZeroGapASecond.join [14,14,0] m 0 (if b=0 then [14,14] else [5,9]))
    (_hed : ∀ a, a < L → nextColumns (columnSum e L) L a = columnSum d L a)
    (_hfe : ∀ a, a < L →
      nextColumns (columnSum f (L-1)) (L-1) a = columnSum e L a)
    (_hbinary : ∀ a, a < L → columnSum d L a = 0 ∨ columnSum d L a = 11)
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f),
    ¬ Excluded m b :=
  @AZeroTenLayerActual.same_history_parameters_not_excluded

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_ht : 110 ≤ t)
    (_hbinary : ∀ a, a < L → columnSum d L a = 0 ∨ columnSum d L a = 11)
    (_hfront : FirstHitBoundedGap.BoundedEarlierFrontier t L d),
    ThreeCaseFrontier t L d :=
  @AZeroTenLayerActual.bounded_frontier_three_cases

example : ∀ (t L : Nat) (d : Nat → Nat) (_ht : 110 ≤ t)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t+1))),
    ThreeCaseFrontier t L d :=
  @AZeroTenLayerActual.actual_first_hit_overflow_three_case_frontier

#print axioms AZeroTenLayerActual.same_history_parameters_not_excluded
#print axioms AZeroTenLayerActual.bounded_frontier_three_cases
#print axioms AZeroTenLayerActual.actual_first_hit_overflow_three_case_frontier
