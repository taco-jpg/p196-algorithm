import P196.Direct196Overflow.AZeroBoundedGap

namespace Direct196Overflow.AZeroBoundedGap
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
set_option autoImplicit false
set_option Elab.async false

-- Frozen complete expected type for Direct196Overflow.AZeroBoundedGap.earlier_history_gap_bound
example : ∀ (t L m : Nat) (f : Nat → Nat)
    (_ht : 110 ≤ t) (_hwidth : 2*m+13 ≤ L)
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f),
    m ≤ 7 := @Direct196Overflow.AZeroBoundedGap.earlier_history_gap_bound
#check Direct196Overflow.AZeroBoundedGap.earlier_history_gap_bound
#print axioms Direct196Overflow.AZeroBoundedGap.earlier_history_gap_bound

-- Frozen complete expected type for Direct196Overflow.AZeroBoundedGap.actual_zero_gap_bound
example : ∀ (t L m : Nat) (f : Nat → Nat)
    (_ht : 110 ≤ t) (_hm : 4 ≤ m) (_hwidth : 2*m+13 ≤ L)
    (_hf : Canonical (orbit 196 (t-2)) f (L-1))
    (_hp : wordPrefix (columnSum f (L-1)) (m+3) =
      [14,14] ++ List.replicate (m+1) 0),
    m ≤ 7 := @Direct196Overflow.AZeroBoundedGap.actual_zero_gap_bound
#check Direct196Overflow.AZeroBoundedGap.actual_zero_gap_bound
#print axioms Direct196Overflow.AZeroBoundedGap.actual_zero_gap_bound

end Direct196Overflow.AZeroBoundedGap
