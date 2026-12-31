import P196.Actual196C2BOneGrowingEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L j u : Nat) (d : Nat → Nat)
    (_hL : 7≤L) (_hj : j<2) (_hu : u<2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u]),
  BOneGrowingEarlierHistory t L j u d :=
  Actual196C2BOneGrowingEarlier.actual_bone_growing_earlier_history

example : ∀ (t L j c n : Nat) (d : Nat → Nat) (_hL : 9≤L) (_hj : j<2)
    (_old : BOneFifthHistory t L j c n d),
  BOneFifthEarlierHistory t L j c n d :=
  Actual196C2BOneGrowingEarlier.refine_bone_fifth_earlier_history

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_history : BOneFifthEarlierHistory t L j c n d),
  BOneFifthHistory t L j c n d :=
  Actual196C2BOneGrowingEarlier.bone_fifth_earlier_preserves_fifths

#check Actual196C2BOneGrowingEarlier.actual_bone_growing_earlier_history
#print axioms Actual196C2BOneGrowingEarlier.actual_bone_growing_earlier_history
#check Actual196C2BOneGrowingEarlier.refine_bone_fifth_earlier_history
#print axioms Actual196C2BOneGrowingEarlier.refine_bone_fifth_earlier_history
#check Actual196C2BOneGrowingEarlier.bone_fifth_earlier_preserves_fifths
#print axioms Actual196C2BOneGrowingEarlier.bone_fifth_earlier_preserves_fifths

#check @Actual196C2BOneGrowingEarlier.actual_bone_growing_earlier_history
#check @Actual196C2BOneGrowingEarlier.refine_bone_fifth_earlier_history
#check @Actual196C2BOneGrowingEarlier.bone_fifth_earlier_preserves_fifths
