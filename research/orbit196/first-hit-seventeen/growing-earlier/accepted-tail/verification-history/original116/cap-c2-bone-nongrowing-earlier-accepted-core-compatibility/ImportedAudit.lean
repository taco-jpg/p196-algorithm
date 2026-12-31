import P196.Actual196C2BOneNongrowingEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneNongrowingEarlier

example
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hc : c<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,7,3+5*c])
    (hframe : BOneNongrowingFifthFrame j c n L (columnSum d L)) :
    BOneNongrowingEarlierHistory t L j c n d := by
  exact Actual196C2BOneNongrowingEarlier.actual_bone_nongrowing_earlier_history t L j c n d hL hj hc hn hd hp hframe

example
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hj : j<2) (hc : c<2) (hn : n<2)
    (old : BOneFifthEarlierHistory t L j c n d) :
    BOneBothEarlierHistory t L j c n d := by
  exact Actual196C2BOneNongrowingEarlier.refine_bone_both_earlier_history t L j c n d hL hj hc hn old

example
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneBothEarlierHistory t L j c n d) :
    BOneFifthEarlierHistory t L j c n d := by
  exact Actual196C2BOneNongrowingEarlier.bone_both_earlier_preserves_growing_earlier t L j c n d history

#print axioms Actual196C2BOneNongrowingEarlier.actual_bone_nongrowing_earlier_history
#print axioms Actual196C2BOneNongrowingEarlier.refine_bone_both_earlier_history
#print axioms Actual196C2BOneNongrowingEarlier.bone_both_earlier_preserves_growing_earlier

#check @Actual196C2BOneNongrowingEarlier.actual_bone_nongrowing_earlier_history
#check @Actual196C2BOneNongrowingEarlier.refine_bone_both_earlier_history
#check @Actual196C2BOneNongrowingEarlier.bone_both_earlier_preserves_growing_earlier
