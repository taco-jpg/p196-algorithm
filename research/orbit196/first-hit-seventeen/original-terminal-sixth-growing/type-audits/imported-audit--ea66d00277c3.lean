import P196.Actual196C2BOneOriginalTerminalSixthGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalZeroIncoming
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneOriginalTerminalIncoming
open Actual196NineThirteenNineSixthZero
open Actual196C2BOneOriginalTerminalSixthZero
open Actual196NineThirteenNineZeroSixthGrowingAttachment
open Actual196C2BOneOriginalTerminalSixthGrowing

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : OneFourSevenFourSixthZeroHistory t L v d) :
    OneFourSevenFourSixthGrowingHistory t L v d := by
  exact Actual196C2BOneOriginalTerminalSixthGrowing.refine_one_four_seven_four_sixth_growing t L v d hv old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourSixthGrowingHistory t L v d) :
    OneFourSevenFourSixthZeroHistory t L v d := by
  exact Actual196C2BOneOriginalTerminalSixthGrowing.one_four_seven_four_sixth_growing_preserves t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourSixthGrowingHistory t L v d := by
  exact Actual196C2BOneOriginalTerminalSixthGrowing.actual_one_four_seven_four_sixth_growing t L v d hL hv hd hp

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthZeroHistory t L j u r) :
    OriginalGrowingSixthGrowingHistory t L j u r := by
  exact Actual196C2BOneOriginalTerminalSixthGrowing.refine_original_growing_sixth_growing t L j u r old

example
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingSixthGrowingHistory t L j u r) :
    OriginalGrowingSixthZeroHistory t L j u r := by
  exact Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_preserves t L j u r h

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingSixthGrowingHistory t L j u r := by
  exact Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_from_sixth_history t L j u r old

#check Actual196C2BOneOriginalTerminalSixthGrowing.refine_one_four_seven_four_sixth_growing
#print axioms Actual196C2BOneOriginalTerminalSixthGrowing.refine_one_four_seven_four_sixth_growing
#check Actual196C2BOneOriginalTerminalSixthGrowing.one_four_seven_four_sixth_growing_preserves
#print axioms Actual196C2BOneOriginalTerminalSixthGrowing.one_four_seven_four_sixth_growing_preserves
#check Actual196C2BOneOriginalTerminalSixthGrowing.actual_one_four_seven_four_sixth_growing
#print axioms Actual196C2BOneOriginalTerminalSixthGrowing.actual_one_four_seven_four_sixth_growing
#check Actual196C2BOneOriginalTerminalSixthGrowing.refine_original_growing_sixth_growing
#print axioms Actual196C2BOneOriginalTerminalSixthGrowing.refine_original_growing_sixth_growing
#check Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_preserves
#print axioms Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_preserves
#check Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_from_sixth_history
#print axioms Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_from_sixth_history

#check @Actual196C2BOneOriginalTerminalSixthGrowing.refine_one_four_seven_four_sixth_growing
#check @Actual196C2BOneOriginalTerminalSixthGrowing.one_four_seven_four_sixth_growing_preserves
#check @Actual196C2BOneOriginalTerminalSixthGrowing.actual_one_four_seven_four_sixth_growing
#check @Actual196C2BOneOriginalTerminalSixthGrowing.refine_original_growing_sixth_growing
#check @Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_preserves
#check @Actual196C2BOneOriginalTerminalSixthGrowing.original_growing_sixth_growing_from_sixth_history
