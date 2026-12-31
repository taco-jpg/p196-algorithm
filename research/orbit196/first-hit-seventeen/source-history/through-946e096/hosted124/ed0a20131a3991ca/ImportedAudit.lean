import P196.Actual196C2BOneOriginalTerminalSixthZero

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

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

example
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : OneFourSevenFourZeroRefinedHistory t L v d) :
    OneFourSevenFourSixthZeroHistory t L v d :=
  Actual196C2BOneOriginalTerminalSixthZero.refine_one_four_seven_four_sixth_zero t L v d hv old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourSixthZeroHistory t L v d) :
    OneFourSevenFourZeroRefinedHistory t L v d :=
  Actual196C2BOneOriginalTerminalSixthZero.one_four_seven_four_sixth_zero_preserves t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourSixthZeroHistory t L v d :=
  Actual196C2BOneOriginalTerminalSixthZero.actual_one_four_seven_four_sixth_zero t L v d hL hv hd hp

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingTerminalIncomingHistory t L j u r) :
    OriginalGrowingSixthZeroHistory t L j u r :=
  Actual196C2BOneOriginalTerminalSixthZero.refine_original_growing_sixth_zero t L j u r old

example
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingSixthZeroHistory t L j u r) :
    OriginalGrowingTerminalIncomingHistory t L j u r :=
  Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_preserves t L j u r h

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingSixthZeroHistory t L j u r :=
  Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_from_sixth_history t L j u r old

#check Actual196C2BOneOriginalTerminalSixthZero.refine_one_four_seven_four_sixth_zero
#print axioms Actual196C2BOneOriginalTerminalSixthZero.refine_one_four_seven_four_sixth_zero
#check Actual196C2BOneOriginalTerminalSixthZero.one_four_seven_four_sixth_zero_preserves
#print axioms Actual196C2BOneOriginalTerminalSixthZero.one_four_seven_four_sixth_zero_preserves
#check Actual196C2BOneOriginalTerminalSixthZero.actual_one_four_seven_four_sixth_zero
#print axioms Actual196C2BOneOriginalTerminalSixthZero.actual_one_four_seven_four_sixth_zero
#check Actual196C2BOneOriginalTerminalSixthZero.refine_original_growing_sixth_zero
#print axioms Actual196C2BOneOriginalTerminalSixthZero.refine_original_growing_sixth_zero
#check Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_preserves
#print axioms Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_preserves
#check Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_from_sixth_history
#print axioms Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_from_sixth_history

#check @Actual196C2BOneOriginalTerminalSixthZero.refine_one_four_seven_four_sixth_zero
#check @Actual196C2BOneOriginalTerminalSixthZero.one_four_seven_four_sixth_zero_preserves
#check @Actual196C2BOneOriginalTerminalSixthZero.actual_one_four_seven_four_sixth_zero
#check @Actual196C2BOneOriginalTerminalSixthZero.refine_original_growing_sixth_zero
#check @Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_preserves
#check @Actual196C2BOneOriginalTerminalSixthZero.original_growing_sixth_zero_from_sixth_history
