import P196.Actual196C2BOneOriginalTerminalGrowingSecondBit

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
open Actual196NineThirteenNineZeroSixthGrowingAttachment
open Actual196C2BOneOriginalTerminalSixthGrowing
open Actual196NineThirteenNineGrowingSecondBitAttachment
open Actual196C2BOneOriginalTerminalGrowingSecondBit

example
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : OneFourSevenFourSixthGrowingHistory t L v d) :
    OneFourSevenFourGrowingSecondBitHistory t L v d :=
  Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_one_four_seven_four_growing_second_bit t L v d hv old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourGrowingSecondBitHistory t L v d) :
    OneFourSevenFourSixthGrowingHistory t L v d :=
  Actual196C2BOneOriginalTerminalGrowingSecondBit.one_four_seven_four_growing_second_bit_preserves t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourGrowingSecondBitHistory t L v d :=
  Actual196C2BOneOriginalTerminalGrowingSecondBit.actual_one_four_seven_four_growing_second_bit t L v d hL hv hd hp

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthGrowingHistory t L j u r) :
    OriginalGrowingSecondBitHistory t L j u r :=
  Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_original_growing_second_bit t L j u r old

example
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingSecondBitHistory t L j u r) :
    OriginalGrowingSixthGrowingHistory t L j u r :=
  Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_preserves t L j u r h

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingSecondBitHistory t L j u r :=
  Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_from_sixth_history t L j u r old

#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_one_four_seven_four_growing_second_bit
#print axioms Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_one_four_seven_four_growing_second_bit
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.one_four_seven_four_growing_second_bit_preserves
#print axioms Actual196C2BOneOriginalTerminalGrowingSecondBit.one_four_seven_four_growing_second_bit_preserves
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.actual_one_four_seven_four_growing_second_bit
#print axioms Actual196C2BOneOriginalTerminalGrowingSecondBit.actual_one_four_seven_four_growing_second_bit
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_original_growing_second_bit
#print axioms Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_original_growing_second_bit
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_preserves
#print axioms Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_preserves
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_from_sixth_history
#print axioms Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_from_sixth_history

#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_one_four_seven_four_growing_second_bit
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.one_four_seven_four_growing_second_bit_preserves
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.actual_one_four_seven_four_growing_second_bit
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.refine_original_growing_second_bit
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_preserves
#check @Actual196C2BOneOriginalTerminalGrowingSecondBit.original_growing_second_bit_from_sixth_history
