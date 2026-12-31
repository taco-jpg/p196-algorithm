import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneIncoming
open Actual196OneGrowthFirstHitSeventeenOriginalC2OuterBit
open Actual196C2BOneGrowingRestriction
open Actual196C2NineFourteenNineRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier
open Actual196C2TwoEightFourteenGrowing
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing
open Actual196C2BOneFifthCoupling
open Actual196C2BOneSixthCoupling
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps
open Actual196C2BOneGrowingEarlier
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor
open Actual196C2BOneJZeroEarlierActualSixth
open Actual196C2BOneOriginalTerminalSixthZero
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero
open Actual196C2BOneOriginalTerminalSixthGrowing

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing
open Actual196C2BOneOriginalTerminalGrowingSecondBit

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingSecondBit
open Actual196C2BOneOriginalTerminalGrowingHighReturn

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingHighReturn
open Actual196C2BOneOriginalTerminalActualHighReturn
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.refine_bone_fifth_actual_high_return_cases
example
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFifthGrowingHighReturnCases t L j c n d) :
    BOneFifthActualHighReturnCases t L j c n d :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.refine_bone_fifth_actual_high_return_cases t L j c n d old
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.refine_bone_fifth_actual_high_return_cases

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.bone_fifth_actual_high_return_cases_preserves
example
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFifthActualHighReturnCases t L j c n d) :
    BOneFifthGrowingHighReturnCases t L j c n d :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.bone_fifth_actual_high_return_cases_preserves t L j c n d h
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.bone_fifth_actual_high_return_cases_preserves

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.refine_original_c2_bone_actual_high_return
example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneGrowingHighReturnHistory t V v) :
    OriginalC2BOneActualHighReturnHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.refine_original_c2_bone_actual_high_return t V v old
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.refine_original_c2_bone_actual_high_return

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.original_c2_bone_actual_high_return_preserves
example
    (t V : Nat) (v : Nat → Nat)
    (h : OriginalC2BOneActualHighReturnHistory t V v) :
    OriginalC2BOneGrowingHighReturnHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.original_c2_bone_actual_high_return_preserves t V v h
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.original_c2_bone_actual_high_return_preserves

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.incoming_seventeen_c2_bone_actual_high_return
example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneGrowingHighReturn t W L K g d p) :
    IncomingSeventeenC2BOneActualHighReturn t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.incoming_seventeen_c2_bone_actual_high_return t W L K g d p old
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.incoming_seventeen_c2_bone_actual_high_return

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.incoming_seventeen_c2_bone_actual_high_return_preserves
example
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingSeventeenC2BOneActualHighReturn t W L K g d p) :
    IncomingSeventeenC2BOneGrowingHighReturn t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.incoming_seventeen_c2_bone_actual_high_return_preserves t W L K g d p h
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.incoming_seventeen_c2_bone_actual_high_return_preserves

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.first_hit_k1_c2_bone_actual_high_return
example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneActualHighReturn t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.first_hit_k1_c2_bone_actual_high_return t W L g d hseg
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn.first_hit_k1_c2_bone_actual_high_return
