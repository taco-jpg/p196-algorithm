import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor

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
open Actual196C2BOneOriginalTerminalHighReturnSuccessor
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFifthActualHighReturnCases t L j c n d) :
    BOneFifthHighReturnSuccessorCases t L j c n d := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.refine_bone_fifth_high_return_successor_cases t L j c n d old

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.refine_bone_fifth_high_return_successor_cases
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.refine_bone_fifth_high_return_successor_cases

example
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFifthHighReturnSuccessorCases t L j c n d) :
    BOneFifthActualHighReturnCases t L j c n d := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.bone_fifth_high_return_successor_cases_preserves t L j c n d h

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.bone_fifth_high_return_successor_cases_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.bone_fifth_high_return_successor_cases_preserves

example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneActualHighReturnHistory t V v) :
    OriginalC2BOneHighReturnSuccessorHistory t V v := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.refine_original_c2_bone_high_return_successor t V v old

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.refine_original_c2_bone_high_return_successor
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.refine_original_c2_bone_high_return_successor

example
    (t V : Nat) (v : Nat → Nat)
    (h : OriginalC2BOneHighReturnSuccessorHistory t V v) :
    OriginalC2BOneActualHighReturnHistory t V v := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.original_c2_bone_high_return_successor_preserves t V v h

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.original_c2_bone_high_return_successor_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.original_c2_bone_high_return_successor_preserves

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneActualHighReturn t W L K g d p) :
    IncomingSeventeenC2BOneHighReturnSuccessor t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.incoming_seventeen_c2_bone_high_return_successor t W L K g d p old

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.incoming_seventeen_c2_bone_high_return_successor
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.incoming_seventeen_c2_bone_high_return_successor

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingSeventeenC2BOneHighReturnSuccessor t W L K g d p) :
    IncomingSeventeenC2BOneActualHighReturn t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.incoming_seventeen_c2_bone_high_return_successor_preserves t W L K g d p h

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.incoming_seventeen_c2_bone_high_return_successor_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.incoming_seventeen_c2_bone_high_return_successor_preserves

example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneHighReturnSuccessor t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.first_hit_k1_c2_bone_high_return_successor t W L g d hseg

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.first_hit_k1_c2_bone_high_return_successor
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor.first_hit_k1_c2_bone_high_return_successor
