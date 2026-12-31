import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing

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

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFifthSixthZeroCases t L j c n d) :
    BOneFifthSixthGrowingCases t L j c n d := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_bone_fifth_sixth_growing_cases t L j c n d old

example
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFifthSixthGrowingCases t L j c n d) :
    BOneFifthSixthZeroCases t L j c n d := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.bone_fifth_sixth_growing_cases_preserves t L j c n d h

example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneSixthZeroHistory t V v) :
    OriginalC2BOneSixthGrowingHistory t V v := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_original_c2_bone_sixth_growing t V v old

example
    (t V : Nat) (v : Nat → Nat)
    (h : OriginalC2BOneSixthGrowingHistory t V v) :
    OriginalC2BOneSixthZeroHistory t V v := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.original_c2_bone_sixth_growing_preserves t V v h

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneSixthZero t W L K g d p) :
    IncomingSeventeenC2BOneSixthGrowing t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing t W L K g d p old

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingSeventeenC2BOneSixthGrowing t W L K g d p) :
    IncomingSeventeenC2BOneSixthZero t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing_preserves t W L K g d p h

example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneSixthGrowing t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.first_hit_k1_c2_bone_sixth_growing t W L g d hseg

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_bone_fifth_sixth_growing_cases
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_bone_fifth_sixth_growing_cases
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.bone_fifth_sixth_growing_cases_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.bone_fifth_sixth_growing_cases_preserves
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_original_c2_bone_sixth_growing
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_original_c2_bone_sixth_growing
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.original_c2_bone_sixth_growing_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.original_c2_bone_sixth_growing_preserves
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing_preserves
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.first_hit_k1_c2_bone_sixth_growing
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.first_hit_k1_c2_bone_sixth_growing

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_bone_fifth_sixth_growing_cases
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.bone_fifth_sixth_growing_cases_preserves
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.refine_original_c2_bone_sixth_growing
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.original_c2_bone_sixth_growing_preserves
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.incoming_seventeen_c2_bone_sixth_growing_preserves
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing.first_hit_k1_c2_bone_sixth_growing
