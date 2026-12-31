import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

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

example
    (t L j c n : Nat) (d : Nat → Nat)
    (hsixth : BOneSixthCases j c n (columnSum d L 5))
    (old : BOneFifthActualSuccessorCases t L j c n d) :
    BOneFifthSixthZeroCases t L j c n d :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_bone_fifth_sixth_zero_cases t L j c n d hsixth old

example
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFifthSixthZeroCases t L j c n d) :
    BOneFifthActualSuccessorCases t L j c n d :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.bone_fifth_sixth_zero_cases_preserves t L j c n d h

example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneActualSuccessorHistory t V v) :
    OriginalC2BOneSixthZeroHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_original_c2_bone_sixth_zero t V v old

example
    (t V : Nat) (v : Nat → Nat)
    (h : OriginalC2BOneSixthZeroHistory t V v) :
    OriginalC2BOneActualSuccessorHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.original_c2_bone_sixth_zero_preserves t V v h

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneActualSuccessor t W L K g d p) :
    IncomingSeventeenC2BOneSixthZero t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero t W L K g d p old

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingSeventeenC2BOneSixthZero t W L K g d p) :
    IncomingSeventeenC2BOneActualSuccessor t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero_preserves t W L K g d p h

example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneSixthZero t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.first_hit_k1_c2_bone_sixth_zero t W L g d hseg

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_bone_fifth_sixth_zero_cases
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_bone_fifth_sixth_zero_cases
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.bone_fifth_sixth_zero_cases_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.bone_fifth_sixth_zero_cases_preserves
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_original_c2_bone_sixth_zero
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_original_c2_bone_sixth_zero
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.original_c2_bone_sixth_zero_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.original_c2_bone_sixth_zero_preserves
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero_preserves
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero_preserves
#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.first_hit_k1_c2_bone_sixth_zero
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.first_hit_k1_c2_bone_sixth_zero

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_bone_fifth_sixth_zero_cases
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.bone_fifth_sixth_zero_cases_preserves
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.refine_original_c2_bone_sixth_zero
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.original_c2_bone_sixth_zero_preserves
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.incoming_seventeen_c2_bone_sixth_zero_preserves
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero.first_hit_k1_c2_bone_sixth_zero
