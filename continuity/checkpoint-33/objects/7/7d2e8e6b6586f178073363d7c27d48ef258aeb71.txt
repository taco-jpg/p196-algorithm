import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor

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

example
    (t L j c n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hsixth : BOneSixthCases j c n (columnSum d L 5))
    (old : BOneFifthEarlierHistory t L j c n d) :
    BOneFifthActualSuccessorCases t L j c n d :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_bone_fifth_actual_successor_cases t L j c n d hd hsixth old

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_bone_fifth_actual_successor_cases
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_bone_fifth_actual_successor_cases

example
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFifthActualSuccessorCases t L j c n d) :
    BOneFifthEarlierHistory t L j c n d :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.bone_fifth_actual_successor_cases_preserves_history t L j c n d history

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.bone_fifth_actual_successor_cases_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.bone_fifth_actual_successor_cases_preserves_history

example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneEarlierMapsHistory t V v) :
    OriginalC2BOneActualSuccessorHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_original_c2_bone_actual_successor t V v old

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_original_c2_bone_actual_successor
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_original_c2_bone_actual_successor

example
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BOneActualSuccessorHistory t V v) :
    OriginalC2BOneEarlierMapsHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.original_c2_bone_actual_successor_preserves_history t V v history

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.original_c2_bone_actual_successor_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.original_c2_bone_actual_successor_preserves_history

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneEarlierMaps t W L K g d p) :
    IncomingSeventeenC2BOneActualSuccessor t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor t W L K g d p old

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneActualSuccessor t W L K g d p) :
    IncomingSeventeenC2BOneEarlierMaps t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor_preserves_history t W L K g d p history

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor_preserves_history

example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneActualSuccessor t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.first_hit_k1_c2_bone_actual_successor t W L g d hseg

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.first_hit_k1_c2_bone_actual_successor
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.first_hit_k1_c2_bone_actual_successor


#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_bone_fifth_actual_successor_cases
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.bone_fifth_actual_successor_cases_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.refine_original_c2_bone_actual_successor
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.original_c2_bone_actual_successor_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.incoming_seventeen_c2_bone_actual_successor_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor.first_hit_k1_c2_bone_actual_successor
