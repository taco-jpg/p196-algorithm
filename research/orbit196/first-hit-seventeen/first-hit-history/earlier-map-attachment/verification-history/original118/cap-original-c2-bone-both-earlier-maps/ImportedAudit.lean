import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps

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
open Actual196C2BOneGrowingEarlier
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps
open Actual196C2BOneNongrowingEarlier
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps

example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneEarlierMapsHistory t V v) :
    OriginalC2BOneBothEarlierMapsHistory t V v := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.refine_original_c2_bone_both_earlier_maps t V v old

example
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BOneBothEarlierMapsHistory t V v) :
    OriginalC2BOneEarlierMapsHistory t V v := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.original_c2_bone_both_earlier_maps_preserves_history t V v history

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneEarlierMaps t W L K g d p) :
    IncomingSeventeenC2BOneBothEarlierMaps t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.incoming_seventeen_c2_bone_both_earlier_maps t W L K g d p old

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneBothEarlierMaps t W L K g d p) :
    IncomingSeventeenC2BOneEarlierMaps t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.incoming_seventeen_c2_bone_both_earlier_maps_preserves_history t W L K g d p history

example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneBothEarlierMaps t W L K g d p := by
  exact Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.first_hit_k1_c2_bone_both_earlier_maps t W L g d hseg

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.refine_original_c2_bone_both_earlier_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.original_c2_bone_both_earlier_maps_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.incoming_seventeen_c2_bone_both_earlier_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.incoming_seventeen_c2_bone_both_earlier_maps_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.first_hit_k1_c2_bone_both_earlier_maps

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.refine_original_c2_bone_both_earlier_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.original_c2_bone_both_earlier_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.incoming_seventeen_c2_bone_both_earlier_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.incoming_seventeen_c2_bone_both_earlier_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlierMaps.first_hit_k1_c2_bone_both_earlier_maps
