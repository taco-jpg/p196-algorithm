import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps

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

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneAcceptedMapsHistory t V v) :
    OriginalC2BOneEarlierMapsHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.refine_original_c2_bone_earlier_maps t V v old

#print Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.refine_original_c2_bone_earlier_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.refine_original_c2_bone_earlier_maps

example
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BOneEarlierMapsHistory t V v) :
    OriginalC2BOneAcceptedMapsHistory t V v :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.original_c2_bone_earlier_maps_preserves_history t V v history

#print Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.original_c2_bone_earlier_maps_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.original_c2_bone_earlier_maps_preserves_history

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneAcceptedMaps t W L K g d p) :
    IncomingSeventeenC2BOneEarlierMaps t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps t W L K g d p old

#print Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps

example
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneEarlierMaps t W L K g d p) :
    IncomingSeventeenC2BOneAcceptedMaps t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps_preserves_history t W L K g d p history

#print Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps_preserves_history

example
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneEarlierMaps t W L K g d p :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.first_hit_k1_c2_bone_earlier_maps t W L g d hseg

#print Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.first_hit_k1_c2_bone_earlier_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.first_hit_k1_c2_bone_earlier_maps

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.refine_original_c2_bone_earlier_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.original_c2_bone_earlier_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.incoming_seventeen_c2_bone_earlier_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps.first_hit_k1_c2_bone_earlier_maps
