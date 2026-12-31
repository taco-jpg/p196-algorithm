import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps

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

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (_history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (_outer : OriginalC2OuterBitFrame L s J a h r q u)
    (_old : OriginalC2BZeroForcedGrowingHistory t V v),
    OriginalC2BOneAcceptedMapsHistory t V v := @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.refine_original_c2_bone_accepted_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.refine_original_c2_bone_accepted_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.refine_original_c2_bone_accepted_maps

example : ∀ (t V : Nat) (v : Nat → Nat)
    (_history : OriginalC2BOneAcceptedMapsHistory t V v),
    OriginalC2BZeroForcedGrowingHistory t V v := @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.original_c2_bone_accepted_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.original_c2_bone_accepted_maps_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.original_c2_bone_accepted_maps_preserves_history

example : ∀ (t W L K : Nat) (g d p : Nat → Nat)
    (_old : IncomingSeventeenC2BZeroForcedGrowing t W L K g d p),
    IncomingSeventeenC2BOneAcceptedMaps t W L K g d p := @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps

example : ∀ (t W L K : Nat) (g d p : Nat → Nat)
    (_history : IncomingSeventeenC2BOneAcceptedMaps t W L K g d p),
    IncomingSeventeenC2BZeroForcedGrowing t W L K g d p := @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps_preserves_history

example : ∀ (t W L : Nat) (g d : Nat → Nat)
    (_hseg : FirstHitSegment t W L g d),
    ∃ p K, IncomingSeventeenC2BOneAcceptedMaps t W L K g d p := @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.first_hit_k1_c2_bone_accepted_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.first_hit_k1_c2_bone_accepted_maps
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.first_hit_k1_c2_bone_accepted_maps

#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.refine_original_c2_bone_accepted_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.original_c2_bone_accepted_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.incoming_seventeen_c2_bone_accepted_maps_preserves_history
#check @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps.first_hit_k1_c2_bone_accepted_maps
