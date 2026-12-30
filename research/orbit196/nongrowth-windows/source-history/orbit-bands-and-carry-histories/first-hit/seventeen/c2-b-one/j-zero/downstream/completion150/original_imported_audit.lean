import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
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

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing
open Actual196C2BOneFifthCoupling

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFifths
open Actual196C2BOneSixthCoupling

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixths
open Actual196C2BOneGrowingEarlier
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlier
open Actual196C2BOneGrowingSixths

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingSixths
open Actual196C2BOneGrowingTerminalIncoming

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingIncoming
open Actual196C2BZeroEmittedNine Actual196C2BOneEmittedBridge

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted
open Actual196C2BOneJOneGrowingObstruction Actual196C2BZeroEmittedWindow

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingJZero
open Actual196C2BOneJZeroDownstream

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream

example : (∀ (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (_history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (_outer : OriginalC2OuterBitFrame L s J a h r q u)
    (_old : OriginalC2BOneGrowingJZeroHistory t V J v u q r h a),
    OriginalC2BOneJZeroDownstreamHistory t V J v u q r h a) :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.refine_original_c2_bone_jzero_downstream

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.refine_original_c2_bone_jzero_downstream
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.refine_original_c2_bone_jzero_downstream

example : (∀ (t K V J j c n : Nat) (digits z y bd v u q r h arow : Nat → Nat)
    (_history : BOneFifthJZeroDownstreamHistory t K V J j c n
      digits z y bd v u q r h arow),
    BOneFifthJZeroHistory t K V J j c n
      digits z y bd v u q r h arow) :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.bone_fifth_jzero_downstream_preserves_history

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.bone_fifth_jzero_downstream_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.bone_fifth_jzero_downstream_preserves_history

example : (∀ (t V J : Nat) (v u q r h arow : Nat → Nat)
    (_history : OriginalC2BOneJZeroDownstreamHistory t V J v u q r h arow),
    OriginalC2BOneGrowingJZeroHistory t V J v u q r h arow) :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.original_c2_bone_jzero_downstream_preserves_history

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.original_c2_bone_jzero_downstream_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.original_c2_bone_jzero_downstream_preserves_history

example : (∀ (t W L K : Nat) (g d p : Nat → Nat)
    (_old : IncomingSeventeenC2BOneGrowingJZero t W L K g d p),
    IncomingSeventeenC2BOneJZeroDownstream t W L K g d p) :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.incoming_seventeen_c2_bone_jzero_downstream

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.incoming_seventeen_c2_bone_jzero_downstream
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.incoming_seventeen_c2_bone_jzero_downstream

example : (∀ (t W L K : Nat) (g d p : Nat → Nat)
    (_history : IncomingSeventeenC2BOneJZeroDownstream t W L K g d p),
    IncomingSeventeenC2BOneGrowingJZero t W L K g d p) :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.incoming_seventeen_c2_bone_jzero_downstream_preserves_history

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.incoming_seventeen_c2_bone_jzero_downstream_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.incoming_seventeen_c2_bone_jzero_downstream_preserves_history

example : (∀ (t W L : Nat) (g d : Nat → Nat)
    (_hseg : FirstHitSegment t W L g d),
    ∃ p K, IncomingSeventeenC2BOneJZeroDownstream t W L K g d p) :=
  Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.first_hit_k1_c2_bone_jzero_downstream

#check Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.first_hit_k1_c2_bone_jzero_downstream
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream.first_hit_k1_c2_bone_jzero_downstream

