import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted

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

set_option autoImplicit false

example : ∀ (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BOneGrowingIncomingHistory t V v),
    OriginalC2BOneEmittedHistory t V J v u q r h a :=
  @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.refine_original_c2_bone_emitted

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.refine_original_c2_bone_emitted

example : ∀ (t K V J j c n : Nat) (digits z y bd v u q r h arow : Nat → Nat)
    (history : BOneFifthEmittedHistory t K V J j c n
      digits z y bd v u q r h arow),
    BOneFifthGrowingTerminalHistory t K j c n digits :=
  @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.bone_fifth_emitted_preserves_terminal

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.bone_fifth_emitted_preserves_terminal

example : ∀ (t V J : Nat) (v u q r h arow : Nat → Nat)
    (history : OriginalC2BOneEmittedHistory t V J v u q r h arow),
    OriginalC2BOneGrowingIncomingHistory t V v :=
  @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.original_c2_bone_emitted_preserves_history

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.original_c2_bone_emitted_preserves_history

example : ∀ (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneGrowingIncoming t W L K g d p),
    IncomingSeventeenC2BOneEmitted t W L K g d p :=
  @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.incoming_seventeen_c2_bone_emitted

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.incoming_seventeen_c2_bone_emitted

example : ∀ (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneEmitted t W L K g d p),
    IncomingSeventeenC2BOneGrowingIncoming t W L K g d p :=
  @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.incoming_seventeen_c2_bone_emitted_preserves_history

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.incoming_seventeen_c2_bone_emitted_preserves_history

example : ∀ (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d),
    ∃ p K, IncomingSeventeenC2BOneEmitted t W L K g d p :=
  @Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.first_hit_k1_c2_bone_emitted

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted.first_hit_k1_c2_bone_emitted
