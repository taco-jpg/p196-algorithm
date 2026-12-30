import P196.Direct196Nongrowth.KFourUnitFourZeroThirdDownstreamActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore


open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore

open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual

set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.KFourUnitFourZeroThirdSelectorActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdEighteenBoundaryCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

open Direct196Nongrowth.KFourUnitFourZeroThirdDownstreamActual

example (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  DownstreamBoundaryResidual P Q Z Y A B G E K V U m j k

example (t L W U V R M : Nat) (e g b x z y : Nat → Nat) : Prop :=
  SameRetainedZeroThirdDownstream t L W U V R M e g b x z y

example
(t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y :=
  same_supplied_zero_third_downstream t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms DownstreamBoundaryResidual
#print axioms SameRetainedZeroThirdDownstream
#print axioms same_supplied_zero_third_downstream

example (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  EarliestYDownstream P Q Z Y A B G E K V U m j k

example (t L W U V R M : Nat) (e g b x z y : Nat → Nat) : Prop :=
  SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y

example
(t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y :=
  @same_supplied_zero_third_y_exit_downstream
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms EarliestYDownstream
#print axioms SameRetainedZeroThirdYExitDownstream
#print axioms same_supplied_zero_third_y_exit_downstream

example
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  @EarliestYSevenContinuation P Q Z Y A B G E K V U m j k

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  @SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y

example
(t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
  (  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y :=
  @same_supplied_zero_third_seven_continuation t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms EarliestYSevenContinuation
#print axioms SameRetainedZeroThirdSevenContinuation
#print axioms same_supplied_zero_third_seven_continuation

example
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  @EarliestYWithoutEighteen P Q Z Y A B G E K V U m j k

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  @SameRetainedZeroThirdEighteenExclusion t L W U V R M e g b x z y

example
(t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
  (  (  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdEighteenExclusion t L W U V R M e g b x z y :=
  @same_supplied_zero_third_eighteen_exclusion t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms EarliestYWithoutEighteen
#print axioms SameRetainedZeroThirdEighteenExclusion
#print axioms same_supplied_zero_third_eighteen_exclusion

example
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  @EarliestYSeventeenPorts P Q Z Y A B G E K V U m j k

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  @SameRetainedZeroThirdSeventeenPorts t L W U V R M e g b x z y

example
(t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
  (
  (  (  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdEighteenExclusion t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdSeventeenPorts t L W U V R M e g b x z y :=
  @same_supplied_zero_third_seventeen_ports t L W U V R M d e g b x z y
    hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms EarliestYSeventeenPorts
#print axioms SameRetainedZeroThirdSeventeenPorts
#print axioms same_supplied_zero_third_seventeen_ports
