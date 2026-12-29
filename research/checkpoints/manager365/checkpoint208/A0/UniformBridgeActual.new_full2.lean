import P196.Direct196Nongrowth.KFourUnitFourZeroRunBarrierActual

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
open Direct196Nongrowth.KFourUnitFourZeroMinimumPortsCore
open Direct196Nongrowth.KFourUnitFourZeroMinimumPortsActual
open Direct196Nongrowth.KFourUnitFourCentralDepartureCore
open Direct196Nongrowth.KFourUnitFourCentralDepartureActual
open Direct196Nongrowth.KFourUnitFourStrictDepartureCore
open Direct196Nongrowth.KFourUnitFourStrictDepartureActual
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumActual
open Direct196Nongrowth.KFourUnitFourFirstMixedExitCore
open Direct196Nongrowth.KFourUnitFourFirstMixedExitActual
open Direct196Nongrowth.KFourUnitFourAncestralWalkCore
open Direct196Nongrowth.KFourUnitFourExceptionalTransferCore
open Direct196Nongrowth.KFourUnitFourFirstExitContinuationCore
open Direct196Nongrowth.KFourUnitFourFirstExitContinuationActual
open Direct196Nongrowth.KFourUnitFourFirstExitReturnCore
open Direct196Nongrowth.KFourUnitFourFirstExitReturnActual
open Direct196Nongrowth.KFourUnitFourFirstExitBoundaryCore
open Direct196Nongrowth.KFourUnitFourFirstExitBoundaryActual
open Direct196Nongrowth.KFourUnitFourFirstExitEmissionCore
open Direct196Nongrowth.KFourUnitFourLastMixedCutCore
open Direct196Nongrowth.KFourUnitFourFirstExitEmissionActual
open Direct196Nongrowth.KFourUnitFourLastSecondBoundaryCore
open Direct196Nongrowth.KFourUnitFourLastSecondBoundaryActual
open Direct196Nongrowth.KFourUnitFourSecondBoundaryEmissionCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryEmissionActual
open Direct196Nongrowth.KFourUnitFourSecondBoundaryZeroCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryZeroCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryZeroActual
open Direct196Nongrowth.KFourUnitFourSecondBoundaryTerminalCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryTerminalActual
open Direct196Nongrowth.KFourUnitFourSecondBoundaryPauseCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryPauseActual
open Direct196Nongrowth.KFourUnitFourZeroRunProgress
open Direct196Nongrowth.KFourUnitFourZeroRunProgressActual
open Direct196Nongrowth.KFourUnitFourZeroRunBarrier
open Direct196Nongrowth.KFourUnitFourZeroRunBarrierActual

set_option autoImplicit false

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
    (hp : RetainedIncomingPorts U V R M b x z y) :  ((((((((((((((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroMinimumPorts t L W U V R M e g b x z y) ∧
    OriginalCentralMinimum t L W U V R M e g b x z y) ∧
    (∀ j k,
      RetainedDepartureAt (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
      2 * j + 3 ≤ V)) ∧
    OriginalReflectedMinimum t L W U V R M e g b x z y) ∧
    OriginalFirstMixedExit t L W U V R M e g b x z y) ∧
    OriginalFirstExitContinuation t L W U V R M e g b x z y) ∧
    OriginalFirstExitReturn t L W U V R M e g b x z y) ∧
    OriginalFirstExitBoundary t L W U V R M e g b x z y) ∧
    OriginalFirstExitEmission t L W U V R M e g b x z y) ∧
    OriginalLastSecondBoundary t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryEmission t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZero t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryTerminal t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryPause t L W U V R M e g b x z y) ∧
    OriginalSecondBoundarySurvivors t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryFinal t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroSuccessor t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroTerminal t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroUnit t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroSmall t L W U V R M e g b x z y) ∧
    ZeroRunLaw (columnSum b U) (columnSum g W) (columnSum e L) U) ∧
    (∀ (Q : Nat → Nat) (i : Nat),
      i + 5 < V - 1 →
      LargeEightZeroSmallPorts Q (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        (V - 1) U i →
      columnSum b U (i + 5) = 9 → columnSum g W (i + 6) = 0 →
      ∀ n, 2 ≤ n → i + 8 + n ≤ U →
        ¬ (∀ a, i + 8 ≤ a → a < i + 8 + n → columnSum g W a = 0))) ∧
    (∀ (Q : Nat → Nat) (i r : Nat),
      i + 5 < V - 1 →
      LargeEightZeroSmallPorts Q (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        (V - 1) U i →
      columnSum b U (i + 5) = 9 → columnSum g W (i + 6) = 0 →
      2 ≤ r → i + 8 + r < U →
      (∀ k, 0 < k → k ≤ r → 0 < columnSum g W (i + 6 + k)) →
      (columnSum g W (i + 7 + r) = 0 ∧ columnSum g W (i + 8 + r) = 0) →
      PostZeroBridgeReport (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) V U (i + 6) r) :=
  same_supplied_bridge_relation t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms same_supplied_bridge_relation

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
    (((((((((((((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroMinimumPorts t L W U V R M e g b x z y) ∧
    OriginalCentralMinimum t L W U V R M e g b x z y) ∧
    (∀ j k,
      RetainedDepartureAt (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
      2 * j + 3 ≤ V)) ∧
    OriginalReflectedMinimum t L W U V R M e g b x z y) ∧
    OriginalFirstMixedExit t L W U V R M e g b x z y) ∧
    OriginalFirstExitContinuation t L W U V R M e g b x z y) ∧
    OriginalFirstExitReturn t L W U V R M e g b x z y) ∧
    OriginalFirstExitBoundary t L W U V R M e g b x z y) ∧
    OriginalFirstExitEmission t L W U V R M e g b x z y) ∧
    OriginalLastSecondBoundary t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryEmission t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZero t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryTerminal t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryPause t L W U V R M e g b x z y) ∧
    OriginalSecondBoundarySurvivors t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryFinal t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroSuccessor t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroTerminal t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroUnit t L W U V R M e g b x z y) ∧
    OriginalSecondBoundaryZeroSmall t L W U V R M e g b x z y) ∧
    ZeroRunLaw (columnSum b U) (columnSum g W) (columnSum e L) U) ∧
    (∀ (Q : Nat → Nat) (i : Nat),
      i + 5 < V - 1 →
      LargeEightZeroSmallPorts Q (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        (V - 1) U i →
      columnSum b U (i + 5) = 9 → columnSum g W (i + 6) = 0 →
      ∀ n, 2 ≤ n → i + 8 + n ≤ U →
        ¬ (∀ a, i + 8 ≤ a → a < i + 8 + n → columnSum g W a = 0)) :=
  same_supplied_bridge_relation_old t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms same_supplied_bridge_relation_old
