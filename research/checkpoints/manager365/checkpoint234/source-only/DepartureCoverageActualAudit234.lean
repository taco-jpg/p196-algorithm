import P196.Direct196Nongrowth.KFourUnitFourDepartureCoverageActual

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

open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore

open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionActual
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBoundaryTerminalCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01TerminalActual
open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderActual
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual
open Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourDepartureCoverageActual

set_option autoImplicit false
set_option Elab.async false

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
  (((  (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderReduction t L W U V R M e g b x z y) ∧
    SameRetainedElevenBoundary t L W U V R M e g b x z y) ∧
    SameRetainedQ01Terminal t L W U V R M e g b x z y) ∧
    SameRetainedQ01Order t L W U V R M e g b x z y) ∧
    SameRetainedOddDepartureCoverage t L W U V R M e g b x z y) ∧
    SameRetainedDepartureCoverage t L W U V R M e g b x z y := by
  exact same_supplied_zero_third_departure_coverage
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp

example (t L W U V R M : Nat) (e g b x z y : Nat → Nat) : Prop :=
  SameRetainedDepartureCoverage t L W U V R M e g b x z y

#check @same_supplied_zero_third_departure_coverage
#print axioms same_supplied_zero_third_departure_coverage
#check @SameRetainedDepartureCoverage
#print axioms SameRetainedDepartureCoverage
