import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual

example (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hLow : carry S i = 1) (hNext : carry S (i + 1) = 0) :
    S i ≤ 4 ∧ backCarry S K i = 0 ∧
      P i = 2 * S i + 1 + backCarry S K (i + 1) :=
  Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.source_one_return_ports S P K i h hLow hNext

example (S P : Nat → Nat) (K q d : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseReturnAt S P K q d ↔
    (q < d ∧ (∀ i, q + 1 ≤ i → i ≤ d → carry S i = 1) ∧
    carry S (d + 1) = 0 ∧ S d ≤ 4 ∧ backCarry S K d = 0 ∧
    P d = 2 * S d + 1 + backCarry S K (d + 1)) := Iff.rfl

example (S P : Nat → Nat) (K r q : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseAlternative S P K r q ↔
    (r ≤ q + 5 ∨ ∃ d, d ≤ q + 5 ∧ d < r ∧ SourcePulseReturnAt S P K q d

/-- If the same first Y-high is not within five columns, the true source
carry returns to zero within five columns, with its complete local image.
No assertion is made that it remains zero after this first return. -/) := Iff.rfl

example (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q) (hqr : q < r) :
    SourcePulseAlternative S P K r q :=
  Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.reignition_before_exit_returns S P Q Z Y A K m j r q hS hNG hSP hRows hFirst hRe hqr

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual.SameRetainedSourcePulse t L W U V R M e g b x z y ↔
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q ∧
              (q < r → SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))) := Iff.rfl

example (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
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
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y :=
  Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual.same_supplied_source_pulse t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.source_one_return_ports
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseReturnAt
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseAlternative
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.reignition_before_exit_returns
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual.SameRetainedSourcePulse
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual.same_supplied_source_pulse
