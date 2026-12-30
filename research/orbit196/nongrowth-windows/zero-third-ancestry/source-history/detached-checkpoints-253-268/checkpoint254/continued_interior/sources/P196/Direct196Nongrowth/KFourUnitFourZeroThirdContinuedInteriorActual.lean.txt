import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdContinuedInteriorCore

/-!
The whole SourceSplice conclusion 和 literal original29 caller are retained.
The SAME u/r witness gains only the strict continued-interior row implication.
The m<=j branch is preserved; the other branch supplies j<m without a new premise.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdContinuedInteriorActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual
open Direct196Nongrowth.KFourUnitFourZeroThirdContinuedInteriorCore

def SameRetainedContinuedInterior (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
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
          (r + 1 < j →
            columnSum v J r = 6 ∧ columnSum w K r = 12 ∧
              columnSum z R r = 7 ∧ columnSum w K (r - 1) = 4) ∧
          (16 ≤ columnSum z R r → r = j) ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q ∧
              (q < r → SourcePulseAlternative (columnSum u J) (columnSum v J) K r q) ∧
              (∀ c, q < c → c < r →
                carry (columnSum u J) c = 1 →
                carry (columnSum u J) (c + 1) = 0 →
                SourceReturnTransition (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M) K r c))

theorem same_supplied_continued_interior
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
    (((((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y) ∧
    SameRetainedSourceReturn t L W U V R M e g b x z y) ∧
      SameRetainedSourceSplice t L W U V R M e g b x z y) ∧
      SameRetainedContinuedInterior t L W U V R M e g b x z y := by
  have hOld := same_supplied_source_splice
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hBad : j < m := by omega
    have hPrior := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero
    rcases hPrior with hGood | hPrior
    · exact Or.inl hGood
    · apply Or.inr
      obtain ⟨u, hu, hMap, hNG, hPorts, r, hClass, hAtJ, hRefine⟩ := hPrior
      rcases hTail with ⟨_hj, _hjU, _room, _bBand, _eBand, _cut, _exit,
        _jk, _kU, _half, _highE, hABand, _rest⟩
      have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
        intro i hi hj
        exact (hABand i hi hj).1
      refine ⟨u, hu, hMap, hNG, hPorts, r, hClass, ?_, hAtJ, hRefine⟩
      intro hInterior
      exact continued_interior_exit_row
        (columnSum u J) (columnSum v J) (columnSum w K)
        (columnSum z R) (columnSum y M) (columnSum x V)
        K m j r hRows hFirst hBand hBad hClass hInterior

#print axioms SameRetainedContinuedInterior
#print axioms same_supplied_continued_interior

end Direct196Nongrowth.KFourUnitFourZeroThirdContinuedInteriorActual
