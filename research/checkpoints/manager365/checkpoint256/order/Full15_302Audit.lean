import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZLowPulse; full explicit arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZLowPulse t L W U V R M e g b x z y ↔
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
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_pulse; full explicit arguments: 29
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
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_pulse t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Boundary; all 13 explicit inputs
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Boundary t L W U V R M e g b x z y ↔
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
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3; all 29 explicit inputs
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
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3 t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Centre t L W U V R M e g b x z y ↔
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
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)) := by
  exact Iff.rfl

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
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y ↔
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
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))) := by
  exact Iff.rfl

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
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre_room t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3SourceSix; all 13 explicit inputs; full predicate body
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y ↔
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
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → columnSum x V 4 = 4 →
              CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
                (columnSum e L) V U ∧
              6 < k ∧ 10 ≤ columnSum e L k ∧
              row3 (columnSum e L) (U + 1) k ≤ 9 ∧
              ((columnSum u J) 4 = 2 ∧ (columnSum u J) 5 = 6 ∧
      (∀ i, 4 ≤ i → i < 6 → (columnSum u J) i ≤ 9) ∧
      15 ≤ (columnSum u J) 6 ∧ (columnSum u J) 6 ≤ 18 ∧ carry (columnSum u J) 6 = 0 ∧ carry (columnSum u J) 7 = 1 ∧
      backCarry (columnSum u J) K 6 = 1 ∧
      (columnSum v J) 6 + 20 = 2 * (columnSum u J) 6 + backCarry (columnSum u J) K 7 ∧
      10 ≤ (columnSum v J) 6 ∧ (columnSum v J) 6 ≤ 17 ∧ carry (columnSum v J) 7 = 1 ∧
      (columnSum w K) 6 + 19 = 2 * (columnSum v J) 6 + backCarry (columnSum v J) K 7 ∧
      1 ≤ (columnSum w K) 6 ∧ (columnSum w K) 6 ≤ 16) ∧
              ReverseNineCut (columnSum x V) (columnSum b U) (columnSum g W) V U 6 ∧
              ∃ s, 6 ≤ s ∧ s < k ∧
                ReverseContinuationForm (columnSum x V) (columnSum b U)
                  (columnSum g W) (columnSum e L) V U s k ∧
                (∀ i, 2 ≤ i → i < s → columnSum e L i = 0) ∧
                (∀ i, 6 ≤ i → i < s →
                  columnSum x V i = 9 ∧ columnSum b U i = 9 ∧
                  columnSum g W i = 9 ∧ columnSum e L i = 0 ∧
                  ReverseNineCut (columnSum x V) (columnSum b U)
                    (columnSum g W) V U i))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_source_six; all 29 explicit inputs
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
    (    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_source_six t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.actual_three_four_ten_source_lower; all 8 explicit inputs
example
    (t J : Nat) (u : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u J)
    (hJ5 : 5 ≤ J)
    (h0 : columnSum u J 0 = 3)
    (h1 : columnSum u J 1 = 4)
    (h2 : columnSum u J 2 = 10) :
    13 ≤ t ∧ 8 ≤ columnSum u J 3 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.actual_three_four_ten_source_lower t J u hu hJ5 h0 h1 h2

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3TwoStepExclusion; entire predicate body, all 13 explicit inputs
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3TwoStepExclusion t L W U V R M e g b x z y ↔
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
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → columnSum x V 4 = 4 →
              CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
                (columnSum e L) V U ∧
              6 < k ∧ 10 ≤ columnSum e L k ∧
              row3 (columnSum e L) (U + 1) k ≤ 9 ∧
              ((columnSum u J) 4 = 2 ∧ (columnSum u J) 5 = 6 ∧
      (∀ i, 4 ≤ i → i < 6 → (columnSum u J) i ≤ 9) ∧
      15 ≤ (columnSum u J) 6 ∧ (columnSum u J) 6 ≤ 18 ∧ carry (columnSum u J) 6 = 0 ∧ carry (columnSum u J) 7 = 1 ∧
      backCarry (columnSum u J) K 6 = 1 ∧
      (columnSum v J) 6 + 20 = 2 * (columnSum u J) 6 + backCarry (columnSum u J) K 7 ∧
      10 ≤ (columnSum v J) 6 ∧ (columnSum v J) 6 ≤ 17 ∧ carry (columnSum v J) 7 = 1 ∧
      (columnSum w K) 6 + 19 = 2 * (columnSum v J) 6 + backCarry (columnSum v J) K 7 ∧
      1 ≤ (columnSum w K) 6 ∧ (columnSum w K) 6 ≤ 16) ∧
              ReverseNineCut (columnSum x V) (columnSum b U) (columnSum g W) V U 6 ∧
              ∃ s, 6 ≤ s ∧ s < k ∧
                ReverseContinuationForm (columnSum x V) (columnSum b U)
                  (columnSum g W) (columnSum e L) V U s k ∧
                (∀ i, 2 ≤ i → i < s → columnSum e L i = 0) ∧
                (∀ i, 6 ≤ i → i < s →
                  columnSum x V i = 9 ∧ columnSum b U i = 9 ∧
                  columnSum g W i = 9 ∧ columnSum e L i = 0 ∧
                  ReverseNineCut (columnSum x V) (columnSum b U)
                    (columnSum g W) V U i))
          ∧ (13 ≤ t ∧ 8 ≤ columnSum u J 3 ∧
            (columnSum u J r ≤ 4 → r ≠ 3))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_two_step_exclusion; all 29 explicit inputs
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
    ((    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3TwoStepExclusion t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_two_step_exclusion t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedZeroThirdOrderFromTwoPredecessors; entire predicate body, all 13 explicit inputs
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedZeroThirdOrderFromTwoPredecessors t L W U V R M e g b x z y ↔
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_zero_third_order_from_two_predecessors; all 29 explicit inputs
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
    (((    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3TwoStepExclusion t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderFromTwoPredecessors t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_zero_third_order_from_two_predecessors t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZLowPulse
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_pulse
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Boundary
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Centre
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3CentreRoom
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre_room

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3SourceSix
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_source_six

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.actual_three_four_ten_source_lower
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3TwoStepExclusion
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_two_step_exclusion

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedZeroThirdOrderFromTwoPredecessors
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_zero_third_order_from_two_predecessors
