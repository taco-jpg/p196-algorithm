import P196.Direct196Nongrowth.KFourUnitFourZeroRunProgressActual
import P196.Direct196Nongrowth.KFourUnitFourZeroRunBarrier

/-! The exact original29 header and whole prior result remain first.
The universal SAME-row consumer is instantiated with the retained w/s
tuple; it does not choose a new existential witness.
SOURCE_ONLY_UNCOMPILED; full actual context remains UNBOUND. -/
namespace Direct196Nongrowth.KFourUnitFourZeroRunBarrierActual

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

set_option autoImplicit false
set_option Elab.async false

/-- Literal existing canonical digit-join proof, renamed locally.
Donor: frozen SecondBoundaryPauseActual43ea2dd1. -/
private theorem same_step_columns_for_zero_barrier (n m N W : Nat) (d e : Nat → Nat)
    (hd : Canonical n d N) (he : Canonical m e W) (hs : step n = m) :
    nextWidth (columnSum d N) N = W ∧
      ∀ i, i < W → nextColumns (columnSum d N) N i = columnSum e W i := by
  obtain ⟨f, hf, hcolumns⟩ := representation_next n d (columnSum d N) N hd
    (by intro i hi; rfl)
  have hf' : Canonical m f (nextWidth (columnSum d N) N) := by
    simpa only [hs] using hf
  obtain ⟨hw, hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hf' he
  refine ⟨hw, ?_⟩
  intro i hi
  have hc := hcolumns i (by omega)
  rw [hw] at hc
  have hlow := hdigits i (by omega)
  have hhigh := hdigits (W - 1 - i) (by omega)
  simpa only [columnSum, reflected, hlow, hhigh] using hc.symm


theorem same_supplied_zero_run_barrier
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
        ¬ (∀ a, i + 8 ≤ a → a < i + 8 + n → columnSum g W a = 0)) := by
  have hOld := same_supplied_zero_run_law
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro Q i hi hPorts hBNine hGZero n hn hRoom hBand
  have hColumns := same_step_columns_for_zero_barrier
    (orbit 196 (t - 6)) (orbit 196 (t - 5)) V U x b hx hb hXB
  have hCoupled :
      CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
        (columnSum e L) V U := by
    have hBng : carry (columnSum b U) U = 0 := by
      rcases hmodes with h | h
      · exact h.1
      · have hNine := h.2.1
        omega
    have hUW : U = W := by
      simpa only [nextWidth, hBng, if_true] using hwidth
    subst W
    have hUL := hF.incoming_width
    subst L
    let E := columnSum e (U + 1)
    have haE : Admissible (U + 1) E :=
      NormalizationBridge.canonical_admissible _ _ _ hF.full.profiled.run.start
    have hcar := hF.full.profiled.run.literal_carries t (U + 1) 4 d e
    have hz0 : carry E (U + 1) = 0 := hcar.1
    have hz1 : carry (row1 E (U + 1)) (U + 1) = 0 := hcar.2.1 (by omega)
    have hz2 : carry (row2 E (U + 1)) (U + 1) = 0 := hcar.2.2.1 (by omega)
    have hfinal : ∀ i, i < U + 1 → row3 E (U + 1) i ≤ 9 := by
      intro i hi
      have h := hF.full.profiled.final_low i hi
      have z1 : carry (nextColumns E (U + 1)) (U + 1) = 0 := hz1
      simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs, nextWidth,
        hz0, z1, if_true, Nat.reduceSub] using h
    refine ⟨NormalizationBridge.canonical_admissible _ _ _ hx,
      hp.1.1.2.2.1, hp.1.1.1, hColumns.2, ?_, ?_⟩
    · exact ⟨NormalizationBridge.canonical_admissible _ _ _ hb,
        NormalizationBridge.canonical_admissible _ _ _ hF.incoming,
        hBng, hF.incoming_carry, hcolumns, hF.incoming_columns⟩
    · exact ⟨haE, hz0, hz1, hz2, hfinal⟩
  have hVpos : 0 < V :=
    (NormalizationBridge.canonical_admissible _ _ _ hx).1
  have hV : (V - 1) + 1 = V := by omega
  have hSame : CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
      (columnSum e L) ((V - 1) + 1) U := by
    simpa only [hV] using hCoupled
  exact large_eight_zero_no_one_bridge_stable_run Q (columnSum z R)
    (columnSum y M) (columnSum x V) (columnSum b U)
    (columnSum g W) (columnSum e L) (V - 1) U i n
    hSame hi hPorts hBNine hGZero hn hRoom hBand

theorem same_supplied_zero_run_barrier_old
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
    ((((((((((((((((((((((((columnSum e L 1 = 1 →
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
    ZeroRunLaw (columnSum b U) (columnSum g W) (columnSum e L) U := by
  exact (same_supplied_zero_run_barrier
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp).1

#print axioms same_supplied_zero_run_barrier
#print axioms same_supplied_zero_run_barrier_old


/-- The old original29 result and every old selector remain first.
Every supplied positive bridge on the SAME retained rows has the finite
relation path and both true terminal zero alternatives. Reachability
of a local relation loop is not inferred. -/
theorem same_supplied_bridge_relation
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
    (hp : RetainedIncomingPorts U V R M b x z y) : ((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
        (columnSum g W) (columnSum e L) V U (i + 6) r) := by
  have hOld := same_supplied_zero_run_barrier
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro Q i r hi hPorts hBNine hGZero hr hRoom hPositive hExit
  have hColumns := same_step_columns_for_zero_barrier
    (orbit 196 (t - 6)) (orbit 196 (t - 5)) V U x b hx hb hXB
  have hCoupled :
      CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
        (columnSum e L) V U := by
    have hBng : carry (columnSum b U) U = 0 := by
      rcases hmodes with h | h
      · exact h.1
      · have hNine := h.2.1
        omega
    have hUW : U = W := by
      simpa only [nextWidth, hBng, if_true] using hwidth
    subst W
    have hUL := hF.incoming_width
    subst L
    let E := columnSum e (U + 1)
    have haE : Admissible (U + 1) E :=
      NormalizationBridge.canonical_admissible _ _ _ hF.full.profiled.run.start
    have hcar := hF.full.profiled.run.literal_carries t (U + 1) 4 d e
    have hz0 : carry E (U + 1) = 0 := hcar.1
    have hz1 : carry (row1 E (U + 1)) (U + 1) = 0 := hcar.2.1 (by omega)
    have hz2 : carry (row2 E (U + 1)) (U + 1) = 0 := hcar.2.2.1 (by omega)
    have hfinal : ∀ i, i < U + 1 → row3 E (U + 1) i ≤ 9 := by
      intro i hi
      have h := hF.full.profiled.final_low i hi
      have z1 : carry (nextColumns E (U + 1)) (U + 1) = 0 := hz1
      simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs, nextWidth,
        hz0, z1, if_true, Nat.reduceSub] using h
    refine ⟨NormalizationBridge.canonical_admissible _ _ _ hx,
      hp.1.1.2.2.1, hp.1.1.1, hColumns.2, ?_, ?_⟩
    · exact ⟨NormalizationBridge.canonical_admissible _ _ _ hb,
        NormalizationBridge.canonical_admissible _ _ _ hF.incoming,
        hBng, hF.incoming_carry, hcolumns, hF.incoming_columns⟩
    · exact ⟨haE, hz0, hz1, hz2, hfinal⟩
  have hVpos : 0 < V :=
    (NormalizationBridge.canonical_admissible _ _ _ hx).1
  have hV : (V - 1) + 1 = V := by omega
  have hSame : CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
      (columnSum e L) ((V - 1) + 1) U := by
    simpa only [hV] using hCoupled
  have hReport := same_post_zero_bridge Q (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    (V - 1) U i r hSame hi hPorts hBNine hGZero hr hRoom hPositive hExit
  simpa only [hV] using hReport

theorem same_supplied_bridge_relation_old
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
        ¬ (∀ a, i + 8 ≤ a → a < i + 8 + n → columnSum g W a = 0)) := by
  exact (same_supplied_bridge_relation
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp).1

#print axioms same_supplied_bridge_relation
#print axioms same_supplied_bridge_relation_old

end Direct196Nongrowth.KFourUnitFourZeroRunBarrierActual
