import P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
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


/-! The same retained actual witnesses reject the exact projected control.
No new original29 premise or least-high/order condition is introduced. -/

def OriginalProjectedBridgeRejection (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat)    : Prop :=
    ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      FirstHighPorts (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum x V) K m ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          DeparturePortRestriction (columnSum v J) (columnSum w K)
            (columnSum x V) (columnSum e L) K m j k ∧
          CentralDepartureRestriction V U K m j k ∧
          2 * j + 3 ≤ V ∧
          (columnSum w K 2 = 0 → m = j →
            columnSum v J m = 14 →
            carry (columnSum v J) (K - 1 - m) = 1 →
            SourceNineMeetingBoundary (columnSum v J) (columnSum w K) K m) ∧
          (columnSum w K 2 = 0 → m ≤ j →
            columnSum v J m = 14 →
            carry (columnSum v J) (K - 1 - m) = 1 →
            columnSum w K (m - 2) = 9 →
            columnSum w K (m - 1) = 9 →
            ∃ r, m < r ∧ r ≤ j ∧ r < k ∧ columnSum w K r ≠ 9) ∧
          (columnSum w K 2 = 0 → m ≤ j →
            columnSum v J m = 14 →
            carry (columnSum v J) (K - 1 - m) = 1 →
            columnSum w K (m - 2) = 9 →
            columnSum w K (m - 1) = 9 →
            ∃ r0 r,
              m < r0 ∧ r0 ≤ j ∧ r0 < k ∧ columnSum w K r0 ≠ 9 ∧
              m < r ∧ r ≤ r0 ∧ r < k ∧ columnSum w K r ≠ 9 ∧
              (∀ i, m ≤ i → i < r → columnSum w K i = 9) ∧
              MixedNineCut (columnSum w K) (columnSum z R) (columnSum y M) K r ∧
              columnSum w K (r - 1) = 9 ∧
              FirstExitPorts (columnSum w K) (columnSum z R)
                (columnSum y M) (columnSum x V) K r ∧
              ((r < j ∧ columnSum x V r = 9 ∧
                InteriorExitCells (columnSum w K) (columnSum z R) (columnSum y M) K r ∧
                (carry (columnSum z R) (r + 1) = carry (columnSum z R) (K - r) ∨
                  carry (columnSum y M) (r + 1) = carry (columnSum y M) (K - r))) ∨
               (r = j ∧ TerminalExitCells (columnSum w K) (columnSum z R)
                 (columnSum y M) (columnSum x V) K r)) ∧
              (MiddleWalkResult (columnSum x V) (columnSum y M) (columnSum z R)
                  (K + 1) (r + 1) ∧
                TotalMiddlePath (columnSum x V) (columnSum y M) (columnSum z R)
                  (K + 1) (r + 1)) ∧
              (r < j →
                r + 1 = j ∨
                  (r + 1 < j ∧
                    ((columnSum w K r = 4 ∧ columnSum z R r = 14 ∧
                        columnSum y M r = 9) ∨
                      (columnSum w K r = 14 ∧ columnSum z R r = 4 ∧
                        columnSum y M r = 9)))) ∧
              (r < j →
                (r < j ∧ j ≤ r + 3) ∨
                  (r + 3 < j ∧
                    ShortMixedReturn (columnSum w K) (columnSum z R)
                      (columnSum y M) K r)) ∧
              (r < j →
                InteriorFirstExitCases (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) K r j) ∧
              (r + 1 = j →
                TerminalEmissionRefinement (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) (columnSum e L) K r) ∧
              (∃ s, m < s ∧ s < k ∧
                LastMixedExit (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) K r j s ∧
                (s < j →
                  InteriorFirstExitCases (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) K s j) ∧
                (s + 1 = j →
                  TerminalEmissionRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum e L) K s) ∧
                LastBoundaryRefinement (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) K r j s ∧
                (s + 2 = j →
                  SecondEmissionRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondZeroRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondTerminalRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondPauseRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundarySurvivors (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryFinalRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroSuccessorRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroTerminalRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroUnitRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroSmallRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  columnSum w K s = 14 →
                  columnSum x V (s + 2) = 8 →
                  columnSum x V (s + 4) = 0 →
                  columnSum b U (s + 5) = 9 →
                  columnSum g W (s + 6) = 0 →
                  ∀ r, 2 ≤ r → s + 8 + r < U →
                    (∀ k, 0 < k → k ≤ r → 0 < columnSum g W (s + 6 + k)) →
                    (columnSum g W (s + 7 + r) = 0 ∧
                      columnSum g W (s + 8 + r) = 0) →
                    PostZeroBridgeReport (columnSum x V) (columnSum b U)
                      (columnSum g W) (columnSum e L) V U (s + 6) r ∧
                    ¬ (columnSum x V (s + 6) = 1 ∧
                      columnSum x V (s + 7) = 6 ∧
                      columnSum x V (s + 8) = 5)))))

theorem same_supplied_bridge_control_rejection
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
    (((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
        (columnSum g W) (columnSum e L) V U (i + 6) r)) ∧
    OriginalProjectedBridgeRejection t L W U V R M e g b x z y := by
  have hOld := same_supplied_bridge_relation
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  obtain ⟨w, K, v, J, hKeep, hRows, m, hFirst, hLowDigit, hHighDigit,
    hPair, hPrevious, hGrowing, hZeroPosition, hNinePosition, hPorts, hDeparture⟩ :=
      hOld.1.1.1.2
  refine ⟨w, K, v, J, hKeep, hRows, m, hFirst, hLowDigit, hHighDigit,
    hPair, hPrevious, hGrowing, hZeroPosition, hNinePosition, hPorts, ?_⟩
  intro he
  obtain ⟨j, k, hTail, hAlternatives, hNineOrder, hRelative,
    hCentral, hStrict, hMeeting, hExit, hFirstExit⟩ := hDeparture he
  refine ⟨j, k, hTail, hAlternatives, hNineOrder, hRelative,
    hCentral, hStrict, hMeeting, hExit, ?_⟩
  intro hZero hmj hP hInner hQPrevPrev hQPrev
  obtain ⟨r0, r, hmr0, hr0j, hr0k, hStop,
    hmr, hrr0, hrk, hDifferent, hBeforeR, hMixed, hPreviousR,
    hExitPorts, hKind, hPath, hOldNear, hShort, hBoundary, hTerminal, hLastCut⟩ :=
      hFirstExit hZero hmj hP hInner hQPrevPrev hQPrev
  refine ⟨r0, r, hmr0, hr0j, hr0k, hStop,
    hmr, hrr0, hrk, hDifferent, hBeforeR, hMixed, hPreviousR,
    hExitPorts, hKind, hPath, hOldNear, hShort, hBoundary, hTerminal, ?_⟩
  obtain ⟨s, hms, hsk, hLast, hInterior, hEmission,
    hRefinement, hSecondEmission, hSecondZero, hSecondTerminal, hSecondPause,
    hSecondSurvivors, hSecondFinal, hSecondZeroSuccessor,
    hSecondZeroTerminal, hSecondZeroUnit, hSecondZeroSmall⟩ := hLastCut
  refine ⟨s, hms, hsk, hLast, hInterior, hEmission,
    hRefinement, hSecondEmission, hSecondZero, hSecondTerminal, hSecondPause,
    hSecondSurvivors, hSecondFinal, hSecondZeroSuccessor,
    hSecondZeroTerminal, hSecondZeroUnit, hSecondZeroSmall, ?_⟩
  intro hAt hHead hEight hAZero hBNine hGZero n hn hRoom hPositive hExitZero
  have hVK : V = K + 1 := hCentral.1
  have hUV : U = V + 1 := hp.1.1.1
  have hK : V - 1 = K := by omega
  have hRoomK : s + 8 < K := by omega
  have hSmall := (hSecondZeroSmall hAt).large_zero hHead hEight hAZero
  have hForOld :
      LargeEightZeroSmallPorts (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        (V - 1) U s := by
    simpa only [hK] using hSmall
  have hReport := hOld.2 (columnSum w K) s n (by omega) hForOld
    hBNine hGZero hn hRoom hPositive hExitZero
  have hRejected := inherited_rows_reject_projected_prefix
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K U s hRows hRoomK hSmall.old_unit.old_terminal.old_successor
  exact ⟨hReport, hRejected⟩

theorem same_supplied_bridge_control_rejection_old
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
    ((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
  exact (same_supplied_bridge_control_rejection
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp).1

#print axioms OriginalProjectedBridgeRejection
#print axioms same_supplied_bridge_control_rejection
#print axioms same_supplied_bridge_control_rejection_old

/-! Parameter-uniform upstream relation on the SAME retained tuple.
The entire previous result remains first. No new original29 premise,
selected carry, room or ordering condition is introduced. -/
def OriginalUpstreamBridgeRefinement (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat)    : Prop :=
    ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      FirstHighPorts (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum x V) K m ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          DeparturePortRestriction (columnSum v J) (columnSum w K)
            (columnSum x V) (columnSum e L) K m j k ∧
          CentralDepartureRestriction V U K m j k ∧
          2 * j + 3 ≤ V ∧
          (columnSum w K 2 = 0 → m = j →
            columnSum v J m = 14 →
            carry (columnSum v J) (K - 1 - m) = 1 →
            SourceNineMeetingBoundary (columnSum v J) (columnSum w K) K m) ∧
          (columnSum w K 2 = 0 → m ≤ j →
            columnSum v J m = 14 →
            carry (columnSum v J) (K - 1 - m) = 1 →
            columnSum w K (m - 2) = 9 →
            columnSum w K (m - 1) = 9 →
            ∃ r, m < r ∧ r ≤ j ∧ r < k ∧ columnSum w K r ≠ 9) ∧
          (columnSum w K 2 = 0 → m ≤ j →
            columnSum v J m = 14 →
            carry (columnSum v J) (K - 1 - m) = 1 →
            columnSum w K (m - 2) = 9 →
            columnSum w K (m - 1) = 9 →
            ∃ r0 r,
              m < r0 ∧ r0 ≤ j ∧ r0 < k ∧ columnSum w K r0 ≠ 9 ∧
              m < r ∧ r ≤ r0 ∧ r < k ∧ columnSum w K r ≠ 9 ∧
              (∀ i, m ≤ i → i < r → columnSum w K i = 9) ∧
              MixedNineCut (columnSum w K) (columnSum z R) (columnSum y M) K r ∧
              columnSum w K (r - 1) = 9 ∧
              FirstExitPorts (columnSum w K) (columnSum z R)
                (columnSum y M) (columnSum x V) K r ∧
              ((r < j ∧ columnSum x V r = 9 ∧
                InteriorExitCells (columnSum w K) (columnSum z R) (columnSum y M) K r ∧
                (carry (columnSum z R) (r + 1) = carry (columnSum z R) (K - r) ∨
                  carry (columnSum y M) (r + 1) = carry (columnSum y M) (K - r))) ∨
               (r = j ∧ TerminalExitCells (columnSum w K) (columnSum z R)
                 (columnSum y M) (columnSum x V) K r)) ∧
              (MiddleWalkResult (columnSum x V) (columnSum y M) (columnSum z R)
                  (K + 1) (r + 1) ∧
                TotalMiddlePath (columnSum x V) (columnSum y M) (columnSum z R)
                  (K + 1) (r + 1)) ∧
              (r < j →
                r + 1 = j ∨
                  (r + 1 < j ∧
                    ((columnSum w K r = 4 ∧ columnSum z R r = 14 ∧
                        columnSum y M r = 9) ∨
                      (columnSum w K r = 14 ∧ columnSum z R r = 4 ∧
                        columnSum y M r = 9)))) ∧
              (r < j →
                (r < j ∧ j ≤ r + 3) ∨
                  (r + 3 < j ∧
                    ShortMixedReturn (columnSum w K) (columnSum z R)
                      (columnSum y M) K r)) ∧
              (r < j →
                InteriorFirstExitCases (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) K r j) ∧
              (r + 1 = j →
                TerminalEmissionRefinement (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) (columnSum e L) K r) ∧
              (∃ s, m < s ∧ s < k ∧
                LastMixedExit (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) K r j s ∧
                (s < j →
                  InteriorFirstExitCases (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) K s j) ∧
                (s + 1 = j →
                  TerminalEmissionRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum e L) K s) ∧
                LastBoundaryRefinement (columnSum w K) (columnSum z R)
                  (columnSum y M) (columnSum x V) K r j s ∧
                (s + 2 = j →
                  SecondEmissionRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondZeroRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondTerminalRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondPauseRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundarySurvivors (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryFinalRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroSuccessorRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroTerminalRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroUnitRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  SecondBoundaryZeroSmallRefinement (columnSum w K) (columnSum z R)
                    (columnSum y M) (columnSum x V) (columnSum b U)
                    (columnSum g W) (columnSum e L) K U s) ∧
                (s + 2 = j →
                  columnSum w K s = 14 →
                  columnSum x V (s + 2) = 8 →
                  columnSum x V (s + 4) = 0 →
                  columnSum b U (s + 5) = 9 →
                  columnSum g W (s + 6) = 0 →
                  ∀ r, 2 ≤ r → s + 8 + r < U →
                    (∀ k, 0 < k → k ≤ r → 0 < columnSum g W (s + 6 + k)) →
                    (columnSum g W (s + 7 + r) = 0 ∧
                      columnSum g W (s + 8 + r) = 0) →
                    PostZeroBridgeReport (columnSum x V) (columnSum b U)
                      (columnSum g W) (columnSum e L) V U (s + 6) r ∧
                    ¬ (columnSum x V (s + 6) = 1 ∧
                      columnSum x V (s + 7) = 6 ∧
                      columnSum x V (s + 8) = 5) ∧
                    UpstreamPostZeroReport
                      (columnSum w K) (columnSum z R) (columnSum y M)
                      (columnSum x V) (columnSum b U) (columnSum g W)
                      (columnSum e L) K U s r))))

theorem same_supplied_upstream_bridge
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
    ((((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
        (columnSum g W) (columnSum e L) V U (i + 6) r)) ∧
    OriginalProjectedBridgeRejection t L W U V R M e g b x z y) ∧
    OriginalUpstreamBridgeRefinement t L W U V R M e g b x z y := by
  have hOld := same_supplied_bridge_control_rejection
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  obtain ⟨w, K, v, J, hKeep, hRows, m, hFirst, hLowDigit, hHighDigit,
    hPair, hPrevious, hGrowing, hZeroPosition, hNinePosition, hPorts, hDeparture⟩ :=
      hOld.2
  refine ⟨w, K, v, J, hKeep, hRows, m, hFirst, hLowDigit, hHighDigit,
    hPair, hPrevious, hGrowing, hZeroPosition, hNinePosition, hPorts, ?_⟩
  intro he
  obtain ⟨j, k, hTail, hAlternatives, hNineOrder, hRelative,
    hCentral, hStrict, hMeeting, hExit, hFirstExit⟩ := hDeparture he
  refine ⟨j, k, hTail, hAlternatives, hNineOrder, hRelative,
    hCentral, hStrict, hMeeting, hExit, ?_⟩
  intro hZero hmj hP hInner hQPrevPrev hQPrev
  obtain ⟨r0, r, hmr0, hr0j, hr0k, hStop,
    hmr, hrr0, hrk, hDifferent, hBeforeR, hMixed, hPreviousR,
    hExitPorts, hKind, hPath, hOldNear, hShort, hBoundary, hTerminal, hLastCut⟩ :=
      hFirstExit hZero hmj hP hInner hQPrevPrev hQPrev
  refine ⟨r0, r, hmr0, hr0j, hr0k, hStop,
    hmr, hrr0, hrk, hDifferent, hBeforeR, hMixed, hPreviousR,
    hExitPorts, hKind, hPath, hOldNear, hShort, hBoundary, hTerminal, ?_⟩
  obtain ⟨s, hms, hsk, hLast, hInterior, hEmission,
    hRefinement, hSecondEmission, hSecondZero, hSecondTerminal, hSecondPause,
    hSecondSurvivors, hSecondFinal, hSecondZeroSuccessor,
    hSecondZeroTerminal, hSecondZeroUnit, hSecondZeroSmall, hBridge⟩ := hLastCut
  refine ⟨s, hms, hsk, hLast, hInterior, hEmission,
    hRefinement, hSecondEmission, hSecondZero, hSecondTerminal, hSecondPause,
    hSecondSurvivors, hSecondFinal, hSecondZeroSuccessor,
    hSecondZeroTerminal, hSecondZeroUnit, hSecondZeroSmall, ?_⟩
  intro hAt hHead hEight hAZero hBNine hGZero n hn hRoom hPositive hExitZero
  have hOldBridge := hBridge hAt hHead hEight hAZero hBNine hGZero
    n hn hRoom hPositive hExitZero
  have hVK : V = K + 1 := hCentral.1
  have hUV : U = V + 1 := hp.1.1.1
  have hSmall := (hSecondZeroSmall hAt).large_zero hHead hEight hAZero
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
  have hSame : CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (K + 1) U := by
    simpa only [hVK] using hCoupled
  have hUpstream := same_upstream_post_zero_report
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K U s n hRows hSame (by omega) hSmall hBNine hGZero
    hn hRoom hPositive hExitZero
  exact ⟨hOldBridge.1, hOldBridge.2, hUpstream⟩

theorem same_supplied_upstream_bridge_old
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
    (((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
        (columnSum g W) (columnSum e L) V U (i + 6) r)) ∧
    OriginalProjectedBridgeRejection t L W U V R M e g b x z y := by
  exact (same_supplied_upstream_bridge
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp).1

#print axioms OriginalUpstreamBridgeRefinement
#print axioms same_supplied_upstream_bridge
#print axioms same_supplied_upstream_bridge_old


/-- A universal restriction on each already-retained actual tuple.
It selects no new w/v row and imposes no new original29 hypothesis. -/
def OriginalGenuinePrefixRestriction (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 → m < j →
    ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9)

theorem same_supplied_genuine_prefix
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
    (((((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
        (columnSum g W) (columnSum e L) V U (i + 6) r)) ∧
    OriginalProjectedBridgeRejection t L W U V R M e g b x z y) ∧
    OriginalUpstreamBridgeRefinement t L W U V R M e g b x z y) ∧
    OriginalGenuinePrefixRestriction t L W U V R M e g b x z y := by
  have hOld := same_supplied_upstream_bridge
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hEarlier := same_supplied_earlier_image
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hSelected := hEarlier.1.2.selected_old_third
  rcases hSelected with ⟨hY2, _hZ2, hZlow, hZback, _hz2, _hzh2⟩
  have hYparts := hp.1.2
  rcases hYparts with ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh,
    _hY0, _hY1, _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩
  have hYlow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hn | hf
    · exact hn.2.1
    · have h14 := hf.1
      omega
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero hmj
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9,
    _hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hJK : J = K := hVPrefix.width
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hc := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMK : M = K + 1 := by omega
  have hInitial :
      Direct196Nongrowth.KFourUnitFourGenuinePrefixCore.PrefixInitial
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M) K 3 := by
    rcases hCoupled with hz0 | hz9
    · rcases hz0 with ⟨_hK6, hQ2, _hP2, _hPlow, hPback, _hw2, _hwh2,
        hQlow, _hQback2, _hQback3, _hz2, _hzh2⟩
      refine ⟨?_, ?_, hQlow, hZlow, ?_, hYlow, ?_⟩
      · simpa only [Nat.reduceSub] using hQ2
      · simpa only [hJK] using hPback
      · simpa only [hRK] using hZback
      · simpa only [hMK] using hYback
    · have hQ9 := hz9.2.1
      omega
  have hBand : ∀ i, 3 ≤ i → i < m → columnSum x V i = 9 := by
    rcases hTail with ⟨_, _, _, _, _, _, _, _, _, _, _, hAband, _⟩
    intro i hi him
    exact (hAband i hi (by omega)).1
  exact Direct196Nongrowth.KFourUnitFourGenuinePrefixCore.first_high_preceding_pair_impossible
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) K m hRows hFirst hInitial hBand

theorem same_supplied_genuine_prefix_old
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
    ((((((((((((((((((((((((((((columnSum e L 1 = 1 →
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
        (columnSum g W) (columnSum e L) V U (i + 6) r)) ∧
    OriginalProjectedBridgeRejection t L W U V R M e g b x z y) ∧
    OriginalUpstreamBridgeRefinement t L W U V R M e g b x z y := by
  exact (same_supplied_genuine_prefix
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp).1

#print axioms OriginalGenuinePrefixRestriction
#print axioms same_supplied_genuine_prefix
#print axioms same_supplied_genuine_prefix_old

end Direct196Nongrowth.KFourUnitFourZeroRunBarrierActual
