import P196.Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoIncoming
import P196.Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore

/-!
The complete Original13 parent and its SAME b/U predecessor witnesses are retained.
The full final-low context is extracted from the original first-hit fields.
Both E1/E2 alternatives survive; only the displayed fourth-coordinate intervals
are excluded. No following band, replacement witness, or actual-history premise is added.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoDownstream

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
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryExclusionActual
open Direct196Nongrowth.KFourUnitFourNineThirdImpossibleActual

set_option autoImplicit false
set_option Elab.async false

private theorem retained_final_low
    (t L W : Nat) (d e g : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g) :
    LowWordContext (columnSum e L) L := by
  have ha := NormalizationBridge.canonical_admissible _ _ _
    hF.full.profiled.run.start
  have hcar := hF.full.profiled.run.literal_carries t L 4 d e
  have h0 : carry (columnSum e L) L = 0 := hcar.1
  have h1 : carry (row1 (columnSum e L) L) L = 0 :=
    hcar.2.1 (by decide)
  have h2 : carry (row2 (columnSum e L) L) L = 0 :=
    hcar.2.2.1 (by decide)
  have hFinal : ∀ i, i < L → row3 (columnSum e L) L i ≤ 9 := by
    intro i hi
    have h := hF.full.profiled.final_low i hi
    have z1 : carry (nextColumns (columnSum e L) L) L = 0 := h1
    simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs,
      nextWidth, h0, z1, if_true, Nat.reduceSub] using h
  exact ⟨ha, h0, h1, h2, hFinal⟩

theorem complete_four_first_hit_unit_two_downstream (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          (((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U))
      ∧ ¬ (columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4)
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) →
        b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      Canonical (orbit 196 (t - 6)) a H ∧
      step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
      SameIncomingDigits a b H U ∧ H = U ∧ 4 ≤ H ∧
      carry (columnSum a H) H = 0 ∧
      (columnSum a H 0 = 2 ∧ columnSum a H 1 = 12 ∧ columnSum a H 2 = 9 ∧
        carry (columnSum a H) 1 = 0 ∧ carry (columnSum a H) 2 = 1 ∧
        carry (columnSum a H) 3 = 1 ∧
        carry (columnSum a H) (H - 1) = 1 ∧
        carry (columnSum a H) (H - 2) = 0 ∧
        carry (columnSum a H) (H - 3) = 0 ∧
        b 1 = 2 ∧ b 2 = 0 ∧ b (U - 1) = 3 ∧
        b (U - 2) = 2 ∧ b (U - 3) = 9) ∧
      (columnSum a H 3 ≤ 9 ∧ carry (columnSum a H) (H - 4) ≤ 1 ∧
        ((columnSum a H 3 ≤ 8 ∧ carry (columnSum a H) 4 = 0 ∧
            b 3 = columnSum a H 3 + 1 ∧
            b (U - 4) = columnSum a H 3 + carry (columnSum a H) (H - 4) ∧
            columnSum b U 3 = 2 * columnSum a H 3 + 1 +
              carry (columnSum a H) (H - 4)) ∨
         (columnSum a H 3 = 9 ∧ carry (columnSum a H) 4 = 1 ∧
            carry (columnSum a H) (H - 4) = 0 ∧
            b 3 = 0 ∧ b (U - 4) = 9 ∧ columnSum b U 3 = 9))))
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) →
        b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      (      Canonical (orbit 196 (t - 6)) a H ∧
      step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
      SameIncomingDigits a b H U ∧ H = U ∧ 4 ≤ H ∧
      carry (columnSum a H) H = 0 ∧
      (columnSum a H 0 = 2 ∧ columnSum a H 1 = 12 ∧ columnSum a H 2 = 9 ∧
        carry (columnSum a H) 1 = 0 ∧ carry (columnSum a H) 2 = 1 ∧
        carry (columnSum a H) 3 = 1 ∧
        carry (columnSum a H) (H - 1) = 1 ∧
        carry (columnSum a H) (H - 2) = 0 ∧
        carry (columnSum a H) (H - 3) = 0 ∧
        b 1 = 2 ∧ b 2 = 0 ∧ b (U - 1) = 3 ∧
        b (U - 2) = 2 ∧ b (U - 3) = 9) ∧
      (columnSum a H 3 ≤ 9 ∧ carry (columnSum a H) (H - 4) ≤ 1 ∧
        ((columnSum a H 3 ≤ 8 ∧ carry (columnSum a H) 4 = 0 ∧
            b 3 = columnSum a H 3 + 1 ∧
            b (U - 4) = columnSum a H 3 + carry (columnSum a H) (H - 4) ∧
            columnSum b U 3 = 2 * columnSum a H 3 + 1 +
              carry (columnSum a H) (H - 4)) ∨
         (columnSum a H 3 = 9 ∧ carry (columnSum a H) 4 = 1 ∧
            carry (columnSum a H) (H - 4) = 0 ∧
            b 3 = 0 ∧ b (U - 4) = 9 ∧ columnSum b U 3 = 9)))) ∧
      U = W ∧ L = U + 1 ∧ LowWordContext (columnSum e L) L ∧
      ((columnSum g W) 1 = 9 ∧ (columnSum g W) 2 = 9 ∧ carry (columnSum b U) 3 = 0 ∧ backCarry (columnSum b U) U 3 = 1 ∧
      9 ≤ (columnSum b U) 3 ∧ (columnSum g W) 3 ≤ 17 ∧ (columnSum e L) 1 = backCarry (columnSum g W) W 3 ∧
      (columnSum e L) 3 + 10 * carry (columnSum g W) 4 + 9 * (columnSum e L) 1 = (columnSum g W) 3 + 10 ∧
      ((columnSum b U) 3 = 9 ∨ 12 ≤ (columnSum b U) 3) ∧
      (((columnSum e L) 1 = 0 ∧ (columnSum e L) 2 = 9 ∧
          row1 (columnSum e L) L 2 = 9 ∧ row2 (columnSum e L) L 2 = 9 ∧
          row3 (columnSum e L) L 2 = 9 ∧ TripleLowCut (columnSum e L) L 3 ∧
          backCarry (columnSum e L) L 3 = 1 ∧
          backCarry (row1 (columnSum e L) L) L 3 = 1 ∧
          backCarry (row2 (columnSum e L) L) L 3 = 1 ∧
          ((columnSum e L) 3 = 9 ∨ (columnSum e L) 3 = 14 ∨ (columnSum e L) 3 = 17 ∨ (columnSum e L) 3 = 18)) ∨
       ((columnSum e L) 1 = 1 ∧ (columnSum e L) 2 = 0 ∧ (columnSum e L) 3 ≤ 8))) ∧
      4 ≤ columnSum a H 3 ∧
      (columnSum a H 3 = 4 →
        carry (columnSum a H) (H - 4) = 0 ∧ columnSum b U 3 = 9) ∧
      (columnSum a H 3 = 5 →
        carry (columnSum a H) (H - 4) = 1 ∧ columnSum b U 3 = 12) ∧
      (columnSum e L 1 = 0 →
        ¬ (15 ≤ columnSum b U 3 ∧ columnSum b U 3 ≤ 16) ∧
          columnSum a H 3 ≠ 7)) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
      hIncoming, hThird, hExcluded, hUnitTwo⟩ :=
    Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoIncoming.complete_four_first_hit_unit_two_incoming
      t L W d e g ht hcan hfirst hpal hfull hg hov
  have hDownstream : (columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      (      Canonical (orbit 196 (t - 6)) a H ∧
      step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
      SameIncomingDigits a b H U ∧ H = U ∧ 4 ≤ H ∧
      carry (columnSum a H) H = 0 ∧
      (columnSum a H 0 = 2 ∧ columnSum a H 1 = 12 ∧ columnSum a H 2 = 9 ∧
        carry (columnSum a H) 1 = 0 ∧ carry (columnSum a H) 2 = 1 ∧
        carry (columnSum a H) 3 = 1 ∧
        carry (columnSum a H) (H - 1) = 1 ∧
        carry (columnSum a H) (H - 2) = 0 ∧
        carry (columnSum a H) (H - 3) = 0 ∧
        b 1 = 2 ∧ b 2 = 0 ∧ b (U - 1) = 3 ∧
        b (U - 2) = 2 ∧ b (U - 3) = 9) ∧
      (columnSum a H 3 ≤ 9 ∧ carry (columnSum a H) (H - 4) ≤ 1 ∧
        ((columnSum a H 3 ≤ 8 ∧ carry (columnSum a H) 4 = 0 ∧
            b 3 = columnSum a H 3 + 1 ∧
            b (U - 4) = columnSum a H 3 + carry (columnSum a H) (H - 4) ∧
            columnSum b U 3 = 2 * columnSum a H 3 + 1 +
              carry (columnSum a H) (H - 4)) ∨
         (columnSum a H 3 = 9 ∧ carry (columnSum a H) 4 = 1 ∧
            carry (columnSum a H) (H - 4) = 0 ∧
            b 3 = 0 ∧ b (U - 4) = 9 ∧ columnSum b U 3 = 9)))) ∧
      U = W ∧ L = U + 1 ∧ LowWordContext (columnSum e L) L ∧
      ((columnSum g W) 1 = 9 ∧ (columnSum g W) 2 = 9 ∧ carry (columnSum b U) 3 = 0 ∧ backCarry (columnSum b U) U 3 = 1 ∧
      9 ≤ (columnSum b U) 3 ∧ (columnSum g W) 3 ≤ 17 ∧ (columnSum e L) 1 = backCarry (columnSum g W) W 3 ∧
      (columnSum e L) 3 + 10 * carry (columnSum g W) 4 + 9 * (columnSum e L) 1 = (columnSum g W) 3 + 10 ∧
      ((columnSum b U) 3 = 9 ∨ 12 ≤ (columnSum b U) 3) ∧
      (((columnSum e L) 1 = 0 ∧ (columnSum e L) 2 = 9 ∧
          row1 (columnSum e L) L 2 = 9 ∧ row2 (columnSum e L) L 2 = 9 ∧
          row3 (columnSum e L) L 2 = 9 ∧ TripleLowCut (columnSum e L) L 3 ∧
          backCarry (columnSum e L) L 3 = 1 ∧
          backCarry (row1 (columnSum e L) L) L 3 = 1 ∧
          backCarry (row2 (columnSum e L) L) L 3 = 1 ∧
          ((columnSum e L) 3 = 9 ∨ (columnSum e L) 3 = 14 ∨ (columnSum e L) 3 = 17 ∨ (columnSum e L) 3 = 18)) ∨
       ((columnSum e L) 1 = 1 ∧ (columnSum e L) 2 = 0 ∧ (columnSum e L) 3 ≤ 8))) ∧
      4 ≤ columnSum a H 3 ∧
      (columnSum a H 3 = 4 →
        carry (columnSum a H) (H - 4) = 0 ∧ columnSum b U 3 = 9) ∧
      (columnSum a H 3 = 5 →
        carry (columnSum a H) (H - 4) = 1 ∧ columnSum b U 3 = 12) ∧
      (columnSum e L 1 = 0 →
        ¬ (15 ≤ columnSum b U 3 ∧ columnSum b U 3 ≤ 16) ∧
          columnSum a H 3 ≠ 7) := by
    intro hSelector
    obtain ⟨hUnit, a, H, hRetained⟩ := hUnitTwo hSelector
    rcases hRetained with ⟨ha, hstep, hDigits, hHU, hRoom, hSource, hPorts, hFourth⟩
    have h0 := hSelector.1
    have h1 := hSelector.2.1
    have h2 := hSelector.2.2
    have hU : 4 ≤ U := by omega
    have hNG : carry (columnSum b U) U = 0 := by
      rcases hmodes with hZero | hOne
      · exact hZero.1
      · have hNine := hOne.2.1
        omega
    have hUW : U = W := by
      simpa only [nextWidth, hNG, if_true] using hwidth
    have hL : L = U + 1 := by
      have h := hOld.incoming_width
      omega
    have hB := NormalizationBridge.canonical_admissible _ _ _ hb
    have hG : Admissible U (columnSum g W) := by
      rw [hUW]
      exact NormalizationBridge.canonical_admissible _ _ _ hg
    have hGrow : carry (columnSum g W) U = 1 := by
      simpa only [hUW] using hov
    have hBG : ∀ i, i < U →
        nextColumns (columnSum b U) U i = columnSum g W i := by
      intro i hi
      exact hcolumns i (by omega)
    have hGE : ∀ i, i < U + 1 →
        nextColumns (columnSum g W) U i = columnSum e L i := by
      intro i hi
      have h := hOld.incoming_columns i (by omega)
      simpa only [hUW] using h
    have hLow := retained_final_low t L W d e g hOld
    have hLowU : LowWordContext (columnSum e L) (U + 1) := by
      simpa only [hL] using hLow
    have hRaw :=
      Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_fourth_restriction
        (columnSum b U) (columnSum g W) (columnSum e L) U hU hB hG hNG hGrow
        hBG hGE hOld.incoming_outer hOld.incoming_second hOld.post_outer hLowU h0 h1 h2
    rw [← hL] at hRaw
    rcases hRaw with ⟨hG1, hG2, hBcut, hBback, hBlow, hGbound,
      hEback, hEeq, hBdomain, hEcases⟩
    have hBackW : columnSum e L 1 = backCarry (columnSum g W) W 3 := by
      simpa only [hUW] using hEback
    have hFormula :
        (columnSum a H 3 ≤ 8 ∧
          columnSum b U 3 = 2 * columnSum a H 3 + 1 +
            carry (columnSum a H) (H - 4)) ∨
        (columnSum a H 3 = 9 ∧ columnSum b U 3 = 9) := by
      rcases hFourth.2.2 with hLowFourth | hHighFourth
      · exact Or.inl ⟨hLowFourth.1, hLowFourth.2.2.2.2⟩
      · exact Or.inr ⟨hHighFourth.1, hHighFourth.2.2.2.2.2⟩
    have hInner := hFourth.2.1
    have hSourceLower : 4 ≤ columnSum a H 3 := by
      rcases hFormula with hSmall | hNine
      · omega
      · omega
    have hFour : columnSum a H 3 = 4 →
        carry (columnSum a H) (H - 4) = 0 ∧ columnSum b U 3 = 9 := by
      intro hAtFour
      rcases hFormula with hSmall | hNine
      · rcases hBdomain with hNineB | hHighB <;> omega
      · omega
    have hFive : columnSum a H 3 = 5 →
        carry (columnSum a H) (H - 4) = 1 ∧ columnSum b U 3 = 12 := by
      intro hAtFive
      rcases hFormula with hSmall | hNine
      · rcases hBdomain with hNineB | hHighB <;> omega
      · omega
    have hZeroRestriction : columnSum e L 1 = 0 →
        ¬ (15 ≤ columnSum b U 3 ∧ columnSum b U 3 ≤ 16) ∧
          columnSum a H 3 ≠ 7 := by
      intro hE1
      have hNot :=
        Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_fourth_not_fifteen_sixteen
          (columnSum b U) (columnSum g W) (columnSum e L) U hU hB hG hNG hGrow
          hBG hGE hOld.incoming_outer hOld.incoming_second hOld.post_outer hLowU
          h0 h1 h2 hE1
      have h15 := hNot.1
      have h16 := hNot.2
      have hInterval : ¬ (15 ≤ columnSum b U 3 ∧ columnSum b U 3 ≤ 16) := by
        rintro ⟨hLower, hUpper⟩
        omega
      refine ⟨hInterval, ?_⟩
      intro hAtSeven
      rcases hFormula with hSmall | hNine
      · apply hInterval
        exact ⟨by omega, by omega⟩
      · omega
    refine ⟨hUnit, a, H, ?_, hUW, hL, hLow, ?_,
      hSourceLower, hFour, hFive, hZeroRestriction⟩
    · exact ⟨ha, hstep, hDigits, hHU, hRoom, hSource, hPorts, hFourth⟩
    · exact ⟨hG1, hG2, hBcut, hBback, hBlow, hGbound, hBackW,
        hEeq, hBdomain, hEcases⟩
  exact ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird, hExcluded, hUnitTwo, hDownstream⟩

#print axioms complete_four_first_hit_unit_two_downstream

end Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoDownstream
