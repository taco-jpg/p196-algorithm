import P196.Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoDownstream
import P196.Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore

/-!
The complete Original13 downstream parent and all SAME witnesses are retained.
Only the E1=0 branch receives the exact emitted prefixes and reflected upper bound.
The existing table lookups are projection-only DATA and are not used as exclusions.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix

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

private theorem retained_last_columns
    (t L W : Nat) (d e g : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hC : LowWordContext (columnSum e L) L)
    (i : Nat) (hi : i < L) :
    row3 (columnSum e L) L i = columnSum d L i := by
  have h := hF.full.profiled.run.final_columns i hi
  have h0 : carry (columnSum e L) L = 0 := hC.source_nongrowing
  have h1 : carry (nextColumns (columnSum e L) L) L = 0 :=
    hC.first_nongrowing
  simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs,
    nextWidth, h0, h1, if_true, Nat.reduceSub] using h


theorem complete_four_first_hit_unit_two_zero_prefix (t L W : Nat) (d e g : Nat → Nat)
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
          columnSum a H 3 ≠ 7))
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
        b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      ((      Canonical (orbit 196 (t - 6)) a H ∧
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
          columnSum a H 3 ≠ 7)) ∧
      (row1 (columnSum e L) L 0 = 2 ∧ row1 (columnSum e L) L 1 = 1 ∧
      row1 (columnSum e L) L 2 = 9 ∧
      row2 (columnSum e L) L 0 = 4 ∧ row2 (columnSum e L) L 1 = 3 ∧
      row2 (columnSum e L) L 2 = 9 ∧
      row3 (columnSum e L) L 0 = 8 ∧ row3 (columnSum e L) L 1 = 7 ∧
      row3 (columnSum e L) L 2 = 9) ∧
      columnSum d L 0 = 8 ∧ columnSum d L 1 = 7 ∧ columnSum d L 2 = 9 ∧
      columnSum g W 3 ≤ 9 ∧ columnSum b U 3 ≤ 14 ∧
      (columnSum a H 3 ≤ 6 ∨ columnSum a H 3 = 9) ∧
      (10 ≤ columnSum e L 3 →
        carry (columnSum g W) 4 = 0 ∧ carry (columnSum b U) 4 = 1 ∧
        columnSum a H 3 ≤ 8 ∧
        columnSum e L 3 + 8 =
          4 * columnSum a H 3 + 2 * carry (columnSum a H) (H - 4) +
            backCarry (columnSum b U) U 4)) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
      hIncoming, hThird, hExcluded, hUnitTwo, hDownstream⟩ :=
    Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoDownstream.complete_four_first_hit_unit_two_downstream
      t L W d e g ht hcan hfirst hpal hfull hg hov
  have hZeroPrefix : (columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      ((      Canonical (orbit 196 (t - 6)) a H ∧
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
          columnSum a H 3 ≠ 7)) ∧
      (row1 (columnSum e L) L 0 = 2 ∧ row1 (columnSum e L) L 1 = 1 ∧
      row1 (columnSum e L) L 2 = 9 ∧
      row2 (columnSum e L) L 0 = 4 ∧ row2 (columnSum e L) L 1 = 3 ∧
      row2 (columnSum e L) L 2 = 9 ∧
      row3 (columnSum e L) L 0 = 8 ∧ row3 (columnSum e L) L 1 = 7 ∧
      row3 (columnSum e L) L 2 = 9) ∧
      columnSum d L 0 = 8 ∧ columnSum d L 1 = 7 ∧ columnSum d L 2 = 9 ∧
      columnSum g W 3 ≤ 9 ∧ columnSum b U 3 ≤ 14 ∧
      (columnSum a H 3 ≤ 6 ∨ columnSum a H 3 = 9) ∧
      (10 ≤ columnSum e L 3 →
        carry (columnSum g W) 4 = 0 ∧ carry (columnSum b U) 4 = 1 ∧
        columnSum a H 3 ≤ 8 ∧
        columnSum e L 3 + 8 =
          4 * columnSum a H 3 + 2 * carry (columnSum a H) (H - 4) +
            backCarry (columnSum b U) U 4) := by
    intro hSelector hE1
    obtain ⟨hUnit, a, H, hIncomingAll, hUW, hL, hC, hCoupled,
      hSourceLower, hFour, hFive, hZero⟩ := hDownstream hSelector
    rcases hIncomingAll with ⟨ha, hstep, hDigits, hHU, hRoom, hSource, hPorts, hFourth⟩
    have h0 := hSelector.1
    have h1 := hSelector.2.1
    have h2 := hSelector.2.2
    have hU : 4 ≤ U := by omega
    have hL4 : 4 ≤ L := by omega
    have hE2 : columnSum e L 2 = 9 := by
      rcases hCoupled.2.2.2.2.2.2.2.2.2 with hZeroCase | hOneCase
      · exact hZeroCase.2.1
      · have hOne := hOneCase.1
        omega
    obtain ⟨hf0, hf1, hf2, hh0, hh1, hh2, hd0, hd1, hd2⟩ :=
      Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_successive_prefixes
        (columnSum e L) L hC hL4 hOld.post_outer hE1 hE2
    have dZero : columnSum d L 0 = 8 :=
      (retained_last_columns t L W d e g hOld hC 0 (by omega)).symm.trans hd0
    have dOne : columnSum d L 1 = 7 :=
      (retained_last_columns t L W d e g hOld hC 1 (by omega)).symm.trans hd1
    have dTwo : columnSum d L 2 = 9 :=
      (retained_last_columns t L W d e g hOld hC 2 (by omega)).symm.trans hd2
    have hNG : carry (columnSum b U) U = 0 := by
      rcases hmodes with hZeroMode | hOneMode
      · exact hZeroMode.1
      · have hNine := hOneMode.2.1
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
    have hCU : LowWordContext (columnSum e L) (U + 1) := by
      simpa only [hL] using hC
    obtain ⟨hGUpper, hBUpper, hHigh⟩ :=
      Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_reflected_upper
        (columnSum b U) (columnSum g W) (columnSum e L) U hU hB hG hNG hGrow
        hBG hGE hOld.incoming_outer hOld.incoming_second hOld.post_outer hCU h0 h1 h2 hE1
    have hFormula :
        (columnSum a H 3 ≤ 8 ∧
          columnSum b U 3 = 2 * columnSum a H 3 + 1 +
            carry (columnSum a H) (H - 4)) ∨
        (columnSum a H 3 = 9 ∧ columnSum b U 3 = 9) := by
      rcases hFourth.2.2 with hLowFourth | hHighFourth
      · exact Or.inl ⟨hLowFourth.1, hLowFourth.2.2.2.2⟩
      · exact Or.inr ⟨hHighFourth.1, hHighFourth.2.2.2.2.2⟩
    have hSourceUpper : columnSum a H 3 ≤ 6 ∨ columnSum a H 3 = 9 := by
      rcases hFormula with hSmall | hNine
      · exact Or.inl (by omega)
      · exact Or.inr hNine.1
    have hInnerB := backCarry_bounded (columnSum b U) U 4 hB.2.2.1
    have hHighBalance : 10 ≤ columnSum e L 3 →
        carry (columnSum g W) 4 = 0 ∧ carry (columnSum b U) 4 = 1 ∧
        columnSum a H 3 ≤ 8 ∧
        columnSum e L 3 + 8 =
          4 * columnSum a H 3 + 2 * carry (columnSum a H) (H - 4) +
            backCarry (columnSum b U) U 4 := by
      intro hEHigh
      obtain ⟨hGCarry, hBCarry, hBalance⟩ := hHigh hEHigh
      rcases hFormula with hSmall | hNine
      · exact ⟨hGCarry, hBCarry, hSmall.1, by omega⟩
      · omega
    refine ⟨hUnit, a, H, ?_, ?_, dZero, dOne, dTwo,
      hGUpper, hBUpper, hSourceUpper, hHighBalance⟩
    · exact ⟨⟨ha, hstep, hDigits, hHU, hRoom, hSource, hPorts, hFourth⟩,
        hUW, hL, hC, hCoupled, hSourceLower, hFour, hFive, hZero⟩
    · exact ⟨hf0, hf1, hf2, hh0, hh1, hh2, hd0, hd1, hd2⟩
  exact ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird, hExcluded, hUnitTwo, hDownstream, hZeroPrefix⟩

#print axioms complete_four_first_hit_unit_two_zero_prefix

/-- Complete parent retained; the zero arm has five correlated SAME-row cases. -/
theorem complete_four_first_hit_unit_two_correlated_fourth (t L W : Nat) (d e g : Nat → Nat)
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
          columnSum a H 3 ≠ 7))
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
        b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      ((      Canonical (orbit 196 (t - 6)) a H ∧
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
          columnSum a H 3 ≠ 7)) ∧
      (row1 (columnSum e L) L 0 = 2 ∧ row1 (columnSum e L) L 1 = 1 ∧
      row1 (columnSum e L) L 2 = 9 ∧
      row2 (columnSum e L) L 0 = 4 ∧ row2 (columnSum e L) L 1 = 3 ∧
      row2 (columnSum e L) L 2 = 9 ∧
      row3 (columnSum e L) L 0 = 8 ∧ row3 (columnSum e L) L 1 = 7 ∧
      row3 (columnSum e L) L 2 = 9) ∧
      columnSum d L 0 = 8 ∧ columnSum d L 1 = 7 ∧ columnSum d L 2 = 9 ∧
      columnSum g W 3 ≤ 9 ∧ columnSum b U 3 ≤ 14 ∧
      (columnSum a H 3 ≤ 6 ∨ columnSum a H 3 = 9) ∧
      (10 ≤ columnSum e L 3 →
        carry (columnSum g W) 4 = 0 ∧ carry (columnSum b U) 4 = 1 ∧
        columnSum a H 3 ≤ 8 ∧
        columnSum e L 3 + 8 =
          4 * columnSum a H 3 + 2 * carry (columnSum a H) (H - 4) +
            backCarry (columnSum b U) U 4))
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      (((      Canonical (orbit 196 (t - 6)) a H ∧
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
          columnSum a H 3 ≠ 7)) ∧
      (row1 (columnSum e L) L 0 = 2 ∧ row1 (columnSum e L) L 1 = 1 ∧
      row1 (columnSum e L) L 2 = 9 ∧
      row2 (columnSum e L) L 0 = 4 ∧ row2 (columnSum e L) L 1 = 3 ∧
      row2 (columnSum e L) L 2 = 9 ∧
      row3 (columnSum e L) L 0 = 8 ∧ row3 (columnSum e L) L 1 = 7 ∧
      row3 (columnSum e L) L 2 = 9) ∧
      columnSum d L 0 = 8 ∧ columnSum d L 1 = 7 ∧ columnSum d L 2 = 9 ∧
      columnSum g W 3 ≤ 9 ∧ columnSum b U 3 ≤ 14 ∧
      (columnSum a H 3 ≤ 6 ∨ columnSum a H 3 = 9) ∧
      (10 ≤ columnSum e L 3 →
        carry (columnSum g W) 4 = 0 ∧ carry (columnSum b U) 4 = 1 ∧
        columnSum a H 3 ≤ 8 ∧
        columnSum e L 3 + 8 =
          4 * columnSum a H 3 + 2 * carry (columnSum a H) (H - 4) +
            backCarry (columnSum b U) U 4)) ∧
      ((columnSum b U 3 = 9 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9) ∨
        (columnSum b U 3 = 12 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 4 ∧ columnSum e L 3 = 14) ∨
        (columnSum b U 3 = 13 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 7 ∧ columnSum e L 3 = 17) ∨
        (columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 8 ∧ columnSum e L 3 = 18) ∨
        (columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9)) ∧
      (columnSum a H 3 = 4 ∨ columnSum a H 3 = 5 ∨
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9)) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
      hIncoming, hThird, hExcluded, hUnitTwo, hDownstream, hZeroPrefix⟩ :=
    complete_four_first_hit_unit_two_zero_prefix
      t L W d e g ht hcan hfirst hpal hfull hg hov
  have hCorrelated : (columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      (((      Canonical (orbit 196 (t - 6)) a H ∧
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
          columnSum a H 3 ≠ 7)) ∧
      (row1 (columnSum e L) L 0 = 2 ∧ row1 (columnSum e L) L 1 = 1 ∧
      row1 (columnSum e L) L 2 = 9 ∧
      row2 (columnSum e L) L 0 = 4 ∧ row2 (columnSum e L) L 1 = 3 ∧
      row2 (columnSum e L) L 2 = 9 ∧
      row3 (columnSum e L) L 0 = 8 ∧ row3 (columnSum e L) L 1 = 7 ∧
      row3 (columnSum e L) L 2 = 9) ∧
      columnSum d L 0 = 8 ∧ columnSum d L 1 = 7 ∧ columnSum d L 2 = 9 ∧
      columnSum g W 3 ≤ 9 ∧ columnSum b U 3 ≤ 14 ∧
      (columnSum a H 3 ≤ 6 ∨ columnSum a H 3 = 9) ∧
      (10 ≤ columnSum e L 3 →
        carry (columnSum g W) 4 = 0 ∧ carry (columnSum b U) 4 = 1 ∧
        columnSum a H 3 ≤ 8 ∧
        columnSum e L 3 + 8 =
          4 * columnSum a H 3 + 2 * carry (columnSum a H) (H - 4) +
            backCarry (columnSum b U) U 4)) ∧
      ((columnSum b U 3 = 9 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9) ∨
        (columnSum b U 3 = 12 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 4 ∧ columnSum e L 3 = 14) ∨
        (columnSum b U 3 = 13 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 7 ∧ columnSum e L 3 = 17) ∨
        (columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 8 ∧ columnSum e L 3 = 18) ∨
        (columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9)) ∧
      (columnSum a H 3 = 4 ∨ columnSum a H 3 = 5 ∨
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9) := by
    intro hSelector hE1
    obtain ⟨hUnit, a, H, hSame⟩ := hZeroPrefix hSelector hE1
    rcases hSame.1 with ⟨hIncomingAll, hUW, hL, hC, _hCoupled,
      _hSourceLower, _hFour, _hFive, _hZero⟩
    rcases hIncomingAll with
      ⟨_ha, _hstep, _hDigits, hHU, hRoom, _hSource, _hPorts, hFourth⟩
    have h0 := hSelector.1
    have h1 := hSelector.2.1
    have h2 := hSelector.2.2
    have hU : 4 ≤ U := by omega
    have hNG : carry (columnSum b U) U = 0 := by
      rcases hmodes with hZeroMode | hOneMode
      · exact hZeroMode.1
      · have hNine := hOneMode.2.1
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
    have hCU : LowWordContext (columnSum e L) (U + 1) := by
      simpa only [hL] using hC
    have hCases : ((columnSum b U 3 = 9 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9) ∨
        (columnSum b U 3 = 12 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 4 ∧ columnSum e L 3 = 14) ∨
        (columnSum b U 3 = 13 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 7 ∧ columnSum e L 3 = 17) ∨
        (columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 8 ∧ columnSum e L 3 = 18) ∨
        (columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9)) :=
      Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_correlated_fourth
        (columnSum b U) (columnSum g W) (columnSum e L) U hU hB hG hNG hGrow
        hBG hGE hOld.incoming_outer hOld.incoming_second hOld.post_outer hCU h0 h1 h2 hE1
    have hRho := hFourth.2.1
    have hQCases : (columnSum a H 3 = 4 ∨ columnSum a H 3 = 5 ∨
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9) := by
      rcases hFourth.2.2 with hSmall | hNine
      · have hFormula := hSmall.2.2.2.2
        rcases hCases with hNineRow | hFourteenRow | hSeventeenRow |
          hEighteenRow | hReturnRow <;> omega
      · exact Or.inr (Or.inr (Or.inr hNine.1))
    exact ⟨hUnit, a, H, hSame, hCases, hQCases⟩
  exact ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird, hExcluded, hUnitTwo, hDownstream, hZeroPrefix, hCorrelated⟩

#print axioms complete_four_first_hit_unit_two_correlated_fourth

end Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix
