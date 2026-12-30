import P196.Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore
import P196.Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoIncoming

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

-- Full public proposition; all 9 explicit inputs.
example
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : columnSum b W 0 = 5)
    (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9)
    (hunit : b 0 = 2) :
    ∃ (a : Nat → Nat) (H : Nat),
      Canonical (orbit 196 (k - 1)) a H ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits a b H W ∧ H = W ∧ 4 ≤ H ∧
      carry (columnSum a H) H = 0 ∧
      (columnSum a H 0 = 2 ∧ columnSum a H 1 = 12 ∧ columnSum a H 2 = 9 ∧
        carry (columnSum a H) 1 = 0 ∧ carry (columnSum a H) 2 = 1 ∧
        carry (columnSum a H) 3 = 1 ∧
        carry (columnSum a H) (H - 1) = 1 ∧
        carry (columnSum a H) (H - 2) = 0 ∧
        carry (columnSum a H) (H - 3) = 0 ∧
        b 1 = 2 ∧ b 2 = 0 ∧ b (W - 1) = 3 ∧
        b (W - 2) = 2 ∧ b (W - 3) = 9) ∧
      (columnSum a H 3 ≤ 9 ∧ carry (columnSum a H) (H - 4) ≤ 1 ∧
        ((columnSum a H 3 ≤ 8 ∧ carry (columnSum a H) 4 = 0 ∧
            b 3 = columnSum a H 3 + 1 ∧
            b (W - 4) = columnSum a H 3 + carry (columnSum a H) (H - 4) ∧
            columnSum b W 3 = 2 * columnSum a H 3 + 1 +
              carry (columnSum a H) (H - 4)) ∨
         (columnSum a H 3 = 9 ∧ carry (columnSum a H) 4 = 1 ∧
            carry (columnSum a H) (H - 4) = 0 ∧
            b 3 = 0 ∧ b (W - 4) = 9 ∧ columnSum b W 3 = 9))) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore.actual_five_four_nine_unit_two_incoming k W b hk hb h0 h1 h2 hunit

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore.actual_five_four_nine_unit_two_incoming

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

-- Full Original13 proposition; all 13 explicit inputs and the entire parent result.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) : StrongFourFirstHit t L W d e g ∧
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
            b 3 = 0 ∧ b (U - 4) = 9 ∧ columnSum b U 3 = 9)))) := by
  exact Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoIncoming.complete_four_first_hit_unit_two_incoming t L W d e g ht hcan hfirst hpal hfull hg hov

#print axioms Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoIncoming.complete_four_first_hit_unit_two_incoming
