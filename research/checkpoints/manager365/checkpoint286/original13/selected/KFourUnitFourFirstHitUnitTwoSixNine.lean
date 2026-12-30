import P196.Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoOneSixFour
import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFive

/-!
The entire Original13 parent result is retained on its original b/U.
The existing E1=0 selector supplies a/H once, with its whole retained result.
The genuine-history chain and both index4 exclusions use that SAME a/H.
The existing a3=5 -> betaA4=1 field contradicts the newly derived betaA4=0.
The resulting four B/G/E rows retain B3=9 through a3=9; E1=1 is untouched.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoSixNine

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
open Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoOneSixFour
open Direct196Nongrowth.KFourTwoTwelveNineGrowingChain
open Direct196Nongrowth.KFourTwoTwelveNineEarlierChain
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
open Direct196Nongrowth.KFourTwoTwelveNineIndexFour
open Direct196Nongrowth.KFourTwoTwelveNineNotFive
open Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore

set_option autoImplicit false
set_option Elab.async false

theorem complete_four_first_hit_unit_two_six_nine (t L W : Nat) (d e g : Nat → Nat)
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
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9))
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      ((((      Canonical (orbit 196 (t - 6)) a H ∧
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
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9)) ∧
      Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.GenuineTwoTwelveNineIncoming (t - 6) H a)
      ∧ ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      ((((      Canonical (orbit 196 (t - 6)) a H ∧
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
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9)) ∧
      Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.GenuineTwoTwelveNineIncoming (t - 6) H a ∧
      GenuineTwoTwelveNineIndexFour (t - 6) H a ∧
      columnSum a H 3 ≠ 4 ∧ columnSum a H 3 ≠ 5 ∧
      (columnSum a H 3 = 6 ∨ columnSum a H 3 = 9) ∧
      columnSum b U 3 ≠ 12 ∧ columnSum e L 3 ≠ 14 ∧
      ((columnSum a H 3 = 9 ∧ backCarry (columnSum a H) H 4 = 0 ∧
          columnSum b U 3 = 9 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9) ∨
        (columnSum a H 3 = 6 ∧ backCarry (columnSum a H) H 4 = 0 ∧
          columnSum b U 3 = 13 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 7 ∧ columnSum e L 3 = 17) ∨
        (columnSum a H 3 = 6 ∧ backCarry (columnSum a H) H 4 = 1 ∧
          columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 8 ∧ columnSum e L 3 = 18) ∨
        (columnSum a H 3 = 6 ∧ backCarry (columnSum a H) H 4 = 1 ∧
          columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9))) := by
  have hClock : 104 ≤ t - 6 := by omega
  have hClock4 : 4 ≤ t - 6 := by omega
  have hClock5 : 5 ≤ t - 6 := by omega
  obtain ⟨hF, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird, hExcluded, hUnitTwo, hDownstream, hZeroPrefix, hCorrelated,
    hPrevious⟩ :=
    complete_four_first_hit_unit_two_one_six_four
      t L W d e g ht hcan hfirst hpal hfull hg hov
  have hNew : (columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → columnSum e L 1 = 0 →
      b 0 = 2 ∧ ∃ (a : Nat → Nat) (H : Nat),
      ((((      Canonical (orbit 196 (t - 6)) a H ∧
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
        columnSum a H 3 = 6 ∨ columnSum a H 3 = 9)) ∧
      Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.GenuineTwoTwelveNineIncoming (t - 6) H a ∧
      GenuineTwoTwelveNineIndexFour (t - 6) H a ∧
      columnSum a H 3 ≠ 4 ∧ columnSum a H 3 ≠ 5 ∧
      (columnSum a H 3 = 6 ∨ columnSum a H 3 = 9) ∧
      columnSum b U 3 ≠ 12 ∧ columnSum e L 3 ≠ 14 ∧
      ((columnSum a H 3 = 9 ∧ backCarry (columnSum a H) H 4 = 0 ∧
          columnSum b U 3 = 9 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9) ∨
        (columnSum a H 3 = 6 ∧ backCarry (columnSum a H) H 4 = 0 ∧
          columnSum b U 3 = 13 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 7 ∧ columnSum e L 3 = 17) ∨
        (columnSum a H 3 = 6 ∧ backCarry (columnSum a H) H 4 = 1 ∧
          columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 0 ∧
          columnSum g W 3 = 8 ∧ columnSum e L 3 = 18) ∨
        (columnSum a H 3 = 6 ∧ backCarry (columnSum a H) H 4 = 1 ∧
          columnSum b U 3 = 14 ∧ backCarry (columnSum b U) U 4 = 1 ∧
          columnSum g W 3 = 9 ∧ columnSum e L 3 = 9)) := by
    intro hSelector hE1
    obtain ⟨hUnit, a, H, hRetained, hChain⟩ := hPrevious hSelector hE1
    have hGrowing :=
      supplied_two_twelve_nine_growing_previous (t - 6) H a hClock4 hChain
    have hEarlier :=
      supplied_two_twelve_nine_earlier_previous (t - 6) H a hClock5 hGrowing
    have hModes := supplied_two_twelve_nine_mode_split (t - 6) H a hClock hEarlier
    have hFourth := supplied_two_twelve_nine_fourth_refinement (t - 6) H a hModes
    have hJoint := supplied_two_twelve_nine_joint_fourth (t - 6) H a hFourth.2
    have hEighteen := supplied_two_twelve_nine_eighteen_incoming (t - 6) H a hJoint.2
    have hIndex := supplied_two_twelve_nine_index_four (t - 6) H a hEighteen.2
    have hReflected := supplied_two_twelve_nine_five_reflected_zero (t - 6) H a hIndex.2
    have hNotFour : columnSum a H 3 ≠ 4 := hReflected.1.2
    rcases hRetained.1.1.2 with
      ⟨hUW, hLU, hLow, hReturned, hLowerA, hInitialFour, hInitialFive, hSeven⟩
    have hNotFive : columnSum a H 3 ≠ 5 := by
      intro hA5
      have hZero := (hReflected.2 hA5).2.2
      have hOne : backCarry (columnSum a H) H 4 = 1 := by
        change carry (columnSum a H) (H - 4) = 1
        exact (hInitialFive hA5).1
      exact Nat.zero_ne_one (hZero.symm.trans hOne)
    have hSixNine : columnSum a H 3 = 6 ∨ columnSum a H 3 = 9 := by
      rcases hRetained.2.2 with h4 | h5 | h6 | h9
      · exact False.elim (hNotFour h4)
      · exact False.elim (hNotFive h5)
      · exact Or.inl h6
      · exact Or.inr h9
    rcases hRetained.1.1.1 with
      ⟨ha, hStepA, hDigitsA, hHU, hRoomA, hNGA, hPortsA, hFourthA⟩
    rcases hFourthA with ⟨hAupper, hBackBound, hFourthCases⟩
    have hBA4 : backCarry (columnSum a H) H 4 ≤ 1 := by
      change carry (columnSum a H) (H - 4) ≤ 1
      exact hBackBound
    have hIncomingScalar :
        (columnSum a H 3 ≤ 8 ∧
          columnSum b U 3 =
            2 * columnSum a H 3 + 1 + backCarry (columnSum a H) H 4) ∨
        (columnSum a H 3 = 9 ∧ backCarry (columnSum a H) H 4 = 0 ∧
          columnSum b U 3 = 9) := by
      rcases hFourthCases with
        ⟨hALow, hCA4, hBDigit, hBHigh, hBSum⟩ |
        ⟨hA9, hCA4, hBA0, hBDigit, hBHigh, hBSum⟩
      · exact Or.inl ⟨hALow, hBSum⟩
      · exact Or.inr ⟨hA9, hBA0, hBSum⟩
    have hRows := remaining_initial_six_nine_cases
      (columnSum a H 3) (backCarry (columnSum a H) H 4)
      (columnSum b U 3) (backCarry (columnSum b U) U 4)
      (columnSum g W 3) (columnSum e L 3)
      hSixNine hBA4 hIncomingScalar hRetained.2.1
    exact ⟨hUnit, a, H, hRetained, hChain, hIndex.2,
      hNotFour, hNotFive, hSixNine, hRows.1, hRows.2.1, hRows.2.2⟩
  exact ⟨hF, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird, hExcluded, hUnitTwo, hDownstream, hZeroPrefix, hCorrelated,
    hPrevious, hNew⟩

#print axioms complete_four_first_hit_unit_two_six_nine

end Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoSixNine
