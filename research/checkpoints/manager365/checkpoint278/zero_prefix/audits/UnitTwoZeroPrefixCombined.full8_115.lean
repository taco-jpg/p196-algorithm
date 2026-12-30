import P196.Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore
import P196.Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveExitResetCore

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 4 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = 9) :
    row1 q L 2 = 9 ∧ row2 q L 2 = 9 ∧ TripleLowCut q L 3 ∧
      backCarry q L 3 = 1 ∧
      backCarry (row1 q L) L 3 = 1 ∧
      backCarry (row2 q L) L 3 = 1 ∧
      (q 3 = 9 ∨ q 3 = 14 ∨ q 3 = 17 ∨ q 3 = 18) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_third_domain q L hC hL h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_third_domain

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9) :
    G 1 = 9 ∧ G 2 = 9 ∧ carry B 3 = 0 ∧ backCarry B U 3 = 1 ∧
      9 ≤ B 3 ∧ G 3 ≤ 17 ∧ E 1 = backCarry G U 3 ∧
      E 3 + 10 * carry G 4 + 9 * E 1 = G 3 + 10 ∧
      (B 3 = 9 ∨ 12 ≤ B 3) ∧
      ((E 1 = 0 ∧ E 2 = 9 ∧
          row1 E (U + 1) 2 = 9 ∧ row2 E (U + 1) 2 = 9 ∧
          row3 E (U + 1) 2 = 9 ∧ TripleLowCut E (U + 1) 3 ∧
          backCarry E (U + 1) 3 = 1 ∧
          backCarry (row1 E (U + 1)) (U + 1) 3 = 1 ∧
          backCarry (row2 E (U + 1)) (U + 1) 3 = 1 ∧
          (E 3 = 9 ∨ E 3 = 14 ∨ E 3 = 17 ∨ E 3 = 18)) ∨
       (E 1 = 1 ∧ E 2 = 0 ∧ E 3 ≤ 8)) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_fourth_restriction B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_fourth_restriction

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) : B 3 ≠ 15 ∧ B 3 ≠ 16 := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_fourth_not_fifteen_sixteen B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_fourth_not_fifteen_sixteen

example (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 4 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = 9) :
    row1 q L 0 = 2 ∧ row1 q L 1 = 1 ∧ row1 q L 2 = 9 ∧
      row2 q L 0 = 4 ∧ row2 q L 1 = 3 ∧ row2 q L 2 = 9 ∧
      row3 q L 0 = 8 ∧ row3 q L 1 = 7 ∧ row3 q L 2 = 9 := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_successive_prefixes q L hC hL h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_successive_prefixes

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) :
    G 3 ≤ 9 ∧ B 3 ≤ 14 ∧
      (10 ≤ E 3 → carry G 4 = 0 ∧ carry B 4 = 1 ∧
        E 3 + 10 = 2 * B 3 + backCarry B U 4) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_reflected_upper B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_reflected_upper

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) :
    (B 3 = 9 ∧ backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) ∨
      (B 3 = 12 ∧ backCarry B U 4 = 0 ∧ G 3 = 4 ∧ E 3 = 14) ∨
      (B 3 = 13 ∧ backCarry B U 4 = 1 ∧ G 3 = 7 ∧ E 3 = 17) ∨
      (B 3 = 14 ∧ backCarry B U 4 = 0 ∧ G 3 = 8 ∧ E 3 = 18) ∨
      (B 3 = 14 ∧ backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_correlated_fourth B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_correlated_fourth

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

example (t L W : Nat) (d e g : Nat → Nat)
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
  exact Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix.complete_four_first_hit_unit_two_zero_prefix t L W d e g ht hcan hfirst hpal hfull hg hov

#print axioms Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix.complete_four_first_hit_unit_two_zero_prefix

example (t L W : Nat) (d e g : Nat → Nat)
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
  exact Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix.complete_four_first_hit_unit_two_correlated_fourth t L W d e g ht hcan hfirst hpal hfull hg hov

#print axioms Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoZeroPrefix.complete_four_first_hit_unit_two_correlated_fourth
