import P196.Direct196Nongrowth.KFourTwoTwelveNineSixRestriction

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
open Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore
open Direct196Nongrowth.KFourTwoTwelveNineIndexFour
open Direct196Nongrowth.KFourTwoTwelveNineNotFourCore
open Direct196Nongrowth.KFourTwoTwelveNineNotFour
open Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore
open Direct196Nongrowth.KFourTwoTwelveNineNotFive
open Direct196Nongrowth.KFourTwoTwelveNineSixRestriction

set_option autoImplicit false
set_option Elab.async false

example (k H : Nat) (a : Nat → Nat) : Direct196Nongrowth.KFourTwoTwelveNineSixRestriction.GenuineTwoTwelveNineSixRestriction k H a ↔
    (  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
      carry (columnSum c K) K = 0 ∧
      OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) ∧
    ∃ (v : Nat → Nat) (J : Nat),
      (Canonical (orbit 196 ((k - 1) - 1)) v J ∧
        step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
        SameIncomingDigits v c J K ∧ J + 1 = K ∧ 4 ≤ J ∧
        carry (columnSum v J) J = 1 ∧
        TenFourteenNineIncomingPorts (columnSum v J) (columnSum c K) J) ∧
      ∃ (w : Nat → Nat) (N : Nat),
        (Canonical (orbit 196 (((k - 1) - 1) - 1)) w N ∧
          step (orbit 196 (((k - 1) - 1) - 1)) = orbit 196 ((k - 1) - 1) ∧
          SameIncomingDigits w v N J ∧ N = J ∧ 4 ≤ N ∧
          carry (columnSum w N) N = 0 ∧
          FiveSevenFourIncomingPorts (columnSum w N) (columnSum v J) N) ∧
        100 ≤ ((((k - 1) - 1) - 1) - 1) ∧
        GenuineFiveSevenFourIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourGrowingIncoming (((k - 1) - 1) - 1) N w ∧
        columnSum w N 3 ≤ 12 ∧
        (columnSum v J 3 = 9 →
          columnSum w N 3 = 9 ∧ backCarry (columnSum w N) N 4 = 1 ∧
            carry (columnSum w N) 4 = 0) ∧
        SameFiveSevenFourJointIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourEighteenIncoming (((k - 1) - 1) - 1) N w ∧
  ∃ (p : Nat → Nat) (LP : Nat),
    (Canonical (orbit 196 ((((k - 1) - 1) - 1) - 1)) p LP ∧
    step (orbit 196 ((((k - 1) - 1) - 1) - 1)) = orbit 196 (((k - 1) - 1) - 1) ∧
    SameIncomingDigits p w LP N ∧
    ((LP = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum p LP) (columnSum w N) LP) ∨
      (LP + 1 = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum p LP) (columnSum w N) LP)) ∧
    LP + 1 = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum p LP) (columnSum w N) LP ∧
    columnSum w N 3 ≤ 12) ∧
    ∃ (r : Nat → Nat) (LR : Nat),
      Canonical (orbit 196 (((((k - 1) - 1) - 1) - 1) - 1)) r LR ∧
      step (orbit 196 (((((k - 1) - 1) - 1) - 1) - 1)) = orbit 196 ((((k - 1) - 1) - 1) - 1) ∧
      SameIncomingDigits r p LR LP ∧ LR = LP ∧ 4 ≤ LR ∧
      carry (columnSum r LR) LR = 0 ∧
      SevenFourteenIncomingPorts (columnSum r LR) (columnSum p LP) LR ∧
      JointFourteenFourth (columnSum p LP) (columnSum w N) (columnSum r LR) LP LR ∧
      (columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
        GenuineSevenFiveFifteenEighteenIncoming (((((k - 1) - 1) - 1) - 1) - 1) LR r) ∧
      (columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
        columnSum w N 4 = 9 ∧ carry (columnSum w N) 5 = 1 ∧
          backCarry (columnSum w N) N 4 = backCarry (columnSum w N) N 5 ∧
          GenuineSevenFiveIndexFour (((((k - 1) - 1) - 1) - 1) - 1) LR LP N r p w) ∧
      (columnSum a H 3 = 4 → columnSum p LP 2 = 2) ∧
      (columnSum a H 3 = 5 → columnSum p LP 2 = 11 →
        columnSum v J 4 = 9 ∧
        columnSum c K 4 = 11 + backCarry (columnSum v J) J 4 ∧
        backCarry (columnSum v J) J 4 = backCarry (columnSum v J) J 5 ∧
        columnSum a H 4 =
          3 + 2 * backCarry (columnSum v J) J 4 + backCarry (columnSum c K) K 5 ∧
        3 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6) ∧
      (columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
        columnSum v J 4 = 0 ∧ columnSum c K 4 = 3 ∧
        backCarry (columnSum v J) J 4 = 0 ∧
        columnSum a H 4 = 7 + backCarry (columnSum c K) K 5 ∧
        (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8))
      ∧ (columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
        backCarry (columnSum a H) H 4 = 0)
      ∧ (columnSum a H 3 = 6 →
        9 ≤ columnSum w N 4 ∧ columnSum w N 4 ≤ 17 ∧
        columnSum w N 4 ≠ 13 ∧ carry (columnSum w N) 5 = 1 ∧
        (columnSum v J 4 ≤ 6 ∨ (10 ≤ columnSum v J 4 ∧ columnSum v J 4 ≤ 15)) ∧
        (columnSum w N 4 = 9 →
          backCarry (columnSum w N) N 5 = 1 ∧ columnSum v J 4 = 0 ∧
          columnSum c K 4 = 3 ∧ (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8) ∧
          backCarry (columnSum a H) H 4 = 0) ∧
        (columnSum w N 4 = 14 → backCarry (columnSum w N) N 5 = 1) ∧
        (columnSum w N 4 = 17 → backCarry (columnSum w N) N 5 = 0) ∧
        (backCarry (columnSum a H) H 4 = 1 → columnSum w N 4 ≠ 9))
      ∧ (columnSum a H 3 = 6 → backCarry (columnSum a H) H 4 = 1 →
        columnSum p LP 2 = 2 ∧ 10 ≤ columnSum w N 4 ∧
        columnSum w N 4 ≤ 17 ∧ columnSum w N 4 ≠ 13)) := by
  exact Iff.rfl

example
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineIndexFour k H a) :
    ((GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4) ∧
      (columnSum a H 3 = 5 →
        1 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6 ∧
          backCarry (columnSum a H) H 4 = 0)) ∧ GenuineTwoTwelveNineSixRestriction k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineSixRestriction.supplied_two_twelve_nine_six_restriction k H a hOld

example
    (a3 ba4 b3 bb4 g3 e3 : Nat)
    (hSix : a3 = 6) (hZero : ba4 = 0)
    (hRows :
      (a3 = 9 ∧ ba4 = 0 ∧ b3 = 9 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9) ∨
      (a3 = 6 ∧ ba4 = 0 ∧ b3 = 13 ∧ bb4 = 1 ∧ g3 = 7 ∧ e3 = 17) ∨
      (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14 ∧ bb4 = 0 ∧ g3 = 8 ∧ e3 = 18) ∨
      (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9)) :
    b3 = 13 ∧ bb4 = 1 ∧ g3 = 7 ∧ e3 = 17 := by
  exact Direct196Nongrowth.KFourTwoTwelveNineSixRestriction.initial_six_zero_reflected_row a3 ba4 b3 bb4 g3 e3 hSix hZero hRows

#print axioms Direct196Nongrowth.KFourTwoTwelveNineSixRestriction.GenuineTwoTwelveNineSixRestriction
#print axioms Direct196Nongrowth.KFourTwoTwelveNineSixRestriction.supplied_two_twelve_nine_six_restriction
#print axioms Direct196Nongrowth.KFourTwoTwelveNineSixRestriction.initial_six_zero_reflected_row
