import P196.Direct196Nongrowth.KFourTwoTwelveNineIndexFour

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

set_option autoImplicit false
set_option Elab.async false

example
    (T S R P W : Nat → Nat) (LT LS LR LP LW : Nat)  :
    Direct196Nongrowth.KFourTwoTwelveNineIndexFour.ActualIndexFourSystem T S R P W LT LS LR LP LW ↔
      (IndexFourSystem (T 2)
      (T 3)
      (carry T 3)
      (backCarry T LT 2)
      (backCarry T LT 3)
      (T 4)
      (S 4)
      (R 4)
      (P 4)
      (W 4)
      (carry T 4)
      (carry T 5)
      (carry S 5)
      (carry R 5)
      (carry P 5)
      (carry W 5)
      (backCarry T LT 4)
      (backCarry P LP 4)
      (backCarry W LW 4)
      (backCarry T LT 5)
      (backCarry S LS 5)
      (backCarry R LR 5)
      (backCarry P LP 5)
      (backCarry W LW 5)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIndexFour.ActualIndexFourSystem

example
    (k LR LP LW : Nat) (r p w : Nat → Nat)  :
    Direct196Nongrowth.KFourTwoTwelveNineIndexFour.GenuineSevenFiveIndexFour k LR LP LW r p w ↔
      (∃ (s : Nat → Nat) (LS : Nat),
    Canonical (orbit 196 (k - 1)) s LS ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits s r LS LR ∧ LS = LR ∧ 4 ≤ LS ∧
    carry (columnSum s LS) LS = 0 ∧
    ThreeTwelveSeventeenEightPorts (columnSum s LS) LS ∧
    ∃ (t : Nat → Nat) (LT : Nat),
      Canonical (orbit 196 ((k - 1) - 1)) t LT ∧
      step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
      SameIncomingDigits t s LT LS ∧ LT + 1 = LS ∧ 4 ≤ LT ∧
      carry (columnSum t LT) LT = 1 ∧
      TwelveEighteenForkPorts (columnSum t LT) LT ∧
      5 ≤ LT ∧ 5 ≤ LS ∧ 5 ≤ LR ∧ 5 ≤ LP ∧ 5 ≤ LW ∧
      ActualIndexFourSystem (columnSum t LT) (columnSum s LS)
        (columnSum r LR) (columnSum p LP) (columnSum w LW) LT LS LR LP LW) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIndexFour.GenuineSevenFiveIndexFour

example (k H : Nat) (a : Nat → Nat)  :
    Direct196Nongrowth.KFourTwoTwelveNineIndexFour.SameFiveSevenFourIndexFour k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K)) ∧
    K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    columnSum a H 3 ≤ 12) ∧
    ∃ (e : Nat → Nat) (N : Nat),
      Canonical (orbit 196 ((k - 1) - 1)) e N ∧
      step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
      SameIncomingDigits e c N K ∧ N = K ∧ 4 ≤ N ∧
      carry (columnSum e N) N = 0 ∧
      SevenFourteenIncomingPorts (columnSum e N) (columnSum c K) N ∧
      JointFourteenFourth (columnSum c K) (columnSum a H) (columnSum e N) K N ∧
      (columnSum a H 3 = 11 → columnSum c K 2 = 11 →
        GenuineSevenFiveFifteenEighteenIncoming ((k - 1) - 1) N e) ∧
      (columnSum a H 3 = 11 → columnSum c K 2 = 11 →
        columnSum a H 4 = 9 ∧ carry (columnSum a H) 5 = 1 ∧
          backCarry (columnSum a H) H 4 = backCarry (columnSum a H) H 5 ∧
          GenuineSevenFiveIndexFour ((k - 1) - 1) N K H e c a)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIndexFour.SameFiveSevenFourIndexFour

example (k H : Nat) (a : Nat → Nat)  :
    Direct196Nongrowth.KFourTwoTwelveNineIndexFour.GenuineTwoTwelveNineIndexFour k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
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
        (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8))) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIndexFour.GenuineTwoTwelveNineIndexFour

example
    (k H : Nat) (a : Nat → Nat) (hClock : 10 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (hLowThree : carry (columnSum a H) 3 = 0)
    (hOld : SameFiveSevenFourEighteenIncoming k H a) :
    SameFiveSevenFourEighteenIncoming k H a ∧ SameFiveSevenFourIndexFour k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineIndexFour.supplied_five_seven_four_index_four k H a hClock ha hLowThree hOld

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIndexFour.supplied_five_seven_four_index_four

example
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineEighteenIncoming k H a) :
    GenuineTwoTwelveNineEighteenIncoming k H a ∧ GenuineTwoTwelveNineIndexFour k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineIndexFour.supplied_two_twelve_nine_index_four k H a hOld

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIndexFour.supplied_two_twelve_nine_index_four
