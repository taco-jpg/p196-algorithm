import P196.Direct196Nongrowth.KFourTwoTwelveNineJointFourth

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

set_option autoImplicit false
set_option Elab.async false

example (p q r : Nat → Nat) (K N : Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineJointFourth.JointFourteenFourth p q r K N ↔
      ((p 2 = 11 → q 3 ≤ 11) ∧
    (q 3 = 12 →
      p 2 = 2 ∧ p 3 = 9 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 3 = 1 ∧ backCarry p K 4 = 1) ∧
    (p 1 = 2 → p 2 = 11 → q 3 ≤ 10) ∧
    (q 3 = 11 → p 2 = 11 →
      p 1 = 11 ∧ p 3 = 18 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1 ∧
        r 0 = 7 ∧ r 1 = 5 ∧ r 2 = 15 ∧
        carry r 3 = 1 ∧ backCarry r N 3 = 1 ∧
        r 3 = 18 ∧ backCarry r N 4 = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineJointFourth.JointFourteenFourth

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineJointFourth.SameFiveSevenFourJointIncoming k H a ↔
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
      JointFourteenFourth (columnSum c K) (columnSum a H) (columnSum e N) K N) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineJointFourth.SameFiveSevenFourJointIncoming

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineJointFourth.GenuineTwoTwelveNineJointFourth k H a ↔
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
        SameFiveSevenFourJointIncoming (((k - 1) - 1) - 1) N w) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineJointFourth.GenuineTwoTwelveNineJointFourth

example
    (p q : Nat → Nat) (K : Nat)
    (hPorts : FourteenTwoElevenIncomingPorts p q K) :
    (p 2 = 11 → q 3 ≤ 11) ∧ (q 3 = 12 → p 2 = 2) := by
  exact Direct196Nongrowth.KFourTwoTwelveNineJointFourth.retained_fourth_by_third p q K hPorts

#print axioms Direct196Nongrowth.KFourTwoTwelveNineJointFourth.retained_fourth_by_third

example
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (hIncoming : SameFiveSevenFourGrowingIncoming k H a) :
    SameFiveSevenFourGrowingIncoming k H a ∧ SameFiveSevenFourJointIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineJointFourth.supplied_five_seven_four_joint_fourth k H a hk hIncoming

#print axioms Direct196Nongrowth.KFourTwoTwelveNineJointFourth.supplied_five_seven_four_joint_fourth

example
    (k H : Nat) (a : Nat → Nat)
    (hPrevious : GenuineTwoTwelveNineFourthRefinement k H a) :
    GenuineTwoTwelveNineFourthRefinement k H a ∧ GenuineTwoTwelveNineJointFourth k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineJointFourth.supplied_two_twelve_nine_joint_fourth k H a hPrevious

#print axioms Direct196Nongrowth.KFourTwoTwelveNineJointFourth.supplied_two_twelve_nine_joint_fourth
