import P196.Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoThirteenElevenFourthCore
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement

set_option autoImplicit false
set_option Elab.async false

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.SameFiveSevenFourGrowingIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K)) ∧
    K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    columnSum a H 3 ≤ 12) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.SameFiveSevenFourGrowingIncoming

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.GenuineTwoTwelveNineFourthRefinement k H a ↔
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
            carry (columnSum w N) 4 = 0)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.GenuineTwoTwelveNineFourthRefinement

example
    (k H : Nat) (a : Nat → Nat) (hk : 5 ≤ k)
    (hIncoming : GenuineFiveSevenFourIncoming k H a) :
    GenuineFiveSevenFourIncoming k H a ∧ SameFiveSevenFourGrowingIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.supplied_five_seven_four_growing k H a hk hIncoming

#print axioms Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.supplied_five_seven_four_growing

example
    (k H : Nat) (a : Nat → Nat)
    (hPrevious : GenuineTwoTwelveNineModeSplit k H a) :
    GenuineTwoTwelveNineModeSplit k H a ∧ GenuineTwoTwelveNineFourthRefinement k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.supplied_two_twelve_nine_fourth_refinement k H a hPrevious

#print axioms Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement.supplied_two_twelve_nine_fourth_refinement
