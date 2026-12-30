import P196.Direct196Nongrowth.KFourTwoThirteenElevenFourthCore
import P196.Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoThirteenElevenFourthCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement

set_option autoImplicit false
set_option Elab.async false

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.TenFiveNineIncomingPorts p q K ↔
      (p 0 = 10 ∧ p 1 = 5 ∧ p 2 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
    backCarry p K 1 = 0 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
    backCarry p K 4 ≤ 1 ∧ 9 ≤ p 3 ∧ carry p 4 = p 3 / 10 ∧
    q 3 + 10 * carry p 4 = p 3 ∧ q 3 ≤ 9 ∧
    (q 3 = 9 → p 3 = 9 ∧ backCarry p K 4 = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.TenFiveNineIncomingPorts

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.OneSixFifteenIncomingPorts p q K ↔
      (p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 15 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
    backCarry p K 1 = 0 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
    backCarry p K 4 ≤ 1 ∧ 9 ≤ p 3 ∧ carry p 4 = (p 3 + 1) / 10 ∧
    q 3 + 10 * (carry p 4 + 1) = 2 * p 3 + 1 + backCarry p K 4) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.OneSixFifteenIncomingPorts

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.GenuineOneSixFifteenIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K + 1 = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 1 ∧
    TenFiveNineIncomingPorts (columnSum c K) (columnSum a H) K) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.GenuineOneSixFifteenIncoming

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.GenuineTwoThirteenElevenIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    OneSixFifteenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    GenuineOneSixFifteenIncoming (k - 1) K c ∧
    columnSum c K 3 = 9 ∧ carry (columnSum c K) 4 = 1 ∧
    backCarry (columnSum c K) K 4 = 1 ∧ columnSum a H 3 = 0) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.GenuineTwoThirteenElevenIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 1)
    (h1 : columnSum a H 1 = 6)
    (h2 : columnSum a H 2 = 15) :
    GenuineOneSixFifteenIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.actual_one_six_fifteen_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.actual_one_six_fifteen_incoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 2)
    (h1 : columnSum a H 1 = 13)
    (h2 : columnSum a H 2 = 11) :
    GenuineTwoThirteenElevenIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.actual_two_thirteen_eleven_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourTwoThirteenElevenFourthCore.actual_two_thirteen_eleven_incoming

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
