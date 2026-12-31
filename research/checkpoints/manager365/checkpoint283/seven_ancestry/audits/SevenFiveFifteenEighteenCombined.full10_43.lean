import P196.Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore
import P196.Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming

set_option autoImplicit false
set_option Elab.async false

example (p : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.ThreeTwelveSeventeenEightPorts p K ↔
      (p 0 = 3 ∧ p 1 = 12 ∧ p 2 = 17 ∧ p 3 = 8 ∧
    carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 2 = 1 ∧
    backCarry p K 3 = 0 ∧ backCarry p K 4 = 1) := Iff.rfl

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.ThreeTwelveSeventeenEightPorts

example (p : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.TwelveEighteenForkPorts p K ↔
      (p 0 = 12 ∧ p 1 = 18 ∧ carry p 1 = 1 ∧ carry p 2 = 1 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 4 ≤ 1 ∧
    carry p 4 = (p 3 + carry p 3) / 10 ∧
    backCarry p K 3 = (p 3 + backCarry p K 4) / 10 ∧
    8 + 10 * (carry p 4 + backCarry p K 2) =
      p 3 + p 2 + carry p 3 + backCarry p K 3 ∧
    ((p 2 = 8 ∧ p 3 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 2 = 0 ∧ backCarry p K 3 = 0) ∨
      (p 2 = 17 ∧ p 3 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
        backCarry p K 2 = 1 ∧ backCarry p K 3 = 0) ∨
      (p 2 = 17 ∧ p 3 = 9 ∧ carry p 3 = 1 ∧ carry p 4 = 1 ∧
        backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
        backCarry p K 4 = 1))) := Iff.rfl

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.TwelveEighteenForkPorts

example
    (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.GenuineThreeTwelveSeventeenEightIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K + 1 = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 1 ∧
    TwelveEighteenForkPorts (columnSum c K) K) := Iff.rfl

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.GenuineThreeTwelveSeventeenEightIncoming

example
    (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.GenuineSevenFiveFifteenEighteenIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    ThreeTwelveSeventeenEightPorts (columnSum c K) K ∧
    GenuineThreeTwelveSeventeenEightIncoming (k - 1) K c) := Iff.rfl

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.GenuineSevenFiveFifteenEighteenIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 3) (h1 : columnSum a H 1 = 12)
    (h2 : columnSum a H 2 = 17) (h3 : columnSum a H 3 = 8) :
    GenuineThreeTwelveSeventeenEightIncoming k H a := by
  exact Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.actual_three_twelve_seventeen_eight_incoming k H a hk ha h0 h1 h2 h3

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.actual_three_twelve_seventeen_eight_incoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 7) (h1 : columnSum a H 1 = 5)
    (h2 : columnSum a H 2 = 15) (h3 : columnSum a H 3 = 18) :
    GenuineSevenFiveFifteenEighteenIncoming k H a := by
  exact Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.actual_seven_five_fifteen_eighteen_incoming k H a hk ha h0 h1 h2 h3

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore.actual_seven_five_fifteen_eighteen_incoming

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.SameFiveSevenFourEighteenIncoming k H a ↔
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
        GenuineSevenFiveFifteenEighteenIncoming ((k - 1) - 1) N e)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.SameFiveSevenFourEighteenIncoming

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.GenuineTwoTwelveNineEighteenIncoming k H a ↔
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
        SameFiveSevenFourEighteenIncoming (((k - 1) - 1) - 1) N w) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.GenuineTwoTwelveNineEighteenIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 6 ≤ k)
    (hIncoming : SameFiveSevenFourJointIncoming k H a) :
    SameFiveSevenFourJointIncoming k H a ∧ SameFiveSevenFourEighteenIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.supplied_five_seven_four_eighteen_incoming k H a hk hIncoming

#print axioms Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.supplied_five_seven_four_eighteen_incoming

example
    (k H : Nat) (a : Nat → Nat)
    (hPrevious : GenuineTwoTwelveNineJointFourth k H a) :
    GenuineTwoTwelveNineJointFourth k H a ∧ GenuineTwoTwelveNineEighteenIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.supplied_two_twelve_nine_eighteen_incoming k H a hPrevious

#print axioms Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming.supplied_two_twelve_nine_eighteen_incoming
