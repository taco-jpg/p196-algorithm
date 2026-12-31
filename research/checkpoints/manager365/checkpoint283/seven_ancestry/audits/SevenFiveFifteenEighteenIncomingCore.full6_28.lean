import P196.Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore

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
