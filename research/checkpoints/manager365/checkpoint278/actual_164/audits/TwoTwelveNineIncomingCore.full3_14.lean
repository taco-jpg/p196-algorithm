import P196.Direct196Nongrowth.KFourTwoTwelveNineIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore

set_option autoImplicit false
set_option Elab.async false

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.OneSixFourIncomingPorts p q K ↔
    (p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 4 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
    backCarry p K 1 = 0 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 1 ∧
    9 ≤ p 3 ∧ backCarry p K 4 ≤ 1 ∧
    q 3 + 10 * (carry p 4 + 1) = 2 * p 3 + backCarry p K 4 ∧
    (q 3 = 4 → p 3 = 12 ∧ backCarry p K 4 = 0 ∧ carry p 4 = 1) ∧
    (q 3 = 5 → p 3 = 12 ∧ backCarry p K 4 = 1 ∧ carry p 4 = 1) ∧
    (q 3 = 6 → p 3 = 13 ∧ backCarry p K 4 = 0 ∧ carry p 4 = 1) ∧
    (q 3 = 9 →
      (p 3 = 9 ∧ backCarry p K 4 = 1 ∧ carry p 4 = 0) ∨
      (p 3 = 14 ∧ backCarry p K 4 = 1 ∧ carry p 4 = 1))) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.OneSixFourIncomingPorts

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.GenuineTwoTwelveNineIncoming k H a ↔
    (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.GenuineTwoTwelveNineIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 2)
    (h1 : columnSum a H 1 = 12)
    (h2 : columnSum a H 2 = 9) :
    GenuineTwoTwelveNineIncoming k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.actual_two_twelve_nine_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourTwoTwelveNineIncomingCore.actual_two_twelve_nine_incoming
