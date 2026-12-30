import P196.Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore

set_option autoImplicit false
set_option Elab.async false

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.SevenIncomingCases p q K ↔
      ((q 1 = 2 ∧ q 2 = 2 ∧ p 1 = 1 ∧ p 2 = 1 ∧
      carry p 3 = 0 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 0) ∨
  (q 1 = 2 ∧ q 2 = 11 ∧ p 1 = 1 ∧ p 2 = 5 ∧
      carry p 3 = 0 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 1) ∨
  (q 1 = 11 ∧ q 2 = 2 ∧ p 1 = 5 ∧ p 2 = 11 ∧
      carry p 3 = 1 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 0) ∨
  (q 1 = 11 ∧ q 2 = 11 ∧ p 1 = 5 ∧ p 2 = 15 ∧
      carry p 3 = 1 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.SevenIncomingCases

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.SevenFourteenIncomingPorts p q K ↔
      (p 0 = 7 ∧ carry p 1 = 0 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0 ∧
    SevenIncomingCases p q K ∧ p 3 ≤ 18 ∧ backCarry p K 4 ≤ 1 ∧
    carry p 4 = (p 3 + carry p 3) / 10 ∧
    backCarry p K 3 = (p 3 + backCarry p K 4) / 10 ∧
    q 3 + 10 * (carry p 4 + backCarry p K 3) =
      2 * p 3 + carry p 3 + backCarry p K 4 ∧
    (q 1 = 2 → q 2 = 11 → q 3 ≤ 17) ∧
    (q 2 = 11 → q 3 = 18 →
      q 1 = 11 ∧ p 1 = 5 ∧ p 2 = 15 ∧
        carry p 3 = 1 ∧ backCarry p K 3 = 1 ∧
        p 3 = 18 ∧ backCarry p K 4 = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.SevenFourteenIncomingPorts

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.GenuineFourteenTwoElevenIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    SevenFourteenIncomingPorts (columnSum c K) (columnSum a H) K) := Iff.rfl

#print axioms Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.GenuineFourteenTwoElevenIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 14)
    (h1 : columnSum a H 1 = 2 ∨ columnSum a H 1 = 11)
    (h2 : columnSum a H 2 = 2 ∨ columnSum a H 2 = 11) :
    GenuineFourteenTwoElevenIncoming k H a := by
  exact Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.actual_fourteen_two_eleven_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore.actual_fourteen_two_eleven_incoming
