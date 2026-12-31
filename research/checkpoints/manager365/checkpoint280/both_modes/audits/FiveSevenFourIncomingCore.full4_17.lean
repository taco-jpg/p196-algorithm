import P196.Direct196Nongrowth.KFourFiveSevenFourIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore

set_option autoImplicit false
set_option Elab.async false

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourFiveSevenFourIncomingCore.TwoThirteenElevenIncomingPorts p q K ↔
      (p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 11 ∧
    carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
    9 ≤ p 3 ∧ carry p 4 = 1 ∧ backCarry p K 4 ≤ 1 ∧
    q 3 + 19 = 2 * p 3 + backCarry p K 4 ∧
    (q 3 = 9 → p 3 = 14 ∧ backCarry p K 4 = 0) ∧
    (q 3 = 11 → p 3 = 15 ∧ backCarry p K 4 = 0) ∧
    (q 3 = 12 → p 3 = 15 ∧ backCarry p K 4 = 1) ∧
    (q 3 = 14 → p 3 = 16 ∧ backCarry p K 4 = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourFiveSevenFourIncomingCore.TwoThirteenElevenIncomingPorts

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourFiveSevenFourIncomingCore.FourteenTwoElevenIncomingPorts p q K ↔
      (p 0 = 14 ∧ carry p 1 = 1 ∧
    ((p 1 = 2 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0) ∨
      (p 1 = 11 ∧ carry p 2 = 1 ∧ backCarry p K 1 = 1)) ∧
    ((p 2 = 2 ∧ carry p 3 = 0 ∧ backCarry p K 2 = 0) ∨
      (p 2 = 11 ∧ carry p 3 = 1 ∧ backCarry p K 2 = 1)) ∧
    backCarry p K 3 ≤ 1 ∧ backCarry p K 4 ≤ 1 ∧
    backCarry p K 3 = (p 3 + backCarry p K 4) / 10 ∧
    carry p 4 = (p 3 + carry p 3) / 10 ∧
    q 3 + 10 * carry p 4 = p 3 + 2 + backCarry p K 3 ∧ q 3 ≤ 12 ∧
    (q 3 = 9 →
      (p 3 = 7 ∧ carry p 4 = 0 ∧ backCarry p K 3 = 0) ∨
      (p 3 = 16 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1)) ∧
    (q 3 = 11 →
      (p 3 = 9 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 3 = 0 ∧ backCarry p K 4 = 0) ∨
      (p 3 = 18 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1)) ∧
    (q 3 = 12 →
      p 3 = 9 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 3 = 1 ∧ backCarry p K 4 = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourFiveSevenFourIncomingCore.FourteenTwoElevenIncomingPorts

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourFiveSevenFourIncomingCore.GenuineFiveSevenFourIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K))) := Iff.rfl

#print axioms Direct196Nongrowth.KFourFiveSevenFourIncomingCore.GenuineFiveSevenFourIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 5)
    (h1 : columnSum a H 1 = 7)
    (h2 : columnSum a H 2 = 4) :
    GenuineFiveSevenFourIncoming k H a := by
  exact Direct196Nongrowth.KFourFiveSevenFourIncomingCore.actual_five_seven_four_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveSevenFourIncomingCore.actual_five_seven_four_incoming
