import P196.Direct196Nongrowth.KFourTwoThirteenElevenFourthCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoThirteenElevenFourthCore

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
