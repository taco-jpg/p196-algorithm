import P196.Direct196Nongrowth.KFourOneSixFourIncomingCore
import P196.Direct196Nongrowth.KFourTwoTwelveNineGrowingChain

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore

set_option autoImplicit false
set_option Elab.async false

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourOneSixFourIncomingCore.TenFourteenNineIncomingPorts p q K ↔
      (p 0 = 10 ∧ p 1 = 14 ∧ p 2 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 0 ∧
    p 3 ≤ 9 ∧ backCarry p K 4 ≤ 1 ∧
    q 3 + 10 * carry p 4 = p 3 + 10 ∧
    (q 3 = 12 → p 3 = 2 ∧ carry p 4 = 0) ∧
    (q 3 = 13 → p 3 = 3 ∧ carry p 4 = 0) ∧
    (q 3 = 14 → p 3 = 4 ∧ carry p 4 = 0) ∧
    (q 3 = 9 → p 3 = 9 ∧ carry p 4 = 1 ∧ backCarry p K 4 = 0)) := Iff.rfl

#print axioms Direct196Nongrowth.KFourOneSixFourIncomingCore.TenFourteenNineIncomingPorts

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourOneSixFourIncomingCore.GenuineOneSixFourIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K + 1 = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 1 ∧
    TenFourteenNineIncomingPorts (columnSum c K) (columnSum a H) K) := Iff.rfl

#print axioms Direct196Nongrowth.KFourOneSixFourIncomingCore.GenuineOneSixFourIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 1)
    (h1 : columnSum a H 1 = 6)
    (h2 : columnSum a H 2 = 4) :
    GenuineOneSixFourIncoming k H a := by
  exact Direct196Nongrowth.KFourOneSixFourIncomingCore.actual_one_six_four_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourOneSixFourIncomingCore.actual_one_six_four_incoming

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineGrowingChain

set_option autoImplicit false
set_option Elab.async false

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineGrowingChain.GenuineTwoTwelveNineGrowingChain k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
      carry (columnSum c K) K = 0 ∧
      OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) ∧
    GenuineOneSixFourIncoming (k - 1) K c) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineGrowingChain.GenuineTwoTwelveNineGrowingChain

example
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (hPrevious : GenuineTwoTwelveNineIncoming k H a) :
    GenuineTwoTwelveNineGrowingChain k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineGrowingChain.supplied_two_twelve_nine_growing_previous k H a hk hPrevious

#print axioms Direct196Nongrowth.KFourTwoTwelveNineGrowingChain.supplied_two_twelve_nine_growing_previous
