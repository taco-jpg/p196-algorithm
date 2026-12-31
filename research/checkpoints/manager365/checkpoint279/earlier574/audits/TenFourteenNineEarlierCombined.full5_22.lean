import P196.Direct196Nongrowth.KFourTenFourteenNineIncomingCore
import P196.Direct196Nongrowth.KFourTwoTwelveNineEarlierChain

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore

set_option autoImplicit false
set_option Elab.async false

example (p q : Nat → Nat) (K : Nat) :
    Direct196Nongrowth.KFourTenFourteenNineIncomingCore.FiveSevenFourIncomingPorts p q K ↔
      (p 0 = 5 ∧ p 1 = 7 ∧ p 2 = 4 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
    backCarry p K 1 = 0 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 1 ∧
    9 ≤ p 3 ∧ backCarry p K 4 ≤ 1 ∧
    q 3 + 10 * (carry p 4 + 1) = 2 * p 3 + backCarry p K 4 ∧
    (q 3 = 2 → p 3 = 11 ∧ backCarry p K 4 = 0 ∧ carry p 4 = 1) ∧
    (q 3 = 3 → p 3 = 11 ∧ backCarry p K 4 = 1 ∧ carry p 4 = 1) ∧
    (q 3 = 4 → p 3 = 12 ∧ backCarry p K 4 = 0 ∧ carry p 4 = 1) ∧
    (q 3 = 9 →
      (p 3 = 9 ∧ backCarry p K 4 = 1 ∧ carry p 4 = 0) ∨
      (p 3 = 14 ∧ backCarry p K 4 = 1 ∧ carry p 4 = 1))) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTenFourteenNineIncomingCore.FiveSevenFourIncomingPorts

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTenFourteenNineIncomingCore.GenuineTenFourteenNineIncoming k H a ↔
      (∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    FiveSevenFourIncomingPorts (columnSum c K) (columnSum a H) K) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTenFourteenNineIncomingCore.GenuineTenFourteenNineIncoming

example
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 10)
    (h1 : columnSum a H 1 = 14)
    (h2 : columnSum a H 2 = 9) :
    GenuineTenFourteenNineIncoming k H a := by
  exact Direct196Nongrowth.KFourTenFourteenNineIncomingCore.actual_ten_fourteen_nine_incoming k H a hk ha h0 h1 h2

#print axioms Direct196Nongrowth.KFourTenFourteenNineIncomingCore.actual_ten_fourteen_nine_incoming

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineGrowingChain
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineEarlierChain

set_option autoImplicit false
set_option Elab.async false

example (k H : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.KFourTwoTwelveNineEarlierChain.GenuineTwoTwelveNineEarlierChain k H a ↔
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
      GenuineTenFourteenNineIncoming ((k - 1) - 1) J v) := Iff.rfl

#print axioms Direct196Nongrowth.KFourTwoTwelveNineEarlierChain.GenuineTwoTwelveNineEarlierChain

example
    (k H : Nat) (a : Nat → Nat) (hk : 5 ≤ k)
    (hPrevious : GenuineTwoTwelveNineGrowingChain k H a) :
    GenuineTwoTwelveNineEarlierChain k H a := by
  exact Direct196Nongrowth.KFourTwoTwelveNineEarlierChain.supplied_two_twelve_nine_earlier_previous k H a hk hPrevious

#print axioms Direct196Nongrowth.KFourTwoTwelveNineEarlierChain.supplied_two_twelve_nine_earlier_previous
