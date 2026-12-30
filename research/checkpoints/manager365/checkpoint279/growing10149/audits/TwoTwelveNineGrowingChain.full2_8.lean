import P196.Direct196Nongrowth.KFourTwoTwelveNineGrowingChain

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
