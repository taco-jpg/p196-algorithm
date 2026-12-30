import P196.Direct196Nongrowth.KFourTwoTwelveNineEarlierChain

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
