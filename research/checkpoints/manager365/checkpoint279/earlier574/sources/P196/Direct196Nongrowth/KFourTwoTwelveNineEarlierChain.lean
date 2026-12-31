import P196.Direct196Nongrowth.KFourTwoTwelveNineGrowingChain
import P196.Direct196Nongrowth.KFourTenFourteenNineIncomingCore

/-!
Retain the SAME a/H, c/K and v/J from the supplied actual chain.
Only the genuine predecessor of v/J is appended.
The Original13 clock k=t-6 obtains5<=k internally from its existing ht>=110.
SOURCE_ONLY_UNCOMPILED; no selector exclusion or actual occurrence is claimed.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineEarlierChain

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineGrowingChain
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore

set_option autoImplicit false
set_option Elab.async false

def GenuineTwoTwelveNineEarlierChain (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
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
      GenuineTenFourteenNineIncoming ((k - 1) - 1) J v

#print axioms GenuineTwoTwelveNineEarlierChain

theorem supplied_two_twelve_nine_earlier_previous
    (k H : Nat) (a : Nat → Nat) (hk : 5 ≤ k)
    (hPrevious : GenuineTwoTwelveNineGrowingChain k H a) :
    GenuineTwoTwelveNineEarlierChain k H a := by
  rcases hPrevious with ⟨c, K, hRetained, hGrowing⟩
  rcases hGrowing with
    ⟨v, J, hv, hStep, hDigits, hJK, hJ, hGrow, hPorts⟩
  have hEarlier :=
    actual_ten_fourteen_nine_incoming ((k - 1) - 1) J v (by omega)
      hv hPorts.1 hPorts.2.1 hPorts.2.2.1
  exact ⟨c, K, hRetained, v, J,
    ⟨hv, hStep, hDigits, hJK, hJ, hGrow, hPorts⟩, hEarlier⟩

#print axioms supplied_two_twelve_nine_earlier_previous

end Direct196Nongrowth.KFourTwoTwelveNineEarlierChain
