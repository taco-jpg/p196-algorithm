import P196.Direct196Nongrowth.KFourTwoTwelveNineEarlierChain
import P196.Direct196Nongrowth.KFourFiveSevenFourIncomingCore

/-!
Both predecessor modes of the SAME actual5/7/4 ancestor are retained.
All supplied a/H,c/K,v/J,w/N records remain literal.
For Original13, k=t-6 and104<=k follow from unchanged110<=t.
The new predecessor clock is t-10>=100, explicit in the result.
SOURCE_ONLY_UNCOMPILED; FwdW3 membership is not actual occurrence.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineModeSplit

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineEarlierChain
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore

set_option autoImplicit false
set_option Elab.async false

def GenuineTwoTwelveNineModeSplit (k H : Nat) (a : Nat → Nat) : Prop :=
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
      ∃ (w : Nat → Nat) (N : Nat),
        (Canonical (orbit 196 (((k - 1) - 1) - 1)) w N ∧
          step (orbit 196 (((k - 1) - 1) - 1)) = orbit 196 ((k - 1) - 1) ∧
          SameIncomingDigits w v N J ∧ N = J ∧ 4 ≤ N ∧
          carry (columnSum w N) N = 0 ∧
          FiveSevenFourIncomingPorts (columnSum w N) (columnSum v J) N) ∧
        100 ≤ ((((k - 1) - 1) - 1) - 1) ∧
        GenuineFiveSevenFourIncoming (((k - 1) - 1) - 1) N w

#print axioms GenuineTwoTwelveNineModeSplit

theorem supplied_two_twelve_nine_mode_split
    (k H : Nat) (a : Nat → Nat) (hk : 104 ≤ k)
    (hPrevious : GenuineTwoTwelveNineEarlierChain k H a) :
    GenuineTwoTwelveNineModeSplit k H a := by
  rcases hPrevious with ⟨c, K, hRetained, v, J, hGrowing, hNongrowing⟩
  rcases hNongrowing with
    ⟨w, N, hw, hStep, hDigits, hNJ, hN, hNG, hPorts⟩
  have hSplit :=
    actual_five_seven_four_incoming (((k - 1) - 1) - 1) N w (by omega)
      hw hPorts.1 hPorts.2.1 hPorts.2.2.1
  exact ⟨c, K, hRetained, v, J, hGrowing, w, N,
    ⟨hw, hStep, hDigits, hNJ, hN, hNG, hPorts⟩, by omega, hSplit⟩

#print axioms supplied_two_twelve_nine_mode_split

end Direct196Nongrowth.KFourTwoTwelveNineModeSplit
