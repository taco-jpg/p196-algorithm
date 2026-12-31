import P196.Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
import P196.Direct196Nongrowth.KFourOneSixFourIncomingCore

/-!
The already supplied actual 1/6/4 predecessor is retained whole.
Its genuine previous edge is attached to the SAME c/K, without replacement.
At the Original13 clock k=t-6, the existing ht>=110 supplies4<=k.
SOURCE_ONLY_UNCOMPILED; no additional Original13 caller premise or global closure.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineGrowingChain

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore

set_option autoImplicit false
set_option Elab.async false

def GenuineTwoTwelveNineGrowingChain (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
      carry (columnSum c K) K = 0 ∧
      OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) ∧
    GenuineOneSixFourIncoming (k - 1) K c

#print axioms GenuineTwoTwelveNineGrowingChain

theorem supplied_two_twelve_nine_growing_previous
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (hPrevious : GenuineTwoTwelveNineIncoming k H a) :
    GenuineTwoTwelveNineGrowingChain k H a := by
  rcases hPrevious with
    ⟨c, K, hc, hStep, hDigits, hKH, hK, hNG, hPorts⟩
  have hGrowing :=
    actual_one_six_four_incoming (k - 1) K c (by omega)
      hc hPorts.1 hPorts.2.1 hPorts.2.2.1
  exact ⟨c, K, ⟨hc, hStep, hDigits, hKH, hK, hNG, hPorts⟩, hGrowing⟩

#print axioms supplied_two_twelve_nine_growing_previous

end Direct196Nongrowth.KFourTwoTwelveNineGrowingChain
