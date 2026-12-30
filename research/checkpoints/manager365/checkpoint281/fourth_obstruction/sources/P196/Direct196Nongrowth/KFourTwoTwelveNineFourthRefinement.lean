import P196.Direct196Nongrowth.KFourTwoTwelveNineModeSplit
import P196.Direct196Nongrowth.KFourTwoThirteenElevenFourthCore

/-!
The SAME retained5/7/4 predecessor cannot be nongrowing:
its actual2/13/11 fourth coefficient is0 but its retained reflected inlet requires at least9.
Every supplied ancestor and original mode record is preserved.
Growth leaves target fourth<=12 and removes only the old5/7/4 fourth14 continuation.
No whole Original13 E1=0 five-case row is declared excluded.
SOURCE_ONLY_UNCOMPILED. No additional clock, width, carry or band premise is introduced.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoThirteenElevenFourthCore

set_option autoImplicit false
set_option Elab.async false

def SameFiveSevenFourGrowingIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K)) ∧
    K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    columnSum a H 3 ≤ 12

#print axioms SameFiveSevenFourGrowingIncoming

def GenuineTwoTwelveNineFourthRefinement (k H : Nat) (a : Nat → Nat) : Prop :=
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
        GenuineFiveSevenFourIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourGrowingIncoming (((k - 1) - 1) - 1) N w ∧
        columnSum w N 3 ≤ 12 ∧
        (columnSum v J 3 = 9 →
          columnSum w N 3 = 9 ∧ backCarry (columnSum w N) N 4 = 1 ∧
            carry (columnSum w N) 4 = 0)

#print axioms GenuineTwoTwelveNineFourthRefinement

theorem supplied_five_seven_four_growing
    (k H : Nat) (a : Nat → Nat) (hk : 5 ≤ k)
    (hIncoming : GenuineFiveSevenFourIncoming k H a) :
    GenuineFiveSevenFourIncoming k H a ∧ SameFiveSevenFourGrowingIncoming k H a := by
  refine ⟨hIncoming, ?_⟩
  rcases hIncoming with ⟨c, K, hc, hStep, hDigits, hModes⟩
  have hOriginalModes := hModes
  rcases hModes with hNG | hGrow
  · rcases hNG with ⟨hKH, hK, hZero, hPorts⟩
    have hActual := actual_two_thirteen_eleven_incoming (k - 1) K c (by omega)
      hc hPorts.1 hPorts.2.1 hPorts.2.2.1
    have hFourthZero : columnSum c K 3 = 0 := by
      rcases hActual with
        ⟨e, N, hE, hStepE, hDigitsE, hWidthE, hRoomE, hNGE, hPortsE,
          hPriorE, hNineE, hCarryE, hBackE, hFourthZero⟩
      exact hFourthZero
    have hFourthLower : 9 ≤ columnSum c K 3 := by
      rcases hPorts with ⟨_, _, _, _, _, _, _, _, _, hLower, _⟩
      exact hLower
    omega
  · rcases hGrow with ⟨hKH, hK, hOne, hPorts⟩
    have hUpper : columnSum a H 3 ≤ 12 := by
      rcases hPorts with ⟨_, _, _, _, _, _, _, _, _, hUpper, _⟩
      exact hUpper
    exact ⟨c, K, hc, hStep, hDigits, hOriginalModes, hKH, hK, hOne, hPorts, hUpper⟩

#print axioms supplied_five_seven_four_growing

theorem supplied_two_twelve_nine_fourth_refinement
    (k H : Nat) (a : Nat → Nat)
    (hPrevious : GenuineTwoTwelveNineModeSplit k H a) :
    GenuineTwoTwelveNineModeSplit k H a ∧ GenuineTwoTwelveNineFourthRefinement k H a := by
  refine ⟨hPrevious, ?_⟩
  rcases hPrevious with
    ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock, hIncoming⟩
  rcases hNongrowing with ⟨hw, hStep, hDigits, hNJ, hN, hNG, hPorts⟩
  have hForced := supplied_five_seven_four_growing
    (((k - 1) - 1) - 1) N w (by omega) hIncoming
  have hUpper : columnSum w N 3 ≤ 12 := by
    rcases hForced.2 with
      ⟨p, M, hp, hStepP, hDigitsP, hModesP, hWidthP, hMP, hGrowthP, hPortsP, hUpper⟩
    exact hUpper
  have hNine : columnSum v J 3 = 9 →
      columnSum w N 3 = 9 ∧ backCarry (columnSum w N) N 4 = 1 ∧
        carry (columnSum w N) 4 = 0 := by
    intro hV
    rcases hPorts with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNine⟩
    rcases hNine hV with hLow | hHigh
    · exact hLow
    · omega
  exact ⟨c, K, hRetained, v, J, hGrowing, w, N,
    ⟨hw, hStep, hDigits, hNJ, hN, hNG, hPorts⟩, hClock, hIncoming,
    hForced.2, hUpper, hNine⟩

#print axioms supplied_two_twelve_nine_fourth_refinement

end Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
