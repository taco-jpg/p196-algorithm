import P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing
import P196.Direct196Nongrowth.LEightPrefixesGrowingMParents

/-! SOURCE_ONLY_UNCOMPILED. Phase-free exclusion of [4,4,8,9,18] through complete public suppliers. -/
namespace P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

theorem no_l_448918
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧
      nextColumns q N 2 = 8 ∧ nextColumns q N 3 = 9 ∧
      nextColumns q N 4 = 18) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  by_cases hZero : carry q N = 0
  · exact P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing.no_nongrowing_l_448918
      q N hq hN hZero h0 h1 h2 h3 h4
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    have hBound :=
      P196.Direct196Nongrowth.LEightPrefixesGrowingMParents.growing_l_4489_fifth_le_eleven
        q N hq hN hGrow ⟨h0,h1,h2,h3⟩
    have hImpossible : 18 ≤ 11 := by
      simpa only [h4] using hBound
    exact (by decide : ¬ (18 ≤ 11)) hImpossible

theorem numeric_no_l_448918
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧
      columnSum l L 2 = 8 ∧ columnSum l L 3 = 9 ∧ columnSum l L 4 = 18) :
    False := by
  obtain ⟨_hL9,hM8,_hGrow,_hRelation,_hWidth,hMap,_hHead,_hLow,_hBack⟩ :=
    P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing.l_448918_forces_growing_predecessor
      n t hn ht m l M L hm hl hL hWord
  have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) m M hm
  have hIndex (i : Nat) (hi : i < 5) : i < L :=
    Nat.lt_of_lt_of_le hi hL
  have hOut : nextColumns (columnSum m M) M 0 = 4 ∧
      nextColumns (columnSum m M) M 1 = 4 ∧
      nextColumns (columnSum m M) M 2 = 8 ∧
      nextColumns (columnSum m M) M 3 = 9 ∧
      nextColumns (columnSum m M) M 4 = 18 := by
    simpa only [hMap 0 (hIndex 0 (by decide)),hMap 1 (hIndex 1 (by decide)),
      hMap 2 (hIndex 2 (by decide)),hMap 3 (hIndex 3 (by decide)),
      hMap 4 (hIndex 4 (by decide))] using hWord
  exact no_l_448918 (columnSum m M) M hmA hM5 hOut

#print axioms no_l_448918
#print axioms numeric_no_l_448918
end P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction
