import P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
Retains the complete SAME-row high-cut result and appends its genuine fifth-column
profile. Widths V=8,9,10 are excluded on the returned digit row; L>=12 and k>=17
are derived with no caller-age premise.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem paired_fifth_high_cut_width
    (v : Nat → Nat) (V : Nat) (hV : 8 ≤ V)
    (h3 : columnSum v V 3 = 4)
    (h4 : columnSum v V 4 = 9)
    (hLow : carry (columnSum v V) 5 = 0)
    (hHigh : carry (columnSum v V) (V-5) = 1) :
    11 ≤ V := by
  by_cases hwide : 11 ≤ V
  · exact hwide
  · have hcases : V = 8 ∨ V = 9 ∨ V = 10 := by omega
    rcases hcases with h8 | h9 | h10
    · have hSym := columnSum_symmetric v V 3 (by omega)
      have hIndex : V-1-3 = 4 := by omega
      have hImpossible : (4 : Nat) = 9 := by
        simpa only [hIndex, h3, h4] using hSym
      omega
    · have hCenter : columnSum v V 4 = 2 * v 4 := by
        simpa only [h9] using odd_center_input v 4
      omega
    · have hIndex : V-5 = 5 := by omega
      have hImpossible : (0 : Nat) = 1 := by
        simpa only [hIndex, hLow] using hHigh
      omega

theorem actual196_two_eleven_three_four_high_cut_fifth_profile
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 2)
    (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 3)
    (h3 : columnSum d L 3 = 4)
    (hHigh : carry (columnSum d L) (L-4) = 1) :
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ L ∧ 9 ≤ k ∧
      Canonical (orbit 196 (k-1)) q L ∧
      Canonical (orbit 196 (k-2)) v V ∧
      Admissible L (columnSum q L) ∧ Admissible V (columnSum v V) ∧
      V+1 = L ∧
      nextWidth (columnSum q L) L = L ∧
      nextWidth (columnSum v V) V = L ∧
      (∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i) ∧
      (∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q L) V L ∧
      [columnSum q L 0, columnSum q L 1, columnSum q L 2, columnSum q L 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q L) 0, carry (columnSum q L) 1, carry (columnSum q L) 2,
        carry (columnSum q L) 3, carry (columnSum q L) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q L) L, carry (columnSum q L) (L-1), carry (columnSum q L) (L-2),
        carry (columnSum q L) (L-3), carry (columnSum q L) (L-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ L ∧ 11 ≤ k ∧
      columnSum q L 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q L) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q L) (L-5) = e ∧
        columnSum d L 4 = 9+e ∧ carry (columnSum d L) 5 = e) ∧
      12 ≤ L ∧ 17 ≤ k := by
  obtain ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqd, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hL9, hk11⟩ :=
    actual196_two_eleven_three_four_high_cut_incoming_profile
      k d L hd hL h0 h1 h2 h3 hHigh
  have hTarget :
      Admissible (nextWidth (columnSum q L) L) (columnSum d L) := by
    simpa only [hQL] using
      (NormalizationBridge.canonical_admissible (orbit 196 k) d L hd)
  have hRoom : 6 ≤ nextWidth (columnSum q L) L := by omega
  have hTargetJoin :
      ∀ i, i < nextWidth (columnSum q L) L →
        nextColumns (columnSum q L) L i = columnSum d L i := by
    intro i hi
    exact hqd i (by omega)
  have hTargetHigh :
      carry (columnSum d L) (nextWidth (columnSum q L) L-4) = 1 := by
    simpa only [hQL] using hHigh
  obtain ⟨hq4, hv3, hv4, hvLow4, hvLow5,
    hvHigh4, hvHigh5, hqLow5, hFifthTarget⟩ :=
    two_incoming_two_eleven_three_four_high_cut_fifth_profile
      (columnSum v V) (columnSum q L) (columnSum d L) V L
      hvAdm hqAdm hTarget hvQ hvq hRoom hTargetJoin h0 h1 h2 h3 hTargetHigh
  have hV8 : 8 ≤ V := by omega
  have hV11 : 11 ≤ V :=
    paired_fifth_high_cut_width v V hV8 hv3 hv4 hvLow5 hvHigh5
  have hL12 : 12 ≤ L := by omega
  obtain ⟨e, W, he, hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hW : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) d L hd)
  have hk17 : 17 ≤ k := by omega
  exact ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqd, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hL9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthTarget, hL12, hk17⟩

#print axioms actual196_two_eleven_three_four_high_cut_fifth_profile

end P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile
