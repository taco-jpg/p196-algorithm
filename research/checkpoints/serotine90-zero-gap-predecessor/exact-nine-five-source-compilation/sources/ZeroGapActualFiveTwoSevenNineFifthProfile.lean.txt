import P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile
import P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
A SAME actual5/2/7/9 row has a restricted fifth column through its retained
nongrowing2/11/3/4 predecessor. Both suppliers are reused without modifying
their full public types. Their source-only status remains explicit.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_five_two_seven_nine_fifth_profile
    (k : Nat) (d : Nat → Nat) (W : Nat)
    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7)
    (h3 : columnSum d W 3 = 9) :
    ∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      12 ≤ W ∧ 18 ≤ k ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p W) 0, carry (columnSum p W) 1,
        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p W) W, carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p W 4 = 9+e ∧
      carry (columnSum p W) 5 = e ∧
      carry (columnSum p W) (W-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨
       (e = 1 ∧ columnSum d W 4 = f)) := by
  have hAdmissible : Admissible W (columnSum d W) :=
    NormalizationBridge.canonical_admissible (orbit 196 k) d W hd
  have hW5 : 5 ≤ W := by
    by_cases hFour : W = 4
    · have hSym : columnSum d W 0 = columnSum d W (W-1) := by
        simpa only [Nat.sub_zero] using hAdmissible.2.2.2.1 0 (by omega)
      have hIndex : W-1 = 3 := by omega
      rw [hIndex, h0, h3] at hSym
      omega
    · omega
  obtain ⟨a, Z, ha, _, hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hWidths : W = Z :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) a Z ha)
  have hk : 0 < k := by omega
  obtain ⟨p, z, h, hp, hpa, hNG, hWidth, hEdge, _hh, hPrefix, hLow, hHigh, hCases⟩ :=
    P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile
      k W 9 d hk hd hW5 (Or.inr (Or.inl rfl)) h0 h1 h2 h3
  have hSelected : z = 4 ∧ h = 1 := by
    rcases hCases with hTen | hNine | hFourteen
    · have hBad := hTen.1
      omega
    · exact ⟨hNine.2.1, hNine.2.2⟩
    · have hBad := hFourteen.1
      omega
  rw [hSelected.1] at hPrefix
  rw [hSelected.2] at hHigh
  obtain ⟨hp0, hPrefix1⟩ := List.cons.inj hPrefix
  obtain ⟨hp1, hPrefix2⟩ := List.cons.inj hPrefix1
  obtain ⟨hp2, hPrefix3⟩ := List.cons.inj hPrefix2
  have hp3 : columnSum p W 3 = 4 := (List.cons.inj hPrefix3).1
  have hLow4 : carry (columnSum p W) 4 = 0 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hLow).2).2).2).2).1
  have hHigh4 : carry (columnSum p W) (W-4) = 1 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hHigh).2).2).2).2).1
  obtain ⟨_q, _v, _V, _a, _b, _c, _h, hDetails⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.actual196_two_eleven_three_four_high_cut_fifth_profile
      (k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hHigh4
  rcases hDetails with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFifth, hW12, hPrior17⟩
  obtain ⟨e, he, _priorHigh5, hp4, hpLow5⟩ := hFifth
  let f := carry (columnSum p W) (W-5)
  have hf : f ≤ 1 :=
    carry_bounded (columnSum p W) W hpa.2.2.1 (W-5) (Nat.sub_le W 5)
  have hIndex : W-1-4 = W-5 := by omega
  have hBack : (1 : Nat) = (9+e+f) / 10 := by
    have hb := (folded_carry_transition (columnSum p W) W 4
      (by omega) hpa.2.2.2.1).2
    simpa only [hIndex, hHigh4, hp4, f] using hb
  have hEmission : columnSum d W 4 + 10*(e+1) = 2*(9+e)+f := by
    have hBalance := next_column_no_overflow (columnSum p W) W 4
      (by omega) hpa.2.2.2.1 hNG
    have hOut4 := hEdge 4 (by omega)
    simpa only [Nat.reduceAdd, hOut4, hIndex, hLow4, hpLow5, hHigh4,
      hp4, Nat.add_zero, f] using hBalance
  refine ⟨p, e, f, hp, hpa, hW12, by omega, hNG, hWidth, hEdge,
    hPrefix, hLow, hHigh, he, hf, hp4, hpLow5, rfl, ?_⟩
  have hBit : e = 0 ∨ e = 1 := by omega
  rcases hBit with hZero | hOne
  · exact Or.inl ⟨hZero, by omega, by omega⟩
  · exact Or.inr ⟨hOne, by omega⟩

#print axioms actual196_five_two_seven_nine_fifth_profile

end P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile
