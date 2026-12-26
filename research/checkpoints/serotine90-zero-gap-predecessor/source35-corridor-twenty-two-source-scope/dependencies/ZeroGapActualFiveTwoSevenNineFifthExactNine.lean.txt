import P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile
import P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine

/-!
SOURCE_ONLY_NATIVE_PENDING.
Preserves the complete supplied actual5279 caller and its actual predecessor.
The exact-nine refinement of that same21134 predecessor forces e0/f1
and target paired coefficient4 exactly9.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_five_two_seven_nine_fifth_exact_nine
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
       (e = 1 ∧ columnSum d W 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd,
    hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile
      k d W hd hW h0 h1 h2 h3
  obtain ⟨hp0, hpHead1⟩ := List.cons.inj hpHead
  obtain ⟨hp1, hpHead2⟩ := List.cons.inj hpHead1
  obtain ⟨hp2, hpHead3⟩ := List.cons.inj hpHead2
  have hp3 : columnSum p W 3 = 4 := (List.cons.inj hpHead3).1
  have hpHigh4 : carry (columnSum p W) (W-4) = 1 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hpHigh).2).2).2).2).1
  obtain ⟨_q, _v, _V, _a, _b, _c, _h, _hW8, _hk9,
    _hqcan, _hvcan, _hqAdm, _hvAdm, _hVQ, _hQL, _hvQ,
    _hqd, _hvq, _hclock, _hqHead, _hqLow, _hqHigh,
    _ha, _hb, _hc, _hh, _hvHead, _hvLow, _hvHigh, _hW9, _hk11,
    _hq4, _hv3, _hv4, _hvLow4, _hvLow5, _hvHigh4, _hvHigh5,
    _hqLow5, _hFifthOriginal, _hW12, _hk17,
    _hOutputHighZero, _hpExactNine, hpLow5Zero⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine
      (k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hpHigh4
  have heZero : e = 0 := by omega
  have hOldCasesOriginal := hOldCases
  have hFinal : f = 1 ∧ columnSum d W 4 = 9 := by
    rcases hOldCases with hNine | hOther
    · exact ⟨hNine.2.1, hNine.2.2⟩
    · have hBad := hOther.1
      omega
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd,
    hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCasesOriginal,
    heZero, hFinal.1, hFinal.2⟩

#print axioms actual196_five_two_seven_nine_fifth_exact_nine

end P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine
