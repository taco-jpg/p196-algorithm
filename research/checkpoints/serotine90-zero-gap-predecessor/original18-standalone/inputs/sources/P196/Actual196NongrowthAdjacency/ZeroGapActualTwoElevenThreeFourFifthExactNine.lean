import P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile
import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut

/-!
SOURCE_ONLY_NATIVE_PENDING.
Retains all seven actual predecessor witnesses and all35 existing facts.
Finite physical carry propagation forces the actual high q cut to0,
hence the supplied target's fifth paired coefficient is exactly9.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_two_eleven_three_four_high_cut_fifth_exact_nine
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
      12 ≤ L ∧ 17 ≤ k ∧
      carry (columnSum q L) (L-5) = 0 ∧
      columnSum d L 4 = 9 ∧ carry (columnSum d L) 5 = 0 := by
  obtain ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqd, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hL9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthTarget, hL12, hk17⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.actual196_two_eleven_three_four_high_cut_fifth_profile
      k d L hd hL h0 h1 h2 h3 hHigh
  have hClockCopy := hclock
  rcases hClockCopy with ⟨_, _, _, hvG, _, _⟩
  have hOutputHighZero : carry (columnSum q L) (L-5) = 0 :=
    P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut
      (columnSum v V) (columnSum q L) V L hvAdm hqAdm hvG hVQ
      hvq (by omega) hv4 hvLow5 hvHigh5
  have hFifthOriginal := hFifthTarget
  obtain ⟨e, _he, hqCut, hTargetColumn, hTargetCarry⟩ := hFifthTarget
  have heZero : e = 0 := by omega
  have hTargetNine : columnSum d L 4 = 9 := by omega
  have hTargetLowZero : carry (columnSum d L) 5 = 0 :=
    hTargetCarry.trans heZero
  exact ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqd, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hL9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthOriginal, hL12, hk17,
    hOutputHighZero, hTargetNine, hTargetLowZero⟩

#print axioms actual196_two_eleven_three_four_high_cut_fifth_exact_nine

end P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine
