import P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
Retains every SAME predecessor witness and all22 parent facts.
The sole additional premise is the target's actual reflected carry at L-4.
The stronger width and age bounds are derived conclusions.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem actual196_two_eleven_three_four_high_cut_incoming_profile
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
      9 ≤ L ∧ 11 ≤ k := by
  obtain ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqd, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh⟩ :=
    actual196_two_eleven_three_four_incoming_profile
      k d L hd hL h0 h1 h2 h3
  have hLow4 : carry (columnSum d L) 4 = 0 := by
    simp only [carry, h0, h1, h2, h3] <;> rfl
  have hL9 : 9 ≤ L := by
    by_cases hwide : 9 ≤ L
    · exact hwide
    · have hIndex : L-4 = 4 := by omega
      have hZeroAtHigh : carry (columnSum d L) (L-4) = 0 := by
        simpa only [hIndex] using hLow4
      omega
  obtain ⟨e, W, he, hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hW : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) d L hd)
  have hk11 : 11 ≤ k := by omega
  exact ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqd, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hL9, hk11⟩

#print axioms actual196_two_eleven_three_four_high_cut_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut
