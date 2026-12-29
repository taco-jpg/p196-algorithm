import PFiveFourFifteenNineCanonical

/-! Physical-width consequences of the checked growing P5415 profile. -/
namespace P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

private theorem profile_fringe (q : Nat → Nat) (N z : Nat)
    (h : GrowingProfile q N z) :
    q 0=14 ∧ q 2=5 ∧ (q 3=4 ∨ q 3=13) ∧ (q 4=9 ∨ q 4=18) ∧
    (z=14 → q 4=9 ∧ carry q 5=0 ∧ backCarry q N 5=1) := by
  rcases h with ⟨_,h0,_,h2,_,_,_,_,_,_,_,_,hCases⟩
  refine ⟨h0,h2,?_⟩
  rcases hCases with ⟨hz,hLow | hMid | hHigh⟩ | hFourteen
  · refine ⟨Or.inl hLow.1,Or.inl hLow.2.1,?_⟩
    intro hz14
    omega
  · refine ⟨Or.inl hMid.1,Or.inr hMid.2.1,?_⟩
    intro hz14
    omega
  · refine ⟨Or.inr hHigh.1,Or.inr hHigh.2.1,?_⟩
    intro hz14
    omega
  · rcases hFourteen with ⟨_,h3,h4,_,hc5,_,_,hb5⟩
    exact ⟨Or.inl h3,Or.inl h4,fun _ => ⟨h4,hc5,hb5⟩⟩

/-- At width10 the low and reflected fifth carries coincide, ruling out
the tail14 profile. Odd-center parity also excludes q4=9 at width9. -/
theorem profile_width_bounds (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hProfile : GrowingProfile q N z) :
    9 ≤ N ∧ (q 4=9 → 10 ≤ N) ∧ (z=14 → 11 ≤ N) := by
  obtain ⟨h0,h2,h3,h4,h14⟩ := profile_fringe q N z hProfile
  have hN9 : 9 ≤ N := by
    by_cases h5 : N=5
    · have hs := hq.2.2.2.1 0 (by omega)
      have he : q 0=q 4 := by simpa only [h5] using hs
      omega
    by_cases h6 : N=6
    · have hs := hq.2.2.2.1 2 (by omega)
      have he : q 2=q 3 := by simpa only [h6] using hs
      omega
    by_cases h7 : N=7
    · have hs := hq.2.2.2.1 2 (by omega)
      have he : q 2=q 4 := by simpa only [h7] using hs
      omega
    by_cases h8 : N=8
    · have hs := hq.2.2.2.1 3 (by omega)
      have he : q 3=q 4 := by simpa only [h8] using hs
      omega
    omega
  have hNine : q 4=9 → 10 ≤ N := by
    intro h4nine
    by_cases h9 : N=9
    · have hCenter := hq.2.2.2.2 4 (by omega) (by omega)
      rw [h4nine] at hCenter
      omega
    omega
  refine ⟨hN9,hNine,?_⟩
  intro hz14
  obtain ⟨h4nine,hc5,hb5⟩ := h14 hz14
  have hN10 := hNine h4nine
  by_cases h10 : N=10
  · have hSame : backCarry q N 5=carry q 5 := by
      rw [h10]
      rfl
    rw [hSame,hc5] at hb5
    omega
  omega

/-- Retain both supplied canonical rows, full normalized map, and profile. -/
theorem canonical_supplied_growing_width_bounds
    (n t : Nat) (ht : 1 ≤ t) (q p : Nat → Nat) (N L z : Nat)
    (hq : Canonical (orbit n (t-1)) q N) (hp : Canonical (orbit n t) p L)
    (hL : 5 ≤ L) (hz : z=13 ∨ z=14)
    (hGrow : carry (columnSum q N) N=1)
    (hWord : columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :
    10 ≤ L ∧ 9 ≤ N ∧ (z=14 → 12 ≤ L ∧ 11 ≤ N) ∧
    (columnSum q N 4=9 → 11 ≤ L ∧ 10 ≤ N) ∧
    N+1=L ∧ nextWidth (columnSum q N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i) ∧
    GrowingProfile (columnSum q N) N z := by
  obtain ⟨_,hN8,_,hGrowthWidth,hNextWidth,hMap,hProfile⟩ :=
    canonical_supplied_growing_q_profile n t ht q p N L z hq hp hL hz hGrow hWord
  have hqa := NormalizationBridge.canonical_admissible (orbit n (t-1)) q N hq
  obtain ⟨hN9,hNine,hFourteen⟩ :=
    profile_width_bounds (columnSum q N) N z hqa (by omega) hProfile
  refine ⟨by omega,hN9,?_,?_,hGrowthWidth,hNextWidth,hMap,hProfile⟩
  · intro hz14
    have hN11 := hFourteen hz14
    exact ⟨by omega,hN11⟩
  · intro h4nine
    have hN10 := hNine h4nine
    exact ⟨by omega,hN10⟩

#print axioms profile_width_bounds
#print axioms canonical_supplied_growing_width_bounds
end P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
