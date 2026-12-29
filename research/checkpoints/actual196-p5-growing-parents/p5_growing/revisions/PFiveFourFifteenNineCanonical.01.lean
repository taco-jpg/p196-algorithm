import PFiveFourFifteenNineGrowing

/-! Canonical same-row transport for the growing P5415 classifier.
Actual growth is explicit. The separate assertion that sufficient orbit
age forces growth is not imported or assumed discharged. -/
namespace P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

theorem output_width_nine (p : Nat → Nat) (L z : Nat)
    (hp : Admissible L p) (hL : 5 ≤ L) (hz : z=13 ∨ z=14)
    (hWord : p 0=5 ∧ p 1=4 ∧ p 2=15 ∧ p 3=9 ∧ p 4=z) : 9 ≤ L := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  by_cases h5 : L=5
  · have hs := hp.2.2.2.1 0 (by omega)
    have he : p 0=p 4 := by simpa only [h5] using hs
    omega
  by_cases h6 : L=6
  · have hs := hp.2.2.2.1 1 (by omega)
    have he : p 1=p 4 := by simpa only [h6] using hs
    omega
  by_cases h7 : L=7
  · have hs := hp.2.2.2.1 2 (by omega)
    have he : p 2=p 4 := by simpa only [h7] using hs
    omega
  by_cases h8 : L=8
  · have hs := hp.2.2.2.1 3 (by omega)
    have he : p 3=p 4 := by simpa only [h8] using hs
    omega
  omega

theorem tail_thirteen_width_ten (p : Nat → Nat) (L : Nat)
    (hp : Admissible L p) (hL : 9 ≤ L) (h4 : p 4=13) : 10 ≤ L := by
  by_cases h9 : L=9
  · have hm := hp.2.2.2.2 4 (by omega) (by omega)
    rw [h4] at hm
    omega
  omega

/-- Retains the supplied canonical predecessor/current rows, their complete
column map, and the exact actual growing widths. -/
theorem canonical_supplied_growing_q_profile
    (n t : Nat) (ht : 1 ≤ t) (q p : Nat → Nat) (N L z : Nat)
    (hq : Canonical (orbit n (t-1)) q N) (hp : Canonical (orbit n t) p L)
    (hL : 5 ≤ L) (hz : z=13 ∨ z=14)
    (hGrow : carry (columnSum q N) N=1)
    (hWord : columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :
    9 ≤ L ∧ 8 ≤ N ∧ (z=13 → 10 ≤ L ∧ 9 ≤ N) ∧
    N+1=L ∧ nextWidth (columnSum q N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i) ∧
    GrowingProfile (columnSum q N) N z := by
  have hTime : t-1+1=t := by omega
  have hpStep : Canonical (step (orbit n (t-1))) p L := by
    change Canonical (orbit n (t-1+1)) p L
    rw [hTime]
    exact hp
  have hqa := NormalizationBridge.canonical_admissible (orbit n (t-1)) q N hq
  have hpa := NormalizationBridge.canonical_admissible (orbit n t) p L hp
  have hL9 := output_width_nine (columnSum p L) L z hpa hL hz hWord
  obtain ⟨d,hd,hRepresentation⟩ := representation_next (orbit n (t-1)) q
    (columnSum q N) N hq (fun _ _ => rfl)
  obtain ⟨hWidth,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) d p (nextWidth (columnSum q N) N) L hd hpStep
  have hMap : ∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i := by
    intro i hi
    have hiNext : i<nextWidth (columnSum q N) N := by rw [hWidth]; exact hi
    exact (hRepresentation i hiNext).symm.trans (hSame i hiNext)
  have hGrowthWidth : N+1=L := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth
  have hN8 : 8 ≤ N := by omega
  have hOut : nextColumns (columnSum q N) N 0=5 ∧ nextColumns (columnSum q N) N 1=4 ∧
      nextColumns (columnSum q N) N 2=15 ∧ nextColumns (columnSum q N) N 3=9 ∧
      nextColumns (columnSum q N) N 4=z := by
    simpa only [hMap 0 (by omega),hMap 1 (by omega),hMap 2 (by omega),
      hMap 3 (by omega),hMap 4 (by omega)] using hWord
  have hProfile := raw_growing_profile (columnSum q N) N z hqa (by omega) hz hGrow hOut
  refine ⟨hL9,hN8,?_,hGrowthWidth,hWidth,hMap,hProfile⟩
  intro hz13
  have h4 : columnSum p L 4=13 := hWord.2.2.2.2.trans hz13
  have hL10 := tail_thirteen_width_ten (columnSum p L) L hpa hL9 h4
  exact ⟨hL10,by omega⟩

#print axioms output_width_nine
#print axioms tail_thirteen_width_ten
#print axioms canonical_supplied_growing_q_profile
end P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
