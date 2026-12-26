import P196.PaperLowCenters.Quantitative
import P196.Agent104P620Witness.PalindromeBridge

/-!
The last growth preceding an actual nongrowth source lies at distance one
through four. This is an ordinary196 consumer of the already established
PaperLowCenters.five_step_overflow, not a new proof of that bound.

Every state in the retained window comes from one literal iterPairs history
starting at ordinary time t-4. Canonical uniqueness binds its final state
to the supplied canonical source at time t. Choosing the latest growth
does not replace any actual carry with an independent bit.
-/
namespace Direct196Nongrowth.LastGrowthWindow

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false

def stateAt (e : Nat → Nat) (K j : Nat) : Nat × (Nat → Nat) :=
  iterPairs (columnSum e K) K j

def clockAt (e : Nat → Nat) (K j : Nat) : Nat :=
  carry (stateAt e K j).2 (stateAt e K j).1

/-- One actual five-source window, with its complete canonical meaning.
Its transition at local time four is the supplied final source transition. -/
structure ActualWindow (t L : Nat) (d e : Nat → Nat) (K : Nat) : Prop where
  start : Canonical (orbit 196 (t - 4)) e K
  actual : ∀ j, j ≤ 4 → ∃ f,
    Canonical (orbit 196 (t - 4 + j)) f (stateAt e K j).1 ∧
    ∀ i, i < (stateAt e K j).1 →
      columnSum f (stateAt e K j).1 i = (stateAt e K j).2 i
  final_width : (stateAt e K 4).1 = L
  final_columns : ∀ i, i < L → (stateAt e K 4).2 i = columnSum d L i

/-- The selected local clock 4-k is an actual overflow. Every later clock
up to the supplied time t is zero; the distance k is one through four. -/
def RecentGrowth (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ (k : Nat) (e : Nat → Nat) (K : Nat),
    1 ≤ k ∧ k ≤ 4 ∧ ActualWindow t L d e K ∧
    clockAt e K (4 - k) = 1 ∧
    ∀ j, 4 - k < j → j ≤ 4 → clockAt e K j = 0

private theorem canonical_window (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ (e : Nat → Nat) (K : Nat), ActualWindow t L d e K := by
  obtain ⟨e, K, he, _, _⟩ := numeric196_width_bounds (t - 4)
  have hactual : ∀ j, j ≤ 4 → ∃ f,
      Canonical (orbit 196 (t - 4 + j)) f (stateAt e K j).1 ∧
      ∀ i, i < (stateAt e K j).1 →
        columnSum f (stateAt e K j).1 i = (stateAt e K j).2 i := by
    intro j hj
    obtain ⟨f, hf, hrep⟩ := iterPairs_representation
      (orbit 196 (t - 4)) e (columnSum e K) K j he (fun _ _ => rfl)
    rw [← LychrelCertificates.orbit_add] at hf
    exact ⟨f, hf, hrep⟩
  obtain ⟨f, hf, hrep⟩ := hactual 4 (Nat.le_refl 4)
  have htime : t - 4 + 4 = t := by omega
  rw [htime] at hf
  obtain ⟨hW, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hf hcan
  rw [hW] at hrep hdigits
  have hcols : ∀ i, i < L → (stateAt e K 4).2 i = columnSum d L i := by
    intro i hi
    rw [← hrep i hi]
    simp only [columnSum, reflected]
    rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]
  exact ⟨e, K, ⟨he, hactual, hW, hcols⟩⟩

/-- Select the latest one from an existing five-clock witness. This finite
selection uses only the supplied actual bit bounds and final zero. -/
private theorem latest_before_four (g : Nat → Nat)
    (hbit : ∀ j, j ≤ 4 → g j ≤ 1) (hfour : g 4 = 0)
    (hex : ∃ j, j < 5 ∧ g j = 1) :
    ∃ r, r < 4 ∧ g r = 1 ∧ ∀ j, r < j → j ≤ 4 → g j = 0 := by
  by_cases h3 : g 3 = 1
  · refine ⟨3, by decide, h3, ?_⟩
    intro j hr hj
    have he : j = 4 := by omega
    simpa only [he] using hfour
  have z3 : g 3 = 0 := by have := hbit 3 (by decide); omega
  by_cases h2 : g 2 = 1
  · refine ⟨2, by decide, h2, ?_⟩
    intro j hr hj
    have he : j = 3 ∨ j = 4 := by omega
    rcases he with rfl | rfl
    · exact z3
    · exact hfour
  have z2 : g 2 = 0 := by have := hbit 2 (by decide); omega
  by_cases h1 : g 1 = 1
  · refine ⟨1, by decide, h1, ?_⟩
    intro j hr hj
    have he : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases he with rfl | rfl | rfl
    · exact z2
    · exact z3
    · exact hfour
  have z1 : g 1 = 0 := by have := hbit 1 (by decide); omega
  have h0 : g 0 = 1 := by
    obtain ⟨j, hj, hgj⟩ := hex
    have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hgj
    · omega
    · omega
    · omega
    · omega
  refine ⟨0, by decide, h0, ?_⟩
  intro j hr hj
  have he : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · exact z1
  · exact z2
  · exact z3
  · exact hfour

/-- Every actual nongrowth transition from time four onward has a latest
growth one through four transitions earlier, in the same complete history.
In particular, this applies to the final nongrowth source of a first hit. -/
theorem recent_growth_of_final_nongrowth (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hzero : carry (columnSum d L) L = 0) : RecentGrowth t L d := by
  obtain ⟨e, K, hwindow⟩ := canonical_window t L d ht hcan
  have ha : Admissible K (columnSum e K) :=
    NormalizationBridge.canonical_admissible _ _ _ hwindow.start
  have hbit : ∀ j, j ≤ 4 → clockAt e K j ≤ 1 := by
    intro j hj
    have hjad := iterPairs_admissible (columnSum e K) K j ha
    exact carry_bounded _ _ hjad.2.2.1 _ (Nat.le_refl _)
  have hfour : clockAt e K 4 = 0 := by
    unfold clockAt
    rw [hwindow.final_width]
    exact (carry_congr_upto _ _ L hwindow.final_columns L
      (Nat.le_refl L)).trans hzero
  have hex : ∃ j, j < 5 ∧ clockAt e K j = 1 :=
    PaperLowCenters.five_step_overflow (columnSum e K) K ha
  obtain ⟨r, hr, hgr, hlater⟩ := latest_before_four (clockAt e K) hbit hfour hex
  have hindex : 4 - (4 - r) = r := by omega
  refine ⟨4 - r, e, K, by omega, by omega, hwindow, ?_, ?_⟩
  · simpa only [hindex] using hgr
  · simpa only [hindex] using hlater

/-- Ordinary-clock form of the same result. The last overflowing source
is at t-k. Every later canonical source through t has carry zero, regardless
of which canonical digit function is used to present that same integer. -/
theorem actual196_last_growth (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hzero : carry (columnSum d L) L = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ 4 ∧
      (∃ e W, Canonical (orbit 196 (t - k)) e W ∧
        carry (columnSum e W) W = 1) ∧
      ∀ s, t - k < s → s ≤ t → ∀ (e : Nat → Nat) (W : Nat),
        Canonical (orbit 196 s) e W → carry (columnSum e W) W = 0 := by
  obtain ⟨k, e, K, hk0, hk4, hw, hgrowth, hlater⟩ :=
    recent_growth_of_final_nongrowth t L d ht hcan hzero
  refine ⟨k, hk0, hk4, ?_, ?_⟩
  · obtain ⟨f, hf, hrep⟩ := hw.actual (4 - k) (by omega)
    have htime : t - 4 + (4 - k) = t - k := by omega
    rw [htime] at hf
    refine ⟨f, (stateAt e K (4 - k)).1, hf, ?_⟩
    exact (carry_congr_upto _ _ _ hrep _ (Nat.le_refl _)).trans hgrowth
  · intro s hslo hshi f W hf
    let j := s - (t - 4)
    have hj : j ≤ 4 := by dsimp [j]; omega
    have hjlo : 4 - k < j := by dsimp [j]; omega
    obtain ⟨a, ha, hrep⟩ := hw.actual j hj
    have htime : t - 4 + j = s := by dsimp [j]; omega
    rw [htime] at ha
    obtain ⟨hW, hdigits⟩ :=
      SevenColumnKernel.PalindromeBridge.canonical_unique ha hf
    have hz := hlater j hjlo hj
    unfold clockAt at hz
    rw [hW] at hrep hdigits hz
    have hcols : ∀ i, i < W → (stateAt e K j).2 i = columnSum f W i := by
      intro i hi
      rw [← hrep i hi]
      simp only [columnSum, reflected]
      rw [hdigits i hi, hdigits (W - 1 - i) (by omega)]
    exact (carry_congr_upto _ _ W hcols W (Nat.le_refl W)).symm.trans hz

#print axioms recent_growth_of_final_nongrowth
#print axioms actual196_last_growth

end Direct196Nongrowth.LastGrowthWindow
