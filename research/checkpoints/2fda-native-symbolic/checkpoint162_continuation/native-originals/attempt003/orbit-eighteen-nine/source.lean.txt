import P196.Actual196OneGrowthFirstHitNineNinePredecessors

/-!
Further SAME-row ancestry for the surviving actual [18,9,9] family.
This candidate does not import NineZeroExclusion: its compiled raw object is
unavailable after the runtime loss. No lost object is rebuilt or re-encoded.

The canonical predecessor adapter is copied exactly from the current
NineNinePredecessors source. The head-one/high-second obstruction is a compact
carry-equation interface to the already checked ReturnSlice01 mathematical
bound; that reused fact receives zero new mathematical credit.
The new restrictions preserve all genuine predecessors, complete column maps,
original branch bits and both remaining incoming modes.
SOURCE ONLY: this candidate has never been invoked by Lean.
-/
namespace Actual196OneGrowthFirstHitEighteenNineAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage Actual196OneGrowthFirstHitGrowingZero
open Actual196OneGrowthFirstHitGrowingNineProfiles
open Actual196OneGrowthFirstHitGrowingWindows
open Actual196OneGrowthFirstHitNineEighteen
open Actual196OneGrowthFirstHitEighteenNongrowing
open Actual196OneGrowthFirstHitNineNinePredecessors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Exact private declaration from source951b6f91; zero new mathematical credit. -/
private theorem previous_columns (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨e,K,hprev⟩ := canonical_exists (orbit 196 (t - 1))
    (orbit_positive 196 (by decide) (t - 1))
  obtain ⟨f,hnext,hrep⟩ := representation_next (orbit 196 (t - 1)) e
    (columnSum e K) K hprev (fun _ _ => rfl)
  change Canonical (orbit 196 ((t - 1) + 1)) f (nextWidth (columnSum e K) K) at hnext
  rw [show t - 1 + 1 = t by omega] at hnext
  obtain ⟨hW,hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hnext hcan
  rw [hW] at hrep hdigits
  refine ⟨e,K,hprev,hW,?_⟩
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem growing_small_head (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hv : 1 ≤ v) (hv9 : v ≤ 9)
    (hg : carry q K = 1) (h0 : nextColumns q K 0 = v) :
    q 0 = v + 9 ∧ carry q 1 = 1 := by
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have ht0 := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  have he0 := next_column_overflow_outer q K ha.1 hg
  have hc1calc : carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  simp only [Nat.sub_zero,hg,h0] at ht0 he0
  omega

private theorem high_head_nongrowing (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : 10 < nextColumns q K 0) :
    carry q K = 0 := by
  by_cases hn : carry q K = 0
  · exact hn
  · have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : carry q K = 1 := by omega
    have hb0 := ha.2.2.1 0 ha.1
    have hc1calc : carry q 1 = q 0 / 10 := by
      change (q 0 + 0) / 10 = q 0 / 10
      rw [Nat.add_zero]
    have he0 := next_column_overflow_outer q K ha.1 hg
    omega

/-- Reused mathematical bound from checked ReturnSlice01.actual_one_large_impossible.
The proof below exposes only the core carry interface; it adds no new exclusion. -/
private theorem actual_one_high_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 1) (h1 : 11 ≤ columnSum d L 1) : False := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 2 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 := (hcols 0 (by omega)).trans h0
  have he1 := hcols 1 (by omega)
  change nextColumns q K 0 = 1 at he0
  change nextColumns q K 1 = columnSum d L 1 at he1
  have hb0 := ha.2.2.1 0 ha.1
  have hp0 := ha.2.1
  have hr0b := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  by_cases hn : carry q K = 0
  · have hc0 : carry q 0 = 0 := rfl
    have ht0 := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
    have hem := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
    simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,he0] at ht0 hem
    omega
  · have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : carry q K = 1 := by omega
    obtain ⟨hq0,hc1⟩ := growing_small_head q K 1 ha (by decide) (by decide) hg he0
    have hb1 := ha.2.2.1 1 (by omega)
    have hc2calc : carry q 2 = (q 1 + carry q 1) / 10 := rfl
    have hc2b := carry_bounded q K ha.2.2.1 2 (by omega)
    rw [hc1] at hc2calc
    have hem := next_column_overflow_interior q K 1 (by decide) (by omega) ha.2.2.2.1 hg
    rw [show K - 1 + 1 = K by omega,show 1 - 1 = 0 by decide,
      show (1 : Nat) + 1 = 2 by decide,hg,hq0,hc1,he1] at hem
    have hc201 : carry q 2 = 0 ∨ carry q 2 = 1 := by omega
    rcases hc201 with hc20 | hc21 <;> omega

/-- Compact whole-word interface to the attributed growing balance/bound lemmas.
The scalar balance is reused from sourceb074a509, with actual carry positions. -/
private theorem growing_second_balance
    (q : Nat → Nat) (K A B : Nat) (ha : Admissible K q)
    (hK : 3 ≤ K) (hA : 1 ≤ A) (hA9 : A ≤ 9)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hg : carry q K = 1)
    (h0 : nextColumns q K 0 = A) (h1 : nextColumns q K 1 = A+B) :
    q 1 = B + 9 * carry q 2 ∧ carry q (K-1) = carry q 2 ∧
      B ≤ nextColumns q K 2 + 1 := by
  obtain ⟨hq0,hc1⟩ := growing_small_head q K A ha hA hA9 hg h0
  have hb1 := ha.2.2.1 1 (by omega)
  have hb2 := ha.2.2.1 2 (by omega)
  have hc2b := carry_bounded q K ha.2.2.1 2 (by omega)
  have hc3b := carry_bounded q K ha.2.2.1 3 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hc2calc : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  rw [hc1] at hc2calc
  have ht1 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [show K-1-1 = K-2 by omega] at ht1
  have he1 := next_column_overflow_interior q K 1 (by decide) (by omega) ha.2.2.2.1 hg
  rw [show K-1+1 = K by omega,show 1-1 = 0 by decide,
    show (1 : Nat)+1 = 2 by decide,hg,hq0,hc1,h1] at he1
  have hs : q 1 = B + 9 * carry q 2 ∧ carry q (K-1) = carry q 2 := by omega
  have hc3calc : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have he2 := next_column_overflow_interior q K 2 (by decide) (by omega) ha.2.2.2.1 hg
  rw [show K-2+1 = K-1 by omega,show 2-1 = 1 by decide,
    show (2 : Nat)+1 = 3 by decide,hs.1,hs.2] at he2
  exact ⟨hs.1,hs.2,by omega⟩

private theorem nongrowing_three_seven_source
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 2 ≤ K)
    (hn : carry q K = 0)
    (h0 : nextColumns q K 0 = 3) (h1 : nextColumns q K 1 = 7) :
    q 0 = 1 ∧ q 1 = 13 := by
  have hc0 : carry q 0 = 0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0 = 1 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K-1) = 1 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1-1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K-1-1 = K-2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat)+1 = 2 by decide] at ht1 he1
  exact ⟨hq0,by omega⟩

theorem actual_three_seven_small_impossible
    (t L v : Nat) (d : Nat → Nat) (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hv : v < 3) (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 3) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = v) : False := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 3 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 : nextColumns q K 0 = 3 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1 = 7 := (hcols 1 (by omega)).trans h1
  have he2 : nextColumns q K 2 = v := (hcols 2 (by omega)).trans h2
  by_cases hn : carry q K = 0
  · obtain ⟨hq0,hq1⟩ := nongrowing_three_seven_source q K ha (by omega) hn he0 he1
    exact actual_one_high_impossible (t-1) K e (by omega) hK he hq0
      (by change 11 ≤ q 1; omega)
  · have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : carry q K = 1 := by omega
    have hb := (growing_second_balance q K 3 4 ha hK (by decide) (by decide)
      (by decide) (by decide) hg he0 he1).2.2
    omega

private theorem nongrowing_six_fourteen_small_source
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hn : carry q K = 0) (hv : v < 6)
    (h0 : nextColumns q K 0 = 6) (h1 : nextColumns q K 1 = 14)
    (h2 : nextColumns q K 2 = v) :
    q 0 = 3 ∧ q 1 = 7 ∧ q 2 < 3 := by
  have hc0 : carry q 0 = 0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0 = 3 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K-1) = 0 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1-1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K-1-1 = K-2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat)+1 = 2 by decide] at ht1 he1
  have hq1 : q 1 = 7 := by omega
  have hc2 : carry q 2 = 0 := by omega
  have hr1 : carry q (K-2) = 0 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-1-2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K-1-2 = K-3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  exact ⟨hq0,hq1,by omega⟩

theorem actual_six_fourteen_small_impossible
    (t L v : Nat) (d : Nat → Nat) (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hv : v < 6) (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 6) (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = v) : False := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 3 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 : nextColumns q K 0 = 6 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1 = 14 := (hcols 1 (by omega)).trans h1
  have he2 : nextColumns q K 2 = v := (hcols 2 (by omega)).trans h2
  by_cases hn : carry q K = 0
  · obtain ⟨hq0,hq1,hq2⟩ := nongrowing_six_fourteen_small_source q K v ha hK hn hv he0 he1 he2
    have hKL : K = L := by simpa [nextWidth,hn] using (show nextWidth q K = L from hw)
    exact actual_three_seven_small_impossible (t-1) K (q 2) e
      (by omega) (by omega) hq2 he hq0 hq1 rfl
  · have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : carry q K = 1 := by omega
    have hb := (growing_second_balance q K 6 8 ha hK (by decide) (by decide)
      (by decide) (by decide) hg he0 he1).2.2
    omega

private theorem thirteen_eight_bit_source
    (q : Nat → Nat) (K r : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hr : r < 2)
    (h0 : nextColumns q K 0 = 13) (h1 : nextColumns q K 1 = 8)
    (h2 : nextColumns q K 2 = 1+9*r) :
    carry q K = 0 ∧ q 0 = 6 ∧ q 1 = 14 ∧ q 2 = 4*r := by
  have hn : carry q K = 0 := high_head_nongrowing q K ha (by rw [h0]; decide)
  have hc0 : carry q 0 = 0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0 = 6 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K-1) = 1 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1-1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K-1-1 = K-2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat)+1 = 2 by decide] at ht1 he1
  have hq1 : q 1 = 14 := by omega
  have hc2 : carry q 2 = 1 := by omega
  have hr1 : carry q (K-2) = 0 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-1-2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K-1-2 = K-3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  have hr01 : r = 0 ∨ r = 1 := by omega
  rcases hr01 with hr0 | hr1
  · exact ⟨hn,hq0,hq1,by omega⟩
  · exact ⟨hn,hq0,hq1,by omega⟩

theorem actual_thirteen_eight_bit_impossible
    (t L r : Nat) (d : Nat → Nat) (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hr : r < 2) (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 13) (h1 : columnSum d L 1 = 8)
    (h2 : columnSum d L 2 = 1+9*r) : False := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 3 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 : nextColumns q K 0 = 13 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1 = 8 := (hcols 1 (by omega)).trans h1
  have he2 : nextColumns q K 2 = 1+9*r := (hcols 2 (by omega)).trans h2
  obtain ⟨hn,hq0,hq1,hq2⟩ := thirteen_eight_bit_source q K r ha hK hr he0 he1 he2
  have hKL : K = L := by simpa [nextWidth,hn] using (show nextWidth q K = L from hw)
  exact actual_six_fourteen_small_impossible (t-1) K (4*r) e
    (by omega) (by omega) (by omega) he hq0 hq1 hq2

private theorem growing_four_twelve_source
    (q : Nat → Nat) (K w : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hw : w = 4 ∨ w = 6 ∨ w = 9) (hg : carry q K = 1)
    (h0 : nextColumns q K 0 = 4) (h1 : nextColumns q K 1 = 12)
    (h2 : nextColumns q K 2 = w) :
    w = 9 ∧ q 0 = 13 ∧ carry q 1 = 1 ∧
      q 1 = 8 + 9 * carry q 2 ∧ carry q (K-1) = carry q 2 ∧
      ∃ r, r < 2 ∧ q 2 = 1+9*r ∧ carry q 3 = r ∧ carry q (K-2) = r := by
  obtain ⟨hq0,hc1⟩ := growing_small_head q K 4 ha (by decide) (by decide) hg h0
  have hh1 : nextColumns q K 1 = 4+8 := by simpa using h1
  obtain ⟨hq1,hr1,hbound⟩ := growing_second_balance q K 4 8 ha hK
    (by decide) (by decide) (by decide) (by decide) hg h0 hh1
  have hw9 : w = 9 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hc2b := carry_bounded q K ha.2.2.1 2 (by omega)
  have hc3b := carry_bounded q K ha.2.2.1 3 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hr3b := carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hc3calc : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have ht2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [show K-1-2 = K-3 by omega] at ht2
  have he2 := next_column_overflow_interior q K 2 (by decide) (by omega) ha.2.2.2.1 hg
  rw [show K-2+1 = K-1 by omega,show 2-1 = 1 by decide,
    show (2 : Nat)+1 = 3 by decide,hq1,hr1,h2,hw9] at he2
  have hq2 : q 2 = 1+9*carry q 3 := by omega
  have hr2 : carry q (K-2) = carry q 3 := by omega
  exact ⟨hw9,hq0,hc1,hq1,hr1,carry q 3,by omega,hq2,rfl,hr2⟩

private theorem nongrowing_four_twelve_source
    (q : Nat → Nat) (K w : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hw : w = 4 ∨ w = 6 ∨ w = 9) (hn : carry q K = 0)
    (h0 : nextColumns q K 0 = 4) (h1 : nextColumns q K 1 = 12)
    (h2 : nextColumns q K 2 = w) :
    q 0 = 2 ∧ q 1 = 6 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q (K-1) = 0 ∧ carry q (K-2) = 0 ∧
      ((w=4 ∧ q 2=2 ∧ carry q (K-3)=0) ∨
       (w=6 ∧ q 2=3 ∧ carry q (K-3)=0) ∨
       (w=9 ∧ q 2=4 ∧ carry q (K-3)=1)) := by
  have hc0 : carry q 0 = 0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0 = 2 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K-1) = 0 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1-1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K-1-1 = K-2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat)+1 = 2 by decide] at ht1 he1
  have hq1 : q 1 = 6 := by omega
  have hc2 : carry q 2 = 0 := by omega
  have hr1 : carry q (K-2) = 0 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-1-2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K-1-2 = K-3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  have hc3calc : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  rw [hc2] at hc3calc
  have hc3 : carry q 3 = 0 := by
    rcases hw with hfour | hsix | hnine <;> omega
  refine ⟨hq0,hq1,hc1,hc2,hc3,hr0,hr1,?_⟩
  rcases hw with hfour | hsix | hnine
  · exact Or.inl ⟨hfour,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨hsix,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨hnine,by omega,by omega⟩)

structure FourTwelveEarlier (t L K w : Nat) (d e : Nat → Nat) : Prop where
  current : Canonical (orbit 196 t) d L
  earlier : Canonical (orbit 196 (t-1)) e K
  width_lower : 4 ≤ K
  third_cases : w=4 ∨ w=6 ∨ w=9
  target_head : columnSum d L 0=4
  target_second : columnSum d L 1=12
  target_third : columnSum d L 2=w
  next_width : nextWidth (columnSum e K) K=L
  columns : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i
  modes :
    (carry (columnSum e K) K=0 ∧ K=L ∧
      columnSum e K 0=2 ∧ columnSum e K 1=6 ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) 2=0 ∧
      carry (columnSum e K) 3=0 ∧
      carry (columnSum e K) (K-1)=0 ∧ carry (columnSum e K) (K-2)=0 ∧
      ((w=4 ∧ columnSum e K 2=2 ∧ carry (columnSum e K) (K-3)=0) ∨
       (w=6 ∧ columnSum e K 2=3 ∧ carry (columnSum e K) (K-3)=0) ∨
       (w=9 ∧ columnSum e K 2=4 ∧ carry (columnSum e K) (K-3)=1))) ∨
    (carry (columnSum e K) K=1 ∧ K+1=L ∧ w=9 ∧
      columnSum e K 0=13 ∧ columnSum e K 1=17 ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) 2=1 ∧
      carry (columnSum e K) (K-1)=1 ∧
      ∃ r, r<2 ∧ columnSum e K 2=1+9*r ∧
        carry (columnSum e K) 3=r ∧ carry (columnSum e K) (K-2)=r)

theorem actual_four_twelve_incoming_history
    (t L w : Nat) (d : Nat → Nat) (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hwcases : w=4 ∨ w=6 ∨ w=9)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0=4) (h1 : columnSum d L 1=12)
    (h2 : columnSum d L 2=w) :
    ∃ e K, FourTwelveEarlier t L K w d e := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 3 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 : nextColumns q K 0=4 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1=12 := (hcols 1 (by omega)).trans h1
  have he2 : nextColumns q K 2=w := (hcols 2 (by omega)).trans h2
  by_cases hn : carry q K=0
  · have hKL : K=L := by simpa [nextWidth,hn] using (show nextWidth q K = L from hw)
    obtain ⟨hq0,hq1,hc1,hc2,hc3,hr1,hr2,htail⟩ :=
      nongrowing_four_twelve_source q K w ha hK hwcases hn he0 he1 he2
    exact ⟨e,K,hd,he,by omega,hwcases,h0,h1,h2,hw,hcols,
      Or.inl ⟨hn,hKL,hq0,hq1,hc1,hc2,hc3,hr1,hr2,htail⟩⟩
  · have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,hn] using (show nextWidth q K = L from hw)
    obtain ⟨hw9,hq0,hc1,hq1,hr1,r,hr,hq2,hc3,hr2⟩ :=
      growing_four_twelve_source q K w ha hK hwcases hg he0 he1 he2
    have hK4 : 4 ≤ K := by
      by_cases hthree : K=3
      · have hsym := ha.2.2.2.1 0 ha.1
        rw [hthree] at hsym
        change q 0=q 2 at hsym
        omega
      · omega
    have hc2b := carry_bounded q K ha.2.2.1 2 (by omega)
    have hc2 : carry q 2=1 := by
      by_cases hz : carry q 2=0
      · have hq18 : q 1=8 := by omega
        exact False.elim (actual_thirteen_eight_bit_impossible
          (t-1) K r e (by omega) hK4 hr he hq0 hq18 hq2)
      · omega
    have hq17 : q 1=17 := by omega
    have hr11 : carry q (K-1)=1 := by omega
    exact ⟨e,K,hd,he,hK4,hwcases,h0,h1,h2,hw,hcols,
      Or.inr ⟨hg,hKL,hw9,hq0,hq17,hc1,hc2,hr11,r,hr,hq2,hc3,hr2⟩⟩

private theorem growing_head_second_lower
    (q : Nat → Nat) (K A : Nat) (ha : Admissible K q) (hK : 2 ≤ K)
    (hA : 1 ≤ A) (hA9 : A ≤ 9) (hg : carry q K=1)
    (h0 : nextColumns q K 0=A) :
    A ≤ nextColumns q K 1+1 := by
  obtain ⟨hq0,hc1⟩ := growing_small_head q K A ha hA hA9 hg h0
  have hb1 := ha.2.2.1 1 (by omega)
  have hc2b := carry_bounded q K ha.2.2.1 2 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hc2calc : carry q 2=(q 1+carry q 1)/10 := rfl
  rw [hc1] at hc2calc
  have hem := next_column_overflow_interior q K 1 (by decide) (by omega) ha.2.2.2.1 hg
  rw [show K-1+1=K by omega,show 1-1=0 by decide,
    show (1 : Nat)+1=2 by decide,hg,hq0,hc1] at hem
  omega

private theorem eighteen_nine_source
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (h0 : nextColumns q K 0=18) (h1 : nextColumns q K 1=9)
    (h2 : nextColumns q K 2=9) :
    carry q K=0 ∧ q 0=9 ∧ q 1=4 ∧ carry q 1=0 ∧ carry q 2=0 ∧
      carry q (K-1)=0 ∧ carry q (K-2)=1 ∧ carry q (K-3)=1 ∧
      ∃ v, v<2 ∧ q 2=9+5*v ∧ carry q 3=v := by
  have hn : carry q K=0 := high_head_nongrowing q K ha (by rw [h0]; decide)
  have hc0 : carry q 0=0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0=9 := by omega
  have hc1 : carry q 1=0 := by omega
  have hr0 : carry q (K-1)=0 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1-1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K-1-1=K-2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat)+1=2 by decide] at ht1 he1
  have hq1 : q 1=4 := by omega
  have hc2 : carry q 2=0 := by omega
  have hr1 : carry q (K-2)=1 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-1-2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K-1-2=K-3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  have hc3calc : carry q 3=(q 2+carry q 2)/10 := rfl
  rw [hc2] at hc3calc
  have hc3b := carry_bounded q K ha.2.2.1 3 (by omega)
  have hr2 : carry q (K-3)=1 := by omega
  have hq2 : q 2=9+5*carry q 3 := by omega
  exact ⟨hn,hq0,hq1,hc1,hc2,hr0,hr1,hr2,carry q 3,by omega,hq2,rfl⟩

structure EighteenNineEarlier (t L K v : Nat) (d e : Nat → Nat) : Prop where
  current : Canonical (orbit 196 t) d L
  earlier : Canonical (orbit 196 (t-1)) e K
  bit : v<2
  target_head : columnSum d L 0=18
  target_second : columnSum d L 1=9
  target_third : columnSum d L 2=9
  next_width : nextWidth (columnSum e K) K=L
  columns : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i
  nongrowing : carry (columnSum e K) K=0
  width : K=L
  source_head : columnSum e K 0=9
  source_second : columnSum e K 1=4
  source_third : columnSum e K 2=9+5*v
  low_one : carry (columnSum e K) 1=0
  low_two : carry (columnSum e K) 2=0
  low_three : carry (columnSum e K) 3=v
  reverse_one : carry (columnSum e K) (K-1)=0
  reverse_two : carry (columnSum e K) (K-2)=1
  reverse_three : carry (columnSum e K) (K-3)=1

private theorem actual_eighteen_nine_earlier
    (t L : Nat) (d : Nat → Nat) (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0=18) (h1 : columnSum d L 1=9)
    (h2 : columnSum d L 2=9) :
    ∃ e K v, EighteenNineEarlier t L K v d e := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 3≤K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 : nextColumns q K 0=18 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1=9 := (hcols 1 (by omega)).trans h1
  have he2 : nextColumns q K 2=9 := (hcols 2 (by omega)).trans h2
  obtain ⟨hn,hq0,hq1,hc1,hc2,hr1,hr2,hr3,v,hv,hq2,hc3⟩ :=
    eighteen_nine_source q K ha hK he0 he1 he2
  have hKL : K=L := by simpa [nextWidth,hn] using (show nextWidth q K = L from hw)
  exact ⟨e,K,v,hd,he,hv,h0,h1,h2,hw,hcols,hn,hKL,hq0,hq1,hq2,hc1,hc2,hc3,hr1,hr2,hr3⟩

private theorem nongrowing_nine_four_source
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (hK : 3≤K)
    (hv : v<2) (hn : carry q K=0)
    (h0 : nextColumns q K 0=9) (h1 : nextColumns q K 1=4)
    (h2 : nextColumns q K 2=9+5*v) :
    q 0=4 ∧ q 1=12 ∧ carry q 1=0 ∧ carry q 2=1 ∧
      carry q (K-1)=1 ∧ carry q (K-2)=0 ∧ carry q (K-3)=v ∧
      ((v=0 ∧ ((q 2=4 ∧ carry q 3=0) ∨ (q 2=9 ∧ carry q 3=1))) ∨
       (v=1 ∧ q 2=6 ∧ carry q 3=0)) := by
  have hc0 : carry q 0=0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0=4 := by omega
  have hc1 : carry q 1=0 := by omega
  have hr0 : carry q (K-1)=1 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K-1-1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K-1-1=K-2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat)+1=2 by decide] at ht1 he1
  have hq1 : q 1=12 := by omega
  have hc2 : carry q 2=1 := by omega
  have hr1 : carry q (K-2)=0 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K-1-2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K-1-2=K-3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  have hc3calc : carry q 3=(q 2+carry q 2)/10 := rfl
  rw [hc2] at hc3calc
  have hv01 : v=0 ∨ v=1 := by omega
  have hr2 : carry q (K-3)=v := by
    rcases hv01 with hzero | hone <;> omega
  refine ⟨hq0,hq1,hc1,hc2,hr0,hr1,hr2,?_⟩
  rcases hv01 with hzero | hone
  · left
    refine ⟨hzero,?_⟩
    by_cases hq4 : q 2=4
    · exact Or.inl ⟨hq4,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  · exact Or.inr ⟨hone,by omega,by omega⟩

structure NineFourEarlier (t L K v : Nat) (d e : Nat → Nat) : Prop where
  current : Canonical (orbit 196 t) d L
  earlier : Canonical (orbit 196 (t-1)) e K
  bit : v<2
  target_head : columnSum d L 0=9
  target_second : columnSum d L 1=4
  target_third : columnSum d L 2=9+5*v
  next_width : nextWidth (columnSum e K) K=L
  columns : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i
  nongrowing : carry (columnSum e K) K=0
  width : K=L
  source_head : columnSum e K 0=4
  source_second : columnSum e K 1=12
  low_one : carry (columnSum e K) 1=0
  low_two : carry (columnSum e K) 2=1
  reverse_one : carry (columnSum e K) (K-1)=1
  reverse_two : carry (columnSum e K) (K-2)=0
  reverse_three : carry (columnSum e K) (K-3)=v
  correlated_third :
    (v=0 ∧ ((columnSum e K 2=4 ∧ carry (columnSum e K) 3=0) ∨
            (columnSum e K 2=9 ∧ carry (columnSum e K) 3=1))) ∨
    (v=1 ∧ columnSum e K 2=6 ∧ carry (columnSum e K) 3=0)

private theorem actual_nine_four_earlier
    (t L v : Nat) (d : Nat → Nat) (ht : 0<t) (hL : 4≤L)
    (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0=9) (h1 : columnSum d L 1=4)
    (h2 : columnSum d L 2=9+5*v) :
    ∃ e K, NineFourEarlier t L K v d e := by
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 3≤K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have he0 : nextColumns q K 0=9 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1=4 := (hcols 1 (by omega)).trans h1
  have he2 : nextColumns q K 2=9+5*v := (hcols 2 (by omega)).trans h2
  have hn : carry q K=0 := by
    by_cases hz : carry q K=0
    · exact hz
    · have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hg : carry q K=1 := by omega
      have hbound := growing_head_second_lower q K 9 ha (by omega)
        (by decide) (by decide) hg he0
      omega
  have hKL : K=L := by simpa [nextWidth,hn] using (show nextWidth q K = L from hw)
  obtain ⟨hq0,hq1,hc1,hc2,hr1,hr2,hr3,hcase⟩ :=
    nongrowing_nine_four_source q K v ha hK hv hn he0 he1 he2
  exact ⟨e,K,hd,he,hv,h0,h1,h2,hw,hcols,hn,hKL,hq0,hq1,hc1,hc2,hr1,hr2,hr3,hcase⟩

def EighteenNineCompleteHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K v, EighteenNineEarlier t L K v d e ∧
    ∃ f J, NineFourEarlier (t-1) K J v e f ∧
      ∃ w, columnSum f J 2=w ∧
        ∃ a N, FourTwelveEarlier (t-1-1) J N w f a

theorem actual_eighteen_nine_complete_history
    (t L : Nat) (d : Nat → Nat) (ht : 7≤t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0=18) (h1 : columnSum d L 1=9)
    (h2 : columnSum d L 2=9) :
    EighteenNineCompleteHistory t L d := by
  obtain ⟨e,K,v,he⟩ := actual_eighteen_nine_earlier t L d (by omega) hL hd h0 h1 h2
  have hKeq := he.width
  obtain ⟨f,J,hf⟩ := actual_nine_four_earlier (t-1) K v e
    (by omega) (by omega) he.bit he.earlier he.source_head he.source_second he.source_third
  have hJeq := hf.width
  have hw : columnSum f J 2=4 ∨ columnSum f J 2=6 ∨ columnSum f J 2=9 := by
    rcases hf.correlated_third with ⟨_hv,hs⟩ | ⟨_hv,hq,_hc⟩
    · rcases hs with ⟨hq,_hc⟩ | ⟨hq,_hc⟩ <;> omega
    · omega
  obtain ⟨a,N,ha⟩ := actual_four_twelve_incoming_history (t-1-1) J
    (columnSum f J 2) f (by omega) (by omega) hw hf.earlier
    hf.source_head hf.source_second rfl
  exact ⟨e,K,v,he,f,J,hf,columnSum f J 2,rfl,a,N,ha⟩

structure IncomingWithEighteenNineHistory
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingWithNineNinePredecessors t W L K g d p
  extended_ancestry : GrowingEarlier W K p g → columnSum p K 1=18 →
    ∃ e J, EighteenEarlier (t-2) K J p e ∧
      ∃ f I, NineNineEarlier (t-2-1) J I e f ∧
        ∃ b, b<2 ∧ columnSum f I 2=5*b ∧
          carry (columnSum f I) (I-3)=1-b ∧
          ∃ a N, NineNineIncoming (t-2-1-1) I N b f a ∧
            (b=0 → carry (columnSum a N) N=1 → columnSum a N 1=9 →
              EighteenNineCompleteHistory (t-2-1-1-1) N a)

theorem incoming_with_eighteen_nine_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingWithNineNinePredecessors t W L K g d p) :
    IncomingWithEighteenNineHistory t W L K g d p := by
  refine ⟨h,?_⟩
  intro hg hs
  obtain ⟨e,J,he,f,I,hf,b,hb,hthird,hr,a,N,ha⟩ := h.extended_ancestry hg hs
  refine ⟨e,J,he,f,I,hf,b,hb,hthird,hr,a,N,ha,?_⟩
  intro hzero hgrow hnine
  have hlate := h.previous.previous.previous.previous.previous.previous.late
  have hsource : GrowingNineNineSource (columnSum a N) N b := by
    rcases ha.modes with ⟨hng,_hw,_hc⟩ | ⟨_hg,_hw,hc⟩
    · omega
    · exact hc
  have hhead := hsource.1
  have hthird9 : columnSum a N 2=9 := by
    rcases hsource.2.2 with ⟨hfirst,_hl,_hr,_tail⟩ |
      ⟨_hfirst,hthird,_hl,_hl3,_hr,_hr2,_tail⟩
    · omega
    · omega
  exact actual_eighteen_nine_complete_history (t-2-1-1-1) N a
    (by omega) ha.width_lower ha.earlier hhead hnine hthird9

theorem first_hit_k1_eighteen_nine_history
    (t W L : Nat) (g d : Nat → Nat) (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingWithEighteenNineHistory t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_nine_nine_predecessors t W L g d hseg
  exact ⟨p,K,incoming_with_eighteen_nine_history t W L K g d p h⟩

#print axioms actual_three_seven_small_impossible
#print axioms actual_six_fourteen_small_impossible
#print axioms actual_thirteen_eight_bit_impossible
#print axioms actual_four_twelve_incoming_history
#print axioms actual_eighteen_nine_complete_history
#print axioms incoming_with_eighteen_nine_history
#print axioms first_hit_k1_eighteen_nine_history

end Actual196OneGrowthFirstHitEighteenNineAncestry
