import P196.Actual196OneGrowthFirstHitNineNinePredecessors

/-!
Exclude the actual [9,0,0] row using both genuine incoming modes.
An actual [18,0,0] row at time at least two would have that same earlier
row, so the zero-bit growing alternative in NineNineIncoming loses only
its [18,0,0] arm. Every original first-hit record and correlated witness
is retained. This is not an exclusion of all first-hit segments.

The head-nine growing bound reuses the mathematical argument of the
private Head18 growing_nine_second lemma, with the exact four-carry
equation. The private canonical predecessor adapter is copied exactly
from the current NineNinePredecessors source.
-/
namespace Actual196OneGrowthFirstHitNineZeroExclusion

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
set_option maxHeartbeats 500000

private theorem growing_nine_second (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K) (hg : carry q K = 1)
    (h0 : nextColumns q K 0 = 9) : 8 ≤ nextColumns q K 1 := by
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have ht0 := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  have he0 := next_column_overflow_outer q K ha.1 hg
  have hc1calc : carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  simp only [Nat.sub_zero,hg,h0] at ht0 he0
  have hq0 : q 0 = 18 := by omega
  have hc1 : carry q 1 = 1 := by omega
  have hc2calc : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hc2b := carry_bounded q K ha.2.2.1 2 (by omega)
  rw [hc1] at hc2calc
  have he1 := next_column_overflow_interior q K 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  rw [show K - 1 + 1 = K by omega, show 1 - 1 = 0 by decide,
    hg,hq0,hc1,show (1 : Nat) + 1 = 2 by decide] at he1
  have hc201 : carry q 2 = 0 ∨ carry q 2 = 1 := by omega
  rcases hc201 with hc20 | hc21 <;> omega

private theorem nongrowing_nine_zero_zero_impossible (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hn : carry q K = 0)
    (h0 : nextColumns q K 0 = 9) (h1 : nextColumns q K 1 = 0)
    (h2 : nextColumns q K 2 = 0) : False := by
  have hc0 : carry q 0 = 0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0 = 4 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K - 1) = 1 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K - 1 - 1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K - 1 - 1 = K - 2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat) + 1 = 2 by decide] at ht1 he1
  have hq1 : q 1 = 10 := by omega
  have hc2 : carry q 2 = 1 := by omega
  have hr1 : carry q (K - 2) = 0 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K - 1 - 2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K - 1 - 2 = K - 3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  omega

private theorem eighteen_zero_zero_source (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 18) (h1 : nextColumns q K 1 = 0)
    (h2 : nextColumns q K 2 = 0) :
    carry q K = 0 ∧ q 0 = 9 ∧ q 1 = 0 ∧ q 2 = 0 := by
  have hb0 := ha.2.2.1 0 ha.1
  have hcb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have hc1calc : carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  have hn : carry q K = 0 := by
    by_cases hz : carry q K = 0
    · exact hz
    · have hg : carry q K = 1 := by omega
      have he0 := next_column_overflow_outer q K ha.1 hg
      rw [h0] at he0
      omega
  have hc0 : carry q 0 = 0 := rfl
  have hr0b := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero,Nat.zero_add,hc0,hn,Nat.add_zero,h0] at ht0 he0
  have hq0 : q 0 = 9 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K - 1) = 0 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K - 1 - 1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K - 1 - 1 = K - 2 by omega] at hr1b ht1 he1
  simp only [hc1,hr0,Nat.add_zero,h1,show (1 : Nat) + 1 = 2 by decide] at ht1 he1
  have hq1 : q 1 = 0 := by omega
  have hc2 : carry q 2 = 0 := by omega
  have hr1 : carry q (K - 2) = 0 := by omega
  have hb2 := ha.2.2.1 2 (by omega)
  have hr2b := carry_bounded q K ha.2.2.1 (K - 1 - 2) (by omega)
  have ht2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 hn
  rw [show K - 1 - 2 = K - 3 by omega] at hr2b ht2 he2
  rw [hr1,hc2] at ht2
  rw [hc2,h2] at he2
  exact ⟨hn,hq0,hq1,by omega⟩

/-- Exact private canonical-row adapter reused from NineNinePredecessors. -/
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

theorem actual_nine_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 9) (h1 : columnSum d L 1 = 0)
    (h2 : columnSum d L 2 = 0) : False := by
  have hL4 : 4 ≤ L := by
    by_cases hthree : L = 3
    · have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 0 ha.1
      rw [hthree] at hs h0 h2
      change columnSum d 3 0 = columnSum d 3 2 at hs
      omega
    · omega
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d ht hd
  have ha := canonical_admissible _ _ _ he
  have hK : 3 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hg0 := (hcols 0 (by omega)).trans h0
  have hg1 := (hcols 1 (by omega)).trans h1
  have hg2 := (hcols 2 (by omega)).trans h2
  by_cases hn : carry (columnSum e K) K = 0
  · exact nongrowing_nine_zero_zero_impossible _ K ha hK hn hg0 hg1 hg2
  · have hcb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
    have hg : carry (columnSum e K) K = 1 := by omega
    have hs := growing_nine_second _ K ha (by omega) hg hg0
    omega

theorem actual_eighteen_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 18) (h1 : columnSum d L 1 = 0)
    (h2 : columnSum d L 2 = 0) : False := by
  have hL4 : 4 ≤ L := by
    by_cases hthree : L = 3
    · have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 0 ha.1
      rw [hthree] at hs h0 h2
      change columnSum d 3 0 = columnSum d 3 2 at hs
      omega
    · omega
  obtain ⟨e,K,he,hw,hcols⟩ := previous_columns t L d (by omega) hd
  have ha := canonical_admissible _ _ _ he
  have hK : 3 ≤ K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hg0 := (hcols 0 (by omega)).trans h0
  have hg1 := (hcols 1 (by omega)).trans h1
  have hg2 := (hcols 2 (by omega)).trans h2
  obtain ⟨_hn,hh,hs,htail⟩ := eighteen_zero_zero_source _ K ha hK hg0 hg1 hg2
  exact actual_nine_zero_zero_impossible (t - 1) K e (by omega) hK he hh hs htail

/-- Only the [18,0,0] growing alternative is removed for the zero bit. -/
theorem nine_nine_incoming_zero_growing
    (t K J : Nat) (d e : Nat → Nat) (ht : 3 ≤ t)
    (h : NineNineIncoming t K J 0 d e)
    (hg : carry (columnSum e J) J = 1) :
    columnSum e J 1 = 9 ∧ columnSum e J 2 = 9 := by
  rcases h.modes with ⟨hn,_hw,_hs⟩ | ⟨_hg,_hw,hs⟩
  · omega
  · rcases hs with ⟨hhead,_hc,hs⟩
    rcases hs with ⟨hzero,_hc2,_hr,htail⟩ | ⟨hnine,hthird,_hc2,_hc3,_hr1,_hr2,_hz⟩
    · rcases htail with ⟨hthird,_hc3,_hr2⟩ | ⟨hbad,_hthird,_hc3,_hr2⟩
      · have hJ := h.width_lower
        exact False.elim (actual_eighteen_zero_zero_impossible (t - 1) J e
          (by omega) (by omega) h.earlier hhead hzero (by simpa using hthird))
      · omega
    · exact ⟨hnine,by simpa using hthird⟩

structure IncomingWithoutEighteenZeroZero (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingWithNineNinePredecessors t W L K g d p
  surviving_ancestry : GrowingEarlier W K p g → columnSum p K 1 = 18 →
    ∃ e J, EighteenEarlier (t - 2) K J p e ∧
      ∃ f I, NineNineEarlier (t - 2 - 1) J I e f ∧
        ∃ b, b < 2 ∧ columnSum f I 2 = 5 * b ∧
          carry (columnSum f I) (I - 3) = 1 - b ∧
          ∃ a N, NineNineIncoming (t - 2 - 1 - 1) I N b f a ∧
            (b = 0 → carry (columnSum a N) N = 1 →
              columnSum a N 1 = 9 ∧ columnSum a N 2 = 9)

theorem incoming_without_eighteen_zero_zero
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingWithNineNinePredecessors t W L K g d p) :
    IncomingWithoutEighteenZeroZero t W L K g d p := by
  refine ⟨h,?_⟩
  intro hg hs
  obtain ⟨e,J,he,f,I,hf,b,hb,ht,hr,a,N,ha⟩ := h.extended_ancestry hg hs
  have hlate := h.previous.previous.previous.previous.previous.previous.late
  refine ⟨e,J,he,f,I,hf,b,hb,ht,hr,a,N,ha,?_⟩
  intro hz hga
  subst b
  exact nine_nine_incoming_zero_growing (t - 2 - 1 - 1) I N f a (by omega) ha hga

theorem first_hit_k1_without_eighteen_zero_zero
    (t W L : Nat) (g d : Nat → Nat) (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingWithoutEighteenZeroZero t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_nine_nine_predecessors t W L g d hseg
  exact ⟨p,K,incoming_without_eighteen_zero_zero t W L K g d p h⟩

#print axioms actual_nine_zero_zero_impossible
#print axioms actual_eighteen_zero_zero_impossible
#print axioms nine_nine_incoming_zero_growing
#print axioms incoming_without_eighteen_zero_zero
#print axioms first_hit_k1_without_eighteen_zero_zero

end Actual196OneGrowthFirstHitNineZeroExclusion
