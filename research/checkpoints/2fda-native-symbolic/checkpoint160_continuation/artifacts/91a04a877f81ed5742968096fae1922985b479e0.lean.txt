import P196.Actual196OneGrowthFirstHitNineEighteen

/-!
The surviving actual [18,18,1 or 10] row has a forced nongrowing
predecessor. Its complete canonical witness is retained: the source
begins [9,9,0] in the third-one case and [9,9,5] in the third-ten case.
The calculated reverse third port is respectively one or zero.
Neither alternative is excluded. The old complete first-hit record,
both of its incoming modes, and every earlier column map are fields.

The existing NineNineSixteenIncomingModes authority concerns third
sixteen, not these two third coefficients. This refinement makes no
claim about that separate family or a global actual196 exclusion.
-/
namespace Actual196OneGrowthFirstHitEighteenNongrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage Actual196OneGrowthFirstHitGrowingZero
open Actual196OneGrowthFirstHitGrowingNineProfiles
open Actual196OneGrowthFirstHitGrowingWindows
open Actual196OneGrowthFirstHitNineEighteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

private theorem head_eighteen_nongrowing (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : nextColumns q K 0 = 18) :
    carry q K = 0 := by
  have hb := carry_bounded q K ha.2.2.1 K (by omega)
  by_cases hn : carry q K = 0
  · exact hn
  have hg : carry q K = 1 := by omega
  have he := next_column_overflow_outer q K ha.1 hg
  have hb0 := ha.2.2.1 0 ha.1
  have hc1 : carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  rw [h0] at he
  omega

/-- The forced mode and all first-three low/reverse ports are calculated
on the SAME complete admissible source. The third cases remain correlated. -/
theorem eighteen_eighteen_nongrowing_source (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 2 < K)
    (h0 : nextColumns q K 0 = 18) (h1 : nextColumns q K 1 = 18)
    (h2 : nextColumns q K 2 = 1 ∨ nextColumns q K 2 = 10) :
    carry q K = 0 ∧ q 0 = 9 ∧ q 1 = 9 ∧
    carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
    carry q (K - 1) = 0 ∧ carry q (K - 2) = 0 ∧
    ((nextColumns q K 2 = 1 ∧ q 2 = 0 ∧ carry q (K - 3) = 1) ∨
     (nextColumns q K 2 = 10 ∧ q 2 = 5 ∧ carry q (K - 3) = 0)) := by
  have hn := head_eighteen_nongrowing q K ha h0
  have hc0 : carry q 0 = 0 := rfl
  have hb0 := ha.2.2.1 0 ha.1
  have hr0b := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have ht0 := folded_carry_transition q K 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q K 0 ha.1 ha.2.2.2.1 hn
  simp only [Nat.sub_zero, Nat.zero_add, hn, hc0, Nat.add_zero, h0] at ht0 he0
  have hq0 : q 0 = 9 := by omega
  have hc1 : carry q 1 = 0 := by omega
  have hr0 : carry q (K - 1) = 0 := by omega
  have hb1 := ha.2.2.1 1 (by omega)
  have hr1b := carry_bounded q K ha.2.2.1 (K - 1 - 1) (by omega)
  have ht1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hn
  rw [show K - 1 - 1 = K - 2 by omega] at ht1 he1 hr1b
  simp only [hc1, hr0, Nat.add_zero, h1] at ht1 he1
  have hq1 : q 1 = 9 := by omega
  have hc2calc : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  rw [hq1, hc1] at hc2calc
  have hc2 : carry q 2 = 0 := by omega
  have hr1 : carry q (K - 2) = 0 := by omega
  have hb2 := ha.2.2.1 2 hK
  have hr2b := carry_bounded q K ha.2.2.1 (K - 1 - 2) (by omega)
  have ht2 := folded_carry_transition q K 2 hK ha.2.2.2.1
  have he2 := folded_emission_no_overflow q K 2 hK ha.2.2.2.1 hn
  rw [show K - 1 - 2 = K - 3 by omega] at ht2 he2 hr2b
  simp only [hc2, hr1, Nat.add_zero] at ht2 he2
  have hc3calc : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  rw [hc2] at hc3calc
  have hc3 : carry q 3 = 0 := by omega
  refine ⟨hn,hq0,hq1,hc1,hc2,hc3,hr0,hr1,?_⟩
  rcases h2 with hthird | hthird
  · left
    exact ⟨hthird, by omega, by omega⟩
  · right
    exact ⟨hthird, by omega, by omega⟩

/-- Exact private adapter copied from the closed current NineEighteen
source1b7a09bf. No witness is replaced after the canonical choice. -/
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


/-- The previous actual row and both correlated third-column alternatives
are retained beside the complete original row and full forward map. -/
structure NineNineEarlier (t K J : Nat) (p e : Nat → Nat) : Prop where
  current : Canonical (orbit 196 t) p K
  earlier : Canonical (orbit 196 (t - 1)) e J
  mode : carry (columnSum e J) J = 0
  width : J = K
  next_width : nextWidth (columnSum e J) J = K
  columns : ∀ i, i < K → nextColumns (columnSum e J) J i = columnSum p K i
  target_head : columnSum p K 0 = 18
  target_second : columnSum p K 1 = 18
  target_third : columnSum p K 2 = 1 ∨ columnSum p K 2 = 10
  source_head : columnSum e J 0 = 9
  source_second : columnSum e J 1 = 9
  lower_first : carry (columnSum e J) 1 = 0
  lower_second : carry (columnSum e J) 2 = 0
  lower_third : carry (columnSum e J) 3 = 0
  reverse_first : carry (columnSum e J) (J - 1) = 0
  reverse_second : carry (columnSum e J) (J - 2) = 0
  correlated_third :
    (columnSum p K 2 = 1 ∧ columnSum e J 2 = 0 ∧
      carry (columnSum e J) (J - 3) = 1) ∨
    (columnSum p K 2 = 10 ∧ columnSum e J 2 = 5 ∧
      carry (columnSum e J) (J - 3) = 0)

/-- An actual positive-time row of this exact family has one SAME
nongrowing predecessor, with unchanged width and all output columns. -/
theorem actual_eighteen_eighteen_nongrowing_history
    (t K : Nat) (p : Nat → Nat) (ht : 0 < t) (hK : 4 ≤ K)
    (hp : Canonical (orbit 196 t) p K)
    (h0 : columnSum p K 0 = 18) (h1 : columnSum p K 1 = 18)
    (h2 : columnSum p K 2 = 1 ∨ columnSum p K 2 = 10) :
    ∃ e J, NineNineEarlier t K J p e := by
  obtain ⟨e,J,he,hw,hcols⟩ := previous_columns t K p ht hp
  have ha := canonical_admissible _ _ _ he
  have hg0 := (hcols 0 (by omega)).trans h0
  have hn := head_eighteen_nongrowing _ J ha hg0
  have hJK : J = K := by simpa only [nextWidth,hn,if_true] using hw
  have hg1 := (hcols 1 (by omega)).trans h1
  have hg2 : nextColumns (columnSum e J) J 2 = 1 ∨
      nextColumns (columnSum e J) J 2 = 10 := by
    rw [hcols 2 (by omega)]
    exact h2
  obtain ⟨_hn,hs0,hs1,hc1,hc2,hc3,hr0,hr1,hthird⟩ :=
    eighteen_eighteen_nongrowing_source _ J ha (by omega) hg0 hg1 hg2
  rw [hcols 2 (by omega)] at hthird
  exact ⟨e,J,hp,he,hn,hJK,hw,hcols,h0,h1,h2,hs0,hs1,hc1,hc2,hc3,hr0,hr1,hthird⟩

private theorem eighteen_earlier_width (t K J : Nat) (p e : Nat → Nat)
    (h : EighteenEarlier t K J p e) : 4 ≤ J := by
  have hj := h.earlier.1
  have hw := h.width
  have ha := canonical_admissible _ _ _ h.current
  have h0 := h.target_head
  have h1 := h.target_second
  have h2 := h.target_third
  have hK4 : 4 ≤ K := by
    by_cases hK2 : K = 2
    · have hs := ha.2.2.2.1 0 ha.1
      rw [hK2] at hs h0 h1
      change columnSum p 2 0 = columnSum p 2 1 at hs
      omega
    by_cases hK3 : K = 3
    · have hs := ha.2.2.2.1 0 ha.1
      rw [hK3] at hs h0 h2
      change columnSum p 3 0 = columnSum p 3 2 at hs
      omega
    omega
  have heA := canonical_admissible _ _ _ h.earlier
  have he0 := h.source_head
  have he2 := h.source_third
  by_cases hJ3 : J = 3
  · have hs := heA.2.2.2.1 0 heA.1
    rw [hJ3] at hs he0 he2
    change columnSum e 3 0 = columnSum e 3 2 at hs
    omega
  omega

/-- The complete old first-hit record is unchanged. Only its conditional
eighteen arm gains another SAME actual row and its exact reverse port. -/
structure IncomingWithNineNineAncestry (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingWithEighteenHistory t W L K g d p
  eighteen_ancestry : GrowingEarlier W K p g → columnSum p K 1 = 18 →
    ∃ e J, EighteenEarlier (t - 2) K J p e ∧
      ∃ f I, NineNineEarlier (t - 2 - 1) J I e f

theorem incoming_with_nongrowing_eighteen_ancestor
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingWithEighteenHistory t W L K g d p) :
    IncomingWithNineNineAncestry t W L K g d p := by
  refine ⟨h,?_⟩
  intro hg hs
  obtain ⟨e,J,he⟩ := h.eighteen_history hg hs
  have hj := eighteen_earlier_width (t - 2) K J p e he
  have hprev := h.previous.previous.previous.previous
  obtain ⟨f,I,hf⟩ := actual_eighteen_eighteen_nongrowing_history
    (t - 2 - 1) J e (by have := hprev.late; omega) hj
    he.earlier he.source_head he.source_second he.source_third
  exact ⟨e,J,he,f,I,hf⟩

theorem first_hit_k1_nongrowing_eighteen_history
    (t W L : Nat) (g d : Nat → Nat) (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingWithNineNineAncestry t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_eighteen_history t W L g d hseg
  exact ⟨p,K,incoming_with_nongrowing_eighteen_ancestor t W L K g d p h⟩

#print axioms eighteen_eighteen_nongrowing_source
#print axioms actual_eighteen_eighteen_nongrowing_history
#print axioms incoming_with_nongrowing_eighteen_ancestor
#print axioms first_hit_k1_nongrowing_eighteen_history

end Actual196OneGrowthFirstHitEighteenNongrowing
