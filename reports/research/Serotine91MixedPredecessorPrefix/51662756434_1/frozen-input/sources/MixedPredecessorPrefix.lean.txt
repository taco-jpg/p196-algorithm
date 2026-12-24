import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
Mixed growth/nongrowth predecessor exclusion for the actual original
incoming-nine prefix. The word (5,4,0) has no positive predecessor of either
carry type. Every predecessor of (10,8,1) is nongrowing and begins (5,4,0).
Thus (10,8,1) is absent after any two positive ordinary steps.
This source is pending strict compilation, kernel replay, and imported audit.
-/
namespace P196.Actual196NongrowthAdjacency.MixedPredecessorPrefix
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem no_output_prefix_five_four_zero (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    ¬ Prefix (nextColumns q L) (nextWidth q L) 5 4 0 := by
  intro hp
  have hL := input_width_ge_four q L 5 4 0 ha hp (by decide) (by decide)
  obtain ⟨hN, h0, h1, h2⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hq0b := ha.2.2.1 0 ha.1
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have hidx1 : L-1-1 = L-2 := by omega
  have hidx2 : L-1-2 = L-3 := by omega
  simp only [Nat.sub_zero] at ht0
  rw [hidx1] at ht1
  rw [hidx2] at ht2
  by_cases hz : carry q L = 0
  · have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
    have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
    have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hz
    simp only [Nat.sub_zero, carry, Nat.add_zero] at he0
    rw [hidx1] at he1
    rw [hidx2] at he2
    have hq0 : q 0 = 2 ∧ carry q (L-1) = 1 := by omega
    have hc1 : carry q 1 = 0 := by simp [carry, hq0.1]
    rw [hc1] at he1
    have hq1 : q 1 = 12 ∧ carry q (L-2) = 0 := by omega
    have hc2 : carry q 2 = 1 := by
      change (q 1 + carry q 1)/10 = 1
      rw [hq1.1, hc1]
    rw [hc2] at he2
    omega
  · have hg : carry q L = 1 := by omega
    have houter := next_column_overflow_outer q L ha.1 hg
    have hq0 : q 0 = 14 := by omega
    have hc1 : carry q 1 = 1 := by simp [carry, hq0]
    have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
    change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
    rw [hq0] at hd0
    have hdelay0 : extended q L (L-1) = 4 + carry q (L-1) := by omega
    have he1 := folded_emission_overflow q L 1 (by omega) hg
    rw [hc1, hdelay0] at he1
    have hrem : (q 1 + 1) % 10 = 0 := by omega
    have hback : carry q (L-1) = 0 := by omega
    have hsplit := Nat.mod_add_div (q 1 + 1) 10
    have hquotBound : (q 1 + 1) / 10 ≤ 1 := by omega
    have hquotCases : (q 1 + 1) / 10 = 0 ∨ (q 1 + 1) / 10 = 1 := by omega
    have hq1Value : q 1 = 9 := by
      rcases hquotCases with hzero | hone <;> omega
    have hback2 : carry q (L-2) = 0 := by
      rw [hback, hq1Value] at ht1
      omega
    have hq1 : q 1 = 9 ∧ carry q (L-1) = 0 ∧ carry q (L-2) = 0 :=
      ⟨hq1Value, hback, hback2⟩
    have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
    rw [hidx1] at hd1
    change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
    have hdelay1 : extended q L (L-2) = 9 := by omega
    have he2 := folded_emission_overflow q L 2 (by omega) hg
    omega

/-- The overflow branch is impossible; the unique nongrowth pullback keeps
all three original coefficients and the actual carry at each physical cut. -/
theorem prefix_ten_eight_one_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 10 8 1) :
    carry q L = 0 ∧ Prefix q L 5 4 0 := by
  have hL := input_width_ge_four q L 10 8 1 ha hp (by decide) (by decide)
  have h0 := hp.2.1
  have h1 := hp.2.2.1
  have h2 := hp.2.2.2
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hq0b := ha.2.2.1 0 ha.1
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have hidx1 : L-1-1 = L-2 := by omega
  have hidx2 : L-1-2 = L-3 := by omega
  simp only [Nat.sub_zero] at ht0
  rw [hidx1] at ht1
  rw [hidx2] at ht2
  have hz : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have houter := next_column_overflow_outer q L ha.1 hg
      have hq0 : q 0 = 9 := by omega
      have hc1 : carry q 1 = 0 := by simp [carry, hq0]
      have hcL1 : carry q (L-1) = 1 := by omega
      have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
      change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
      have hdelay0 : extended q L (L-1) = 0 := by omega
      have he1 := folded_emission_overflow q L 1 (by omega) hg
      rw [hc1, hdelay0] at he1
      have hq1 : q 1 = 18 := by omega
      have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
      rw [hidx1] at hd1
      change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
      have hdelay1 : 8 ≤ extended q L (L-2) := by omega
      have he2 := folded_emission_overflow q L 2 (by omega) hg
      omega
  have hi0 := even_no_overflow_inverse q L 0 5 ha ha.1 hz rfl
    (by simpa only [Nat.sub_zero] using hz) h0
  have hcL1 : carry q (L-1) = 0 := by
    simpa only [Nat.sub_zero] using hi0.2.2
  have hi1 := even_no_overflow_inverse q L 1 4 ha (by omega) hz hi0.2.1 hcL1 h1
  have hcL2 : carry q (L-2) = 0 := by
    simpa only [hidx1] using hi1.2.2
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hz
  rw [hidx2, hi1.2.1] at he2
  have hq2 : q 2 = 0 := by omega
  exact ⟨hz, by omega, hi0.1, hi1.1, hq2⟩

/-- The obstruction applies to the one actual numeric successor. -/
theorem numeric_one_step_no_five_four_zero
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (step n) d L) :
    ¬ Prefix (columnSum d L) L 5 4 0 := by
  obtain ⟨e, W, he⟩ := canonical_exists n hn
  let q := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f, hf, hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  intro hp
  exact no_output_prefix_five_four_zero q W ha
    ((represented_prefix_iff (step n) f d (nextColumns q W) (nextWidth q W) L
      5 4 0 hf hd hrep).mpr hp)

/-- Both preceding transitions may grow or not grow. The first inverse
is forced by the complete canonical number, not a separately chosen word. -/
theorem numeric_two_step_no_ten_eight_one
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 2) d L) :
    ¬ Prefix (columnSum d L) L 10 8 1 := by
  have hn1 : 0 < step n := orbit_positive n hn 1
  obtain ⟨e, W, he⟩ := canonical_exists (step n) hn1
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (step n) e W he
  obtain ⟨f, hf, hrep⟩ := representation_next (step n) e q W he (fun _ _ => rfl)
  intro hp
  have hpraw : Prefix (nextColumns q W) (nextWidth q W) 10 8 1 :=
    (represented_prefix_iff (step (step n)) f d (nextColumns q W)
      (nextWidth q W) L 10 8 1 hf hd hrep).mpr hp
  have hsource := (prefix_ten_eight_one_inverse q W ha hpraw).2
  exact numeric_one_step_no_five_four_zero n hn e W he hsource

theorem numeric_after_two_no_ten_eight_one
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 10 8 1 := by
  have hs : t-2+2 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-2) 2
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-2)) 2) d L := by
    rw [← he]
    exact hd
  exact numeric_two_step_no_ten_eight_one (orbit n (t-2))
    (orbit_positive n hn _) d L hcan

/-- One of the four incoming-nine original prefix choices is impossible
at every actual time at least two, independently of its previous clock. -/
theorem numeric_incoming_prefix_alternative
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 8 ∨ columnSum d L 1 = 17)
    (h2 : columnSum d L 2 = 1 ∨ columnSum d L 2 = 10) :
    columnSum d L 1 = 17 ∨ columnSum d L 2 = 10 := by
  rcases h1 with h8 | h17
  · rcases h2 with hone | hten
    · exact False.elim (numeric_after_two_no_ten_eight_one n t hn ht d L hd
        ⟨hL, h0, h8, hone⟩)
    · exact Or.inr hten
  · exact Or.inl h17

#print axioms no_output_prefix_five_four_zero
#print axioms prefix_ten_eight_one_inverse
#print axioms numeric_one_step_no_five_four_zero
#print axioms numeric_two_step_no_ten_eight_one
#print axioms numeric_after_two_no_ten_eight_one
#print axioms numeric_incoming_prefix_alternative
end P196.Actual196NongrowthAdjacency.MixedPredecessorPrefix
