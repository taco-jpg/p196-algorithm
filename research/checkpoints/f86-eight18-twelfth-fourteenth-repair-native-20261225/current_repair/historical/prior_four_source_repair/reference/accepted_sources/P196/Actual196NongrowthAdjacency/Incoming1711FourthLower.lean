import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
Status: complete excluded source, pending native verification.
Every SAME actual positive successor with pair prefix (1,7,11) has
fourth coefficient at least four. All physical widths are derived before
the fourth coefficient is transported. No future palindrome is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1711FourthLower

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem overflow_fourth_ge_four (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hW : 4 ≤ W) (hg : carry q W = 1)
    (h0 : nextColumns q W 0 = 1)
    (h1 : nextColumns q W 1 = 7)
    (h2 : nextColumns q W 2 = 11) :
    4 ≤ nextColumns q W 3 := by
  have houter := next_column_overflow_outer q W ha.1 hg
  have hq0pos := ha.2.1
  have hq0b := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hb1 := carry_bounded q W ha.2.2.1 (W - 1) (by omega)
  have hb2 := carry_bounded q W ha.2.2.1 (W - 2) (by omega)
  have hb3 := carry_bounded q W ha.2.2.1 (W - 3) (by omega)
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have ht1 := (folded_carry_transition q W 1 (by omega) ha.2.2.2.1).2
  rw [show W - 1 - 1 = W - 2 by omega] at ht1
  have hd0 := folded_delay_update q W 0 ha.1 ha.2.2.2.1
  change extended q W (W - 1) = (q 0 + carry q (W - 1)) % 10 at hd0
  rw [hq0] at hd0
  have hdelay0 : extended q W (W - 1) = carry q (W - 1) := by omega
  have he1 := folded_emission_overflow q W 1 (by omega) hg
  rw [h1, hc1, hdelay0] at he1
  have hq1cases : q 1 = 6 ∨ q 1 = 15 := by
    by_cases hbzero : carry q (W - 1) = 0
    · left
      omega
    · right
      omega
  have hc2 : carry q 2 = (q 1 + 1) / 10 := by
    change (q 1 + carry q 1) / 10 = (q 1 + 1) / 10
    rw [hc1]
  have hd1 := folded_delay_update q W 1 (by omega) ha.2.2.2.1
  rw [show W - 1 - 1 = W - 2 by omega] at hd1
  change extended q W (W - 2) = (q 1 + carry q (W - 2)) % 10 at hd1
  have he2 := folded_emission_overflow q W 2 (by omega) hg
  rw [h2] at he2
  have ht2 := (folded_carry_transition q W 2 (by omega) ha.2.2.2.1).2
  rw [show W - 1 - 2 = W - 3 by omega] at ht2
  have hq2cases : q 2 = 5 ∨ q 2 = 14 := by
    rcases hq1cases with hsix | hfifteen
    · rw [hsix] at hc2 hd1
      by_cases hhzero : carry q (W - 2) = 0
      · left
        omega
      · right
        omega
    · rw [hfifteen] at hc2 hd1
      by_cases hhzero : carry q (W - 2) = 0
      · left
        omega
      · right
        omega
  have hd2 := folded_delay_update q W 2 (by omega) ha.2.2.2.1
  rw [show W - 1 - 2 = W - 3 by omega] at hd2
  change extended q W (W - 3) = (q 2 + carry q (W - 3)) % 10 at hd2
  have hdelay3 : 4 ≤ extended q W (W - 3) := by
    rcases hq2cases with hfive | hfourteen
    · rw [hfive] at hd2
      omega
    · rw [hfourteen] at hd2
      omega
  have he3 := folded_emission_overflow q W 3 (by omega) hg
  omega

/-- Physical actual-successor bound, with every short width excluded by
the accepted symmetry theorem before the fourth emission is used. -/
theorem output_fourth_ge_four (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hL : 3 ≤ nextWidth q W)
    (h0 : nextColumns q W 0 = 1)
    (h1 : nextColumns q W 1 = 7)
    (h2 : nextColumns q W 2 = 11) :
    4 ≤ nextColumns q W 3 := by
  have hW := DecimalPrefixObstruction.input_width_ge_four q W 1 7 11 ha
    ⟨hL, h0, h1, h2⟩ (by decide) (by decide)
  have hb := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  by_cases hz : carry q W = 0
  · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q W ha hz
    omega
  · have hg : carry q W = 1 := by omega
    exact overflow_fourth_ge_four q W ha hW hg h0 h1 h2

/-- The original canonical predecessor and its SAME canonical output.
The actual output width is at least five before column three is compared. -/
theorem canonical_output_fourth_ge_four
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L) (h0 : columnSum e L 0 = 1)
    (h1 : columnSum e L 1 = 7) (h2 : columnSum e L 2 = 11) :
    4 ≤ columnSum e L 3 := by
  have hLfive := DecimalPrefixObstruction.prefix_width_ge_five
    (columnSum e L) L 1 7 11
    (NormalizationBridge.canonical_admissible (step n) e L htarget)
    ⟨hL, h0, h1, h2⟩ (by decide) (by decide)
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f, hf, hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q W) L hf htarget
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum e L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hzero : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega), h0]
  have hone : nextColumns q W 1 = 7 := by rw [hagree 1 (by omega), h1]
  have htwo : nextColumns q W 2 = 11 := by rw [hagree 2 (by omega), h2]
  have hfourth := output_fourth_ge_four q W ha (by omega) hzero hone htwo
  rw [hagree 3 (by omega)] at hfourth
  exact hfourth

/-- Every positive actual orbit at a positive time supplies the genuine
predecessor used by the canonical bound. -/
theorem numeric_after_one_fourth_ge_four
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (e : Nat → Nat) (L : Nat)
    (htarget : Canonical (orbit n t) e L)
    (hL : 3 ≤ L) (h0 : columnSum e L 0 = 1)
    (h1 : columnSum e L 1 = 7) (h2 : columnSum e L 2 = 11) :
    4 ≤ columnSum e L 3 := by
  have hs : t - 1 + 1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t - 1) 1
  rw [hs] at he
  have hcan : Canonical (step (orbit n (t - 1))) e L := by
    change Canonical (orbit (orbit n (t - 1)) 1) e L
    rw [← he]
    exact htarget
  obtain ⟨d, W, hd⟩ := canonical_exists (orbit n (t - 1)) (orbit_positive n hn _)
  exact canonical_output_fourth_ge_four (orbit n (t - 1)) d e W L hd hcan
    hL h0 h1 h2

#print axioms output_fourth_ge_four
#print axioms canonical_output_fourth_ge_four
#print axioms numeric_after_one_fourth_ge_four

end P196.Actual196NongrowthAdjacency.Incoming1711FourthLower
