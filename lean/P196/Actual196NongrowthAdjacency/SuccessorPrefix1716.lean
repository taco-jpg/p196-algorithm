import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
Status: complete excluded source, pending native verification.
A SAME actual positive successor with pair prefix (1,7,16) has physical
width at least five 和 fourth coefficient at most nine. The input-width
argument reuses the accepted all-width symmetry obstruction.
-/
namespace P196.Actual196NongrowthAdjacency.SuccessorPrefix1716

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem overflow_fourth_le_nine (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 16) :
    nextColumns q L 3 ≤ 9 := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0pos := ha.2.1
  have hq0b := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hb1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at ht1
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  change extended q L (L - 1) = (q 0 + carry q (L - 1)) % 10 at hd0
  rw [hq0] at hd0
  have hdelay0 : extended q L (L - 1) = carry q (L - 1) := by omega
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [h1, hc1, hdelay0] at he1
  have hq1cases : q 1 = 6 ∨ q 1 = 15 := by
    by_cases hbzero : carry q (L - 1) = 0
    · left
      omega
    · right
      omega
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  rw [show L - 1 - 1 = L - 2 by omega] at hd1
  change extended q L (L - 2) = (q 1 + carry q (L - 2)) % 10 at hd1
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  rw [h2] at he2
  have hq1 : q 1 = 6 := by
    rcases hq1cases with hsix | hfifteen
    · exact hsix
    · rw [hfifteen] at hd1
      omega
  have hc2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hc1]
  rw [hq1] at hd1
  rw [hc2] at he2
  have hh2 : carry q (L - 2) = 1 := by omega
  have hq2 : q 2 = 9 := by omega
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at ht2
  have hh3 : carry q (L - 3) = 1 := by omega
  have hc3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hc2]
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  rw [show L - 1 - 2 = L - 3 by omega] at hd2
  change extended q L (L - 3) = (q 2 + carry q (L - 3)) % 10 at hd2
  have hdelay3 : extended q L (L - 3) = 0 := by omega
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  have hlow3 := DecimalDigits.output_bounded q 3
  change (q 3 + carry q 3) % 10 ≤ 9 at hlow3
  rw [hc3, hdelay3] at he3
  rw [hc3] at hlow3
  omega

/-- The accepted input-width lemma disposes of every short output before
the fourth physical column is used. Outer coefficient one forces growth. -/
theorem output_fourth_le_nine (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 16) :
    5 ≤ nextWidth q L ∧ nextColumns q L 3 ≤ 9 := by
  have hL := DecimalPrefixObstruction.input_width_ge_four q L 1 7 16 ha
    ⟨hN, h0, h1, h2⟩ (by decide) (by decide)
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
    omega
  · have hg : carry q L = 1 := by omega
    have hw : nextWidth q L = L + 1 := by simp [nextWidth, hg]
    exact ⟨by omega, overflow_fourth_le_nine q L ha hL hg h0 h1 h2⟩

/-- Canonical transport keeps the SAME original predecessor and target.
The derived width bound precedes use of column three. -/
theorem canonical_output_fourth_le_nine
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1)
    (h1 : columnSum e N 1 = 7) (h2 : columnSum e N 2 = 16) :
    5 ≤ N ∧ columnSum e N 3 ≤ 9 := by
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f, hf, hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q W) N hf htarget
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hzero : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega), h0]
  have hone : nextColumns q W 1 = 7 := by rw [hagree 1 (by omega), h1]
  have htwo : nextColumns q W 2 = 16 := by rw [hagree 2 (by omega), h2]
  obtain ⟨hfive, hfourth⟩ :=
    output_fourth_le_nine q W ha (by omega) hzero hone htwo
  have hNfive : 5 ≤ N := by omega
  rw [hagree 3 (by omega)] at hfourth
  exact ⟨hNfive, hfourth⟩

theorem numeric_after_one_fourth_le_nine
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (e : Nat → Nat) (N : Nat)
    (htarget : Canonical (orbit n t) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1)
    (h1 : columnSum e N 1 = 7) (h2 : columnSum e N 2 = 16) :
    5 ≤ N ∧ columnSum e N 3 ≤ 9 := by
  have hs : t - 1 + 1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t - 1) 1
  rw [hs] at he
  have hcan : Canonical (step (orbit n (t - 1))) e N := by
    change Canonical (orbit (orbit n (t - 1)) 1) e N
    rw [← he]
    exact htarget
  obtain ⟨d, W, hd⟩ := canonical_exists (orbit n (t - 1)) (orbit_positive n hn _)
  exact canonical_output_fourth_le_nine (orbit n (t - 1)) d e W N hd hcan
    hN h0 h1 h2

#print axioms overflow_fourth_le_nine
#print axioms output_fourth_le_nine
#print axioms canonical_output_fourth_le_nine
#print axioms numeric_after_one_fourth_le_nine

end P196.Actual196NongrowthAdjacency.SuccessorPrefix1716
