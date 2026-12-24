import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
An actual positive decimal successor with pair prefix (1,6,4,10) has
its next pair coefficient at most ten. The argument retains the original
predecessor width, including the case where the fifth output position is
the appended overflow digit. This is source-only until its own strict
compile, same-object official replay, and imported endpoint audit pass.
-/
namespace P196.Actual196NongrowthAdjacency.SuccessorPrefix16410
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem overflow_prefix_next_le_ten (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 4) (h3 : nextColumns q L 3 = 10) :
    nextColumns q L 4 ≤ 10 := by
  obtain ⟨hq0, hq1cases, hdelay⟩ :=
    DecimalPrefixObstruction.overflow_one_six_forces_large_delay
      q L ha (by omega) hg h0 h1
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have hq3b := ha.2.2.1 3 (by omega)
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  rw [show L-1-1 = L-2 by omega] at hd1
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  have hq1 : q 1 = 14 := by
    rcases hq1cases with hfive | hfourteen
    · rw [h2] at he2
      omega
    · exact hfourteen
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hc2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hc1]
  rw [hq1] at hd1
  rw [h2, hc2] at he2
  have hh2 : carry q (L-2) = 0 := by omega
  have hq2 : q 2 = 9 := by omega
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L-1-2 = L-3 by omega] at ht2
  have hh3 : carry q (L-3) = 0 := by omega
  have hc3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hc2]
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  rw [show L-1-2 = L-3 by omega] at hd2
  change extended q L (L-3) = (q 2 + carry q (L-3)) % 10 at hd2
  have hdelay3 : extended q L (L-3) = 9 := by omega
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  rw [h3, hc3, hdelay3] at he3
  have ht3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  rw [show L-1-3 = L-4 by omega] at ht3
  have hq3 : q 3 = 0 := by omega
  have hd3 := folded_delay_update q L 3 (by omega) ha.2.2.2.1
  rw [show L-1-3 = L-4 by omega] at hd3
  change extended q L (L-4) = (q 3 + carry q (L-4)) % 10 at hd3
  have hdelay4 : extended q L (L-4) ≤ 1 := by omega
  have hlow4 : extended q L 4 ≤ 9 := by
    unfold extended
    split
    · exact DecimalDigits.output_bounded q 4
    · omega
  have he4 : nextColumns q L 4 =
      extended q L 4 + extended q L (L-4) := by
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    rw [show L+1-1-4 = L-4 by omega]
  omega

theorem output_prefix_next_le_ten (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 5 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 4) (h3 : nextColumns q L 3 = 10) :
    nextColumns q L 4 ≤ 10 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
    omega
  · have hg : carry q L = 1 := by omega
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
    exact overflow_prefix_next_le_ten q L ha (by omega) hg h0 h1 h2 h3

theorem canonical_output_prefix_next_le_ten
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 5 ≤ N) (h0 : columnSum e N 0 = 1)
    (h1 : columnSum e N 1 = 6) (h2 : columnSum e N 2 = 4)
    (h3 : columnSum e N 3 = 10) : columnSum e N 4 ≤ 10 := by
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
  have hone : nextColumns q W 1 = 6 := by rw [hagree 1 (by omega), h1]
  have htwo : nextColumns q W 2 = 4 := by rw [hagree 2 (by omega), h2]
  have hthree : nextColumns q W 3 = 10 := by rw [hagree 3 (by omega), h3]
  have hb := output_prefix_next_le_ten q W ha (by omega) hzero hone htwo hthree
  rw [hagree 4 (by omega)] at hb
  exact hb

theorem numeric_one_step_prefix_next_le_ten
    (n : Nat) (hn : 0 < n) (e : Nat → Nat) (N : Nat)
    (htarget : Canonical (step n) e N) (hN : 5 ≤ N)
    (h0 : columnSum e N 0 = 1) (h1 : columnSum e N 1 = 6)
    (h2 : columnSum e N 2 = 4) (h3 : columnSum e N 3 = 10) :
    columnSum e N 4 ≤ 10 := by
  obtain ⟨d, W, hsource⟩ := canonical_exists n hn
  exact canonical_output_prefix_next_le_ten n d e W N hsource htarget
    hN h0 h1 h2 h3

theorem numeric_after_one_prefix_next_le_ten
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 6)
    (h2 : columnSum d L 2 = 4) (h3 : columnSum d L 3 = 10) :
    columnSum d L 4 ≤ 10 := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-1)) 1) d L := by
    rw [← he]
    exact hd
  exact numeric_one_step_prefix_next_le_ten (orbit n (t-1))
    (orbit_positive n hn _) d L hcan hL h0 h1 h2 h3

#print axioms overflow_prefix_next_le_ten
#print axioms output_prefix_next_le_ten
#print axioms canonical_output_prefix_next_le_ten
#print axioms numeric_one_step_prefix_next_le_ten
#print axioms numeric_after_one_prefix_next_le_ten
end P196.Actual196NongrowthAdjacency.SuccessorPrefix16410
