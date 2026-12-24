import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
Exact predecessor classification for the physical pair prefix (10,9,0,0).
The existing four-nongrowth zero-gap entry produces this prefix. This
module determines the immediately preceding actual clock and source.
It does not assert nonexistence: 55544 -> 100099 realizes the conclusion.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapPredecessor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Symmetry rules out the only short width left by the three-column prefix. -/
theorem zero_gap_width_ge_six (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hp : Prefix q L 10 9 0) (h3 : q 3 = 0) :
    6 ≤ L := by
  have hL := prefix_width_ge_five q L 10 9 0 ha hp (by decide) (by decide)
  by_cases h5 : L = 5
  · have hs := ha.2.2.2.1 1 (by omega)
    have he : q 1 = q 3 := by simpa only [h5] using hs
    have h1 := hp.2.2.1
    omega
  · omega

/-- Nongrowth would emit 10,9,0 from source 5,4,10. Its actual carries
then prohibit a second zero, irrespective of the rest of the word. -/
theorem no_nongrowth_zero_gap (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hc : carry q L = 0)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 0) (h3 : nextColumns q L 3 = 0) : False := by
  have inv0 := even_no_overflow_inverse q L 0 5 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) h0
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have ht3 := folded_carry_transition q L 3 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  have he3 := folded_emission_no_overflow q L 3 (by omega) ha.2.2.2.1 hc
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hq3 := ha.2.2.1 3 (by omega)
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [show L-1-2 = L-3 by omega] at ht2 he2
  rw [show L-1-3 = L-4 by omega] at ht3 he3
  have row1 : q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 := by omega
  have row2 : q 2 = 10 ∧ carry q 3 = 1 ∧ carry q (L-3) = 0 := by omega
  omega

/-- The unique first four source coefficients and physical boundary carries.
Every carry is computed from the same complete supplied source q. -/
theorem overflow_zero_gap_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hc : carry q L = 1)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 0) (h3 : nextColumns q L 3 = 0) :
    q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 10 ∧ q 3 = 9 ∧
    carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
    carry q (L-1) = 1 ∧ carry q (L-2) = 1 ∧
    carry q (L-3) = 0 ∧ carry q (L-4) = 0 := by
  have houter := next_column_overflow_outer q L ha.1 hc
  have hb0 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have ha1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hq3 := ha.2.2.1 3 (by omega)
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have ht3 := folded_carry_transition q L 3 (by omega) ha.2.2.2.1
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  have he1 := folded_emission_overflow q L 1 (by omega) hc
  have he2 := folded_emission_overflow q L 2 (by omega) hc
  have he3 := folded_emission_overflow q L 3 (by omega) hc
  rw [show L-1-1 = L-2 by omega] at ht1 hd1
  rw [show L-1-2 = L-3 by omega] at ht2 hd2
  rw [show L-1-3 = L-4 by omega] at ht3
  have row0 : q 0 = 9 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by
    simp only [Nat.sub_zero] at ht0 hd0
    omega
  have row1 : q 1 = 9 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 := by omega
  have row2a : q 2 = 10 ∧ carry q 3 = 1 := by omega
  have row3 : q 3 = 9 ∧ carry q 4 = 1 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = 0 := by omega
  exact ⟨row0.1, row1.1, row2a.1, row3.1, row0.2.1, row1.2.1,
    row2a.2, row3.2.1, row0.2.2, row1.2.2, row3.2.2.1, row3.2.2.2⟩

/-- Both actual clocks are covered. The source width is derived rather
than added as an assumption. -/
theorem zero_gap_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 10 9 0)
    (h3 : nextColumns q L 3 = 0) :
    5 ≤ L ∧ carry q L = 1 ∧ Prefix q L 9 9 10 ∧ q 3 = 9 := by
  have hn := zero_gap_width_ge_six (nextColumns q L) (nextWidth q L)
    (NormalizationBridge.admissible_next q L ha) hp h3
  have hL : 5 ≤ L := by
    unfold nextWidth at hn
    split at hn <;> omega
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 1 := by
    by_cases hz : carry q L = 0
    · exact False.elim (no_nongrowth_zero_gap q L ha (by omega) hz
        hp.2.1 hp.2.2.1 hp.2.2.2 h3)
    · omega
  have hi := overflow_zero_gap_inverse q L ha (by omega) hc
    hp.2.1 hp.2.2.1 hp.2.2.2 h3
  exact ⟨hL, hc, ⟨by omega, hi.1, hi.2.1, hi.2.2.1⟩, hi.2.2.2.1⟩

/-- The conclusion concerns the same source integer supplied by the caller.
Only physical columns are transported through canonical uniqueness. -/
theorem canonical_zero_gap_inverse
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hp : Prefix (columnSum e N) N 10 9 0)
    (h3 : columnSum e N 3 = 0) :
    5 ≤ W ∧ N = W+1 ∧ carry (columnSum d W) W = 1 ∧
    Prefix (columnSum d W) W 9 9 10 ∧ columnSum d W 3 = 9 := by
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  have he : Admissible N (columnSum e N) :=
    NormalizationBridge.canonical_admissible (step n) e N htarget
  have hN := zero_gap_width_ge_six (columnSum e N) N he hp h3
  obtain ⟨f, hf, hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree
    (step n) f e (nextWidth q W) N hf htarget
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix : Prefix (nextColumns q W) (nextWidth q W) 10 9 0 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hagree 0 (by omega)]; exact hp.2.1
    · rw [hagree 1 (by omega)]; exact hp.2.2.1
    · rw [hagree 2 (by omega)]; exact hp.2.2.2
  have hthird : nextColumns q W 3 = 0 := by rw [hagree 3 (by omega), h3]
  have hi := zero_gap_inverse q W ha hprefix hthird
  have hwidth : nextWidth q W = W+1 := by simp [nextWidth, hi.2.1]
  exact ⟨hi.1, by omega, hi.2.1, hi.2.2.1, hi.2.2.2⟩

/-- Every positive ordinary predecessor of the cylinder has this data;
the existential representation is only of that supplied predecessor. -/
theorem numeric_zero_gap_predecessor
    (n : Nat) (hn : 0 < n) (e : Nat → Nat) (N : Nat)
    (htarget : Canonical (step n) e N)
    (hp : Prefix (columnSum e N) N 10 9 0)
    (h3 : columnSum e N 3 = 0) :
    ∃ d W, Canonical n d W ∧ 5 ≤ W ∧ N = W+1 ∧
      carry (columnSum d W) W = 1 ∧
      Prefix (columnSum d W) W 9 9 10 ∧ columnSum d W 3 = 9 := by
  obtain ⟨d, W, hd⟩ := canonical_exists n hn
  exact ⟨d, W, hd, canonical_zero_gap_inverse n d e W N hd htarget hp h3⟩

/-- At every positive time, the original ordinary orbit supplies the
same earlier state; no fresh independent finite-word witness is used. -/
theorem orbit_zero_gap_predecessor
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (e : Nat → Nat) (N : Nat)
    (htarget : Canonical (orbit n t) e N)
    (hp : Prefix (columnSum e N) N 10 9 0)
    (h3 : columnSum e N 3 = 0) :
    ∃ d W, Canonical (orbit n (t-1)) d W ∧ 5 ≤ W ∧ N = W+1 ∧
      carry (columnSum d W) W = 1 ∧
      Prefix (columnSum d W) W 9 9 10 ∧ columnSum d W 3 = 9 := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-1)) 1) e N := by
    rw [← he]
    exact htarget
  exact numeric_zero_gap_predecessor (orbit n (t-1))
    (orbit_positive n hn _) e N hcan hp h3

#print axioms zero_gap_width_ge_six
#print axioms no_nongrowth_zero_gap
#print axioms overflow_zero_gap_inverse
#print axioms zero_gap_inverse
#print axioms canonical_zero_gap_inverse
#print axioms numeric_zero_gap_predecessor
#print axioms orbit_zero_gap_predecessor
end P196.Actual196NongrowthAdjacency.ZeroGapPredecessor
