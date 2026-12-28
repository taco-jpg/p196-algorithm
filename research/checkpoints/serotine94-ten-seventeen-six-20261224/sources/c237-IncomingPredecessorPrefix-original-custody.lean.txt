import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
A predecessor obstruction for the same complete canonical decimal number.
Every actual output of width at least three with outer pair coefficient one
has second coefficient at most its third coefficient plus two.
The third position may be the appended overflow digit; no extra width is
silently assumed. Existing representation uniqueness and the existing
nongrowth outer-coefficient obstruction are reused.
-/
namespace P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem overflow_outer_one_next_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 1) :
    nextColumns q L 1 ≤ nextColumns q L 2 + 2 := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0pos := ha.2.1
  have hq0bound := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  have hidx : L-1-1 = L-2 := by omega
  rw [hidx] at ht1 hd1
  change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
  rw [hq0] at hd0
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  have hdelay0 : extended q L (L-1) = carry q (L-1) := by omega
  rw [hc1, hdelay0] at he1
  have he2 : nextColumns q L 2 =
      extended q L 2 + extended q L (L-2) := by
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    rw [show L+1-1-2 = L-2 by omega]
  rw [he2]
  omega

theorem output_outer_one_next_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) :
    nextColumns q L 1 ≤ nextColumns q L 2 + 2 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
    omega
  · have hg : carry q L = 1 := by omega
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
    exact overflow_outer_one_next_bound q L ha (by omega) hg h0

/-- The representation of the actual successor is unique on every physical
column. No independently chosen inverse or unbound coefficient word enters. -/
theorem canonical_output_outer_one_next_bound
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1) :
    columnSum e N 1 ≤ columnSum e N 2 + 2 := by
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
  have hb := output_outer_one_next_bound q W ha (by omega) hzero
  rw [hagree 1 (by omega), hagree 2 (by omega)] at hb
  exact hb

theorem canonical_small_prefix_impossible
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1)
    (hfirst : 6 ≤ columnSum e N 1) (hsecond : columnSum e N 2 ≤ 3) :
    False := by
  have hb := canonical_output_outer_one_next_bound n d e W N hsource htarget hN h0
  omega

theorem numeric_one_step_small_prefix_impossible
    (n : Nat) (hn : 0 < n) (e : Nat → Nat) (N : Nat)
    (htarget : Canonical (step n) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1)
    (hfirst : 6 ≤ columnSum e N 1) (hsecond : columnSum e N 2 ≤ 3) :
    False := by
  obtain ⟨d, W, hsource⟩ := canonical_exists n hn
  exact canonical_small_prefix_impossible n d e W N hsource htarget
    hN h0 hfirst hsecond

theorem numeric_after_one_small_prefix_impossible
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L)
    (hL : 3 ≤ L) (h0 : columnSum d L 0 = 1)
    (hfirst : 6 ≤ columnSum d L 1) (hsecond : columnSum d L 2 ≤ 3) :
    False := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-1)) 1) d L := by
    rw [← he]
    exact hd
  exact numeric_one_step_small_prefix_impossible (orbit n (t-1))
    (orbit_positive n hn _) d L hcan hL h0 hfirst hsecond

#print axioms overflow_outer_one_next_bound
#print axioms output_outer_one_next_bound
#print axioms canonical_output_outer_one_next_bound
#print axioms canonical_small_prefix_impossible
#print axioms numeric_one_step_small_prefix_impossible
#print axioms numeric_after_one_small_prefix_impossible
end P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix
