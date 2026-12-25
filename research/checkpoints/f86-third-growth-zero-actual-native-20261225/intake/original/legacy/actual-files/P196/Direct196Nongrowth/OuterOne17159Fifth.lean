import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Conditional fifth-coefficient rigidity for a genuine successor beginning
(1,7,15,9). The actual source, recursive carries, symmetry, center parity,
and finite widths are retained. This checkpoint is source-only and has not
been compiled. It makes no occurrence, branch-exclusion, or P196 claim. -/
namespace P196.Direct196Nongrowth.OuterOne17159Fifth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_width_ge_eight (p : Nat → Nat) (N : Nat)
    (ha : Admissible N p) (hN : 4 ≤ N)
    (h0 : p 0 = 1) (h1 : p 1 = 7) (h2 : p 2 = 15) (h3 : p 3 = 9) :
    8 ≤ N := by
  by_cases hwide : 8 ≤ N
  · exact hwide
  · have hcases : N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 := by omega
    rcases hcases with hfour | hfive | hsix | hseven
    · have hs := ha.2.2.2.1 0 (by omega)
      have he : p 0 = p 3 := by simpa only [hfour] using hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : p 1 = p 3 := by simpa only [hfive] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have he : p 2 = p 3 := by simpa only [hsix] using hs
      omega
    · have hp : p 3 % 2 = 0 :=
        ha.2.2.2.2 3 (by omega) (by omega)
      rw [h3] at hp
      omega

/-- Every equation describes the same supplied finite source q. The three
alternatives retain the actual second low digit and both carry directions. -/
theorem prefix_17159_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 15) (h3 : nextColumns q L 3 = 9) :
    carry q L = 1 ∧ 7 ≤ L ∧ q 0 = 10 ∧ carry q 1 = 1 ∧
      ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 ∧
          extended q L 2 = 9 ∧ q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-3) = 0) ∨
        (q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 ∧
          extended q L 2 = 8 ∧ q 2 = 18 ∧ carry q 3 = 1) ∨
        (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-2) = 1 ∧
          extended q L 2 = 9 ∧ q 2 = 18 ∧ carry q 3 = 1)) ∧
      ((q 3 = 0 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
        (q 3 = 9 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1 ∧ carry q (L-4) = 1)) ∧
      extended q L (L-4) ≤ 1 ∧ nextColumns q L 4 ≤ 10 := by
  have hwide := prefix_width_ge_eight (nextColumns q L) (nextWidth q L)
    (NormalizationBridge.admissible_next q L ha) hN h0 h1 h2 h3
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry q L = 1 := by
    by_cases hz : carry q L = 0
    · have ho := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
      omega
    · omega
  have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
  have hL : 7 ≤ L := by omega
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0pos := ha.2.1
  have hq0b := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have hq3b := ha.2.2.1 3 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hidx1 : L-1-1 = L-2 := by omega
  have hidx2 : L-1-2 = L-3 := by omega
  have hidx3 : L-1-3 = L-4 := by omega
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have ht3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  rw [hidx1] at ht1
  rw [hidx2] at ht2
  rw [hidx3] at ht3
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
  rw [hq0] at hd0
  have hdelay0 : extended q L (L-1) = carry q (L-1) := by omega
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  rw [hidx1] at hd1
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [h1, hc1, hdelay0] at he1
  have hq1cases : q 1 = 6 ∨ q 1 = 15 := by
    by_cases hz : carry q (L-1) = 0
    · left
      omega
    · right
      omega
  have hu_eq : extended q L 2 = (q 2 + carry q 2) % 10 := by
    simp only [extended, if_pos (show 2 < L by omega), output]
  have hu_bound : extended q L 2 ≤ 9 := by
    rw [hu_eq]
    omega
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  rw [h2, ← hu_eq, hd1] at he2
  have hcases :
      (q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 ∧
        extended q L 2 = 9 ∧ q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-3) = 0) ∨
      (q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 ∧
        extended q L 2 = 8 ∧ q 2 = 18 ∧ carry q 3 = 1) ∨
      (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-2) = 1 ∧
        extended q L 2 = 9 ∧ q 2 = 18 ∧ carry q 3 = 1) := by
    rcases hq1cases with hx | hx
    · have hc2 : carry q 2 = 0 := by
        change (q 1 + carry q 1) / 10 = 0
        rw [hx, hc1]
      have hbackcases : carry q (L-2) = 0 ∨ carry q (L-2) = 1 := by omega
      rcases hbackcases with hback | hback
      · left
        have hu : extended q L 2 = 9 := by
          rw [hx, hback] at he2
          omega
        have hq2 : q 2 = 9 := by omega
        have hc3 : carry q 3 = 0 := by
          change (q 2 + carry q 2) / 10 = 0
          rw [hq2, hc2]
        have hback3 : carry q (L-3) = 0 := by
          rw [hback, hq2] at ht2
          omega
        exact ⟨hx, hc2, hback, hu, hq2, hc3, hback3⟩
      · right
        left
        have hu : extended q L 2 = 8 := by
          rw [hx, hback] at he2
          omega
        have hq2 : q 2 = 18 := by omega
        have hc3 : carry q 3 = 1 := by
          change (q 2 + carry q 2) / 10 = 1
          rw [hq2, hc2]
        exact ⟨hx, hc2, hback, hu, hq2, hc3⟩
    · right
      right
      have hc2 : carry q 2 = 1 := by
        change (q 1 + carry q 1) / 10 = 1
        rw [hx, hc1]
      have hback : carry q (L-2) = 1 := by
        rw [hx] at he2
        omega
      have hu : extended q L 2 = 9 := by
        rw [hx, hback] at he2
        omega
      have hq2 : q 2 = 18 := by omega
      have hc3 : carry q 3 = 1 := by
        change (q 2 + carry q 2) / 10 = 1
        rw [hq2, hc2]
      exact ⟨hx, hc2, hback, hu, hq2, hc3⟩
  have hthird :
      (q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-3) = 0) ∨
      (q 2 = 18 ∧ carry q 3 = 1) := by
    rcases hcases with ha | hb | hc
    · rcases ha with ⟨_, _, _, _, hq2, hc3, hback3⟩
      exact Or.inl ⟨hq2, hc3, hback3⟩
    · rcases hb with ⟨_, _, _, _, hq2, hc3⟩
      exact Or.inr ⟨hq2, hc3⟩
    · rcases hc with ⟨_, _, _, _, hq2, hc3⟩
      exact Or.inr ⟨hq2, hc3⟩
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  rw [hidx2] at hd2
  change extended q L (L-3) = (q 2 + carry q (L-3)) % 10 at hd2
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  rw [h3, hd2] at he3
  have htail :
      (q 3 = 0 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
      (q 3 = 9 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1 ∧ carry q (L-4) = 1) := by
    rcases hthird with hcase9 | hcase18
    · rcases hcase9 with ⟨hq2, hc3, hback3⟩
      have hq3 : q 3 = 0 := by
        rw [hq2, hc3, hback3] at he3
        rw [hback3] at ht3
        omega
      have hc4 : carry q 4 = 0 := by
        change (q 3 + carry q 3) / 10 = 0
        rw [hq3, hc3]
      exact Or.inl ⟨hq3, hc4, hback3⟩
    · rcases hcase18 with ⟨hq2, hc3⟩
      have hbackcases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega
      rcases hbackcases with hback3 | hback3
      · have hq3 : q 3 = 0 := by
          rw [hq2, hc3, hback3] at he3
          rw [hback3] at ht3
          omega
        have hc4 : carry q 4 = 0 := by
          change (q 3 + carry q 3) / 10 = 0
          rw [hq3, hc3]
        exact Or.inl ⟨hq3, hc4, hback3⟩
      · have hq3 : q 3 = 9 := by
          rw [hq2, hc3, hback3] at he3
          omega
        have hc4 : carry q 4 = 1 := by
          change (q 3 + carry q 3) / 10 = 1
          rw [hq3, hc3]
        have hback4 : carry q (L-4) = 1 := by
          rw [hback3, hq3] at ht3
          omega
        exact Or.inr ⟨hq3, hc4, hback3, hback4⟩
  have hd3 := folded_delay_update q L 3 (by omega) ha.2.2.2.1
  rw [hidx3] at hd3
  change extended q L (L-4) = (q 3 + carry q (L-4)) % 10 at hd3
  have hdelay : extended q L (L-4) ≤ 1 := by
    rcases htail with hzero | hnine
    · rcases hzero with ⟨hq3, _, _⟩
      rw [hq3] at hd3
      omega
    · rcases hnine with ⟨hq3, _, _, hback4⟩
      rw [hq3, hback4] at hd3
      omega
  have he4 := folded_emission_overflow q L 4 (by omega) hg
  have hmod : (q 4 + carry q 4) % 10 ≤ 9 := by omega
  have hfifth : nextColumns q L 4 ≤ 10 := by omega
  exact ⟨hg, hL, hq0, hc1, hcases, htail, hdelay, hfifth⟩

theorem output_prefix_17159_fifth_le_ten (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 15) (h3 : nextColumns q L 3 = 9) :
    8 ≤ nextWidth q L ∧ nextColumns q L 4 ≤ 10 := by
  obtain ⟨hg, hL, _, _, _, _, _, hfifth⟩ :=
    prefix_17159_source q L ha hN h0 h1 h2 h3
  have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
  exact ⟨by omega, hfifth⟩

theorem canonical_prefix_17159_fifth_le_ten
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 4 ≤ N) (h0 : columnSum e N 0 = 1) (h1 : columnSum e N 1 = 7)
    (h2 : columnSum e N 2 = 15) (h3 : columnSum e N 3 = 9) :
    8 ≤ N ∧ columnSum e N 4 ≤ 10 := by
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f, hf, hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q W) N hf htarget
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hz : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega), h0]
  have hone : nextColumns q W 1 = 7 := by rw [hagree 1 (by omega), h1]
  have htwo : nextColumns q W 2 = 15 := by rw [hagree 2 (by omega), h2]
  have hthree : nextColumns q W 3 = 9 := by rw [hagree 3 (by omega), h3]
  have hs := output_prefix_17159_fifth_le_ten q W ha (by omega) hz hone htwo hthree
  have hwide : 8 ≤ N := by omega
  refine ⟨hwide, ?_⟩
  rw [← hagree 4 (by omega)]
  exact hs.2

theorem numeric_after_one_prefix_17159_fifth_le_ten
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 9) :
    8 ≤ L ∧ columnSum d L 4 ≤ 10 := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  obtain ⟨e, W, hsource⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← he]
    exact hd
  exact canonical_prefix_17159_fifth_le_ten (orbit n (t-1)) e d W L
    hsource htarget hL h0 h1 h2 h3

theorem actual196_prefix_17159_fifth_le_ten
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 9) :
    8 ≤ L ∧ columnSum d L 4 ≤ 10 :=
  numeric_after_one_prefix_17159_fifth_le_ten 196 t (by decide) ht d L hd hL h0 h1 h2 h3

#print axioms prefix_17159_source
#print axioms output_prefix_17159_fifth_le_ten
#print axioms canonical_prefix_17159_fifth_le_ten
#print axioms numeric_after_one_prefix_17159_fifth_le_ten
#print axioms actual196_prefix_17159_fifth_le_ten
end P196.Direct196Nongrowth.OuterOne17159Fifth
