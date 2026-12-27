import P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor

/-!
SOURCE_ONLY_UNCOMPILED.
The fixed new mod99-compatible X word has no admissible predecessor
at either possible width, even after allowing every canonical digit split.
The proof uses the first-six supplier and actual column equations6/7/8.
The complete whole-word DATA scan is provenance, not a Lean proof premise.
No exclusion of all group3 words or actual196 reachability result is asserted.
-/
namespace P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem low_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)

private theorem g_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L (i-1)) =
      q i + q (i-1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L - i + 1 = L - (i-1) := by omega
  simpa only [backCarry, hind] using he

private theorem g_emission (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :
    nextColumns q L i = output q i + backOutput q L (i-1) := by
  have he := folded_emission_overflow q L i hi hg
  have hm : L-i < L := by omega
  have hind : L-1-(i-1) = L-i := by omega
  simpa only [output, backOutput, extended, if_pos hm, hind] using he

/- These column6–8 and branch arithmetic lemmas see only scalar Nat parameters. -/
private theorem scalar_ng6 (s0 s1 s2 s3 s4 s5 : Nat)
    (_h0 : s0 ≤ 1)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 18)
    (_h3 : 10 * s0 ≤ s2 + s3 ∧ s2 + s3 ≤ 10 * s0 + 9)
    (_h4 : 10 * s4 ≤ s2 + s1 ∧ s2 + s1 ≤ 10 * s4 + 9)
    (_h5 : s5 + 10 * (s0 + s4) = 2 * s2 + s3 + s1)
    (_h6 : s3 = 0)
    (_h7 : s4 = 1)
    (_h8 : s5 = 13) :
    s2 = 16 ∧ s0 = 1 ∧ s1 = 1 := by
  omega

private theorem scalar_ng7 (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 1)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 18)
    (_h3 : 10 * s0 ≤ s2 + s3 ∧ s2 + s3 ≤ 10 * s0 + 9)
    (_h4 : 10 * s4 ≤ s2 + s1 ∧ s2 + s1 ≤ 10 * s4 + 9)
    (_h5 : s5 + 10 * (s0 + s4) = 2 * s2 + s3 + s1)
    (_h6 : s3 = 1)
    (_h7 : s4 = 1)
    (_h8 : s5 = 5)
    (_h9 : s6 = 16) :
    s2 = 12 ∧ s0 = 1 ∧ s1 = 0 := by
  omega

private theorem scalar_ng8 (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 1)
    (_h1 : s1 ≤ 1)
    (_h2 : 10 * s0 ≤ s2 + s3 ∧ s2 + s3 ≤ 10 * s0 + 9)
    (_h3 : s4 + 10 * (s0 + s5) = 2 * s2 + s3 + s1)
    (_h4 : s3 = 1)
    (_h5 : s5 = 0)
    (_h6 : s6 = 12) :
    0 < s4 := by
  omega

private theorem scalar_g6 (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (_h0 : s0 ≤ 1)
    (_h1 : s1 ≤ 1)
    (_h2 : 10 * s2 ≤ s3 + s1 ∧ s3 + s1 ≤ 10 * s2 + 9)
    (_h3 : s4 + 10 * (s0 + s5) = s3 + s6 + s7 + s2)
    (_h4 : s6 = 9)
    (_h5 : s7 = 1)
    (_h6 : s5 = 0)
    (_h7 : s2 = 0)
    (_h8 : s4 = 13)
    (_h9 : 10 * s0 ≤ s3 + s7 ∧ s3 + s7 ≤ 10 * s0 + 9) :
    s3 = 3 ∧ s0 = 0 := by
  omega

private theorem scalar_g7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Nat)
    (_h0 : s0 ≤ 1)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : s3 + 10 * (s0 + s4) = s5 + s6 + s7 + s1)
    (_h4 : s8 + 10 * s1 = s5 + s2)
    (_h5 : s6 = 3)
    (_h6 : s7 = 0)
    (_h7 : s4 = 0)
    (_h8 : s3 = 5) :
    0 < s8 := by
  have h0 : s0 = 0 ∨ s0 = 1 := by omega
  have h1 : s1 = 0 ∨ s1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega

private theorem scalar_g8 (s0 s1 s2 : Nat)
    (_h0 : s0 = s1 + s2)
    (_h1 : 0 < s2) :
    0 < s0 := by
  omega

private theorem scalar_carry_one (s0 : Nat)
    (_h0 : s0 ≤ 1)
    (_h1 : ¬ s0 = 0) :
    s0 = 1 := by
  omega

private theorem scalar_ninth_false (s0 : Nat)
    (_h0 : 0 < s0)
    (_h1 : s0 = 0) :
    False := by
  omega

private theorem scalar_width29 (s0 : Nat)
    (_h0 : s0 = 29) :
    9 ≤ s0 := by
  omega

private theorem scalar_width28 (s0 : Nat)
    (_h0 : s0+1 = 29) :
    9 ≤ s0 := by
  omega

private theorem ng_ninth_positive
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 9 ≤ L)
    (hg : carry q L = 0)
    (hLow6 : carry q 6 = 0) (hBack6 : backCarry q L 6 = 1)
    (hNext6 : nextColumns q L 6 = 13)
    (hNext7 : nextColumns q L 7 = 5) :
    0 < nextColumns q L 8 := by
  have hl7 := low_bit q L 7 ha (Nat.le_trans (by decide : 7 ≤ 9) hL)
  have hb7 := back_bit q L 7 ha
  have hq6 : q 6 ≤ 18 := ha.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL)
  have hf6 := low_bounds q 6
  change 10 * carry q 7 ≤ q 6 + carry q 6 ∧
    q 6 + carry q 6 ≤ 10 * carry q 7 + 9 at hf6
  have hb6 := back_bounds q L 6 ha (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL)
  change 10 * backCarry q L 6 ≤ q 6 + backCarry q L 7 ∧
    q 6 + backCarry q L 7 ≤ 10 * backCarry q L 6 + 9 at hb6
  have he6 := ng_relation q L 6 ha (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL) hg
  change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
    2 * q 6 + carry q 6 + backCarry q L 7 at he6
  have hs6 : q 6 = 16 ∧ carry q 7 = 1 ∧ backCarry q L 7 = 1 := by
    exact scalar_ng6 (carry q 7) (backCarry q L 7) (q 6) (carry q 6) (backCarry q L 6) (nextColumns q L 6)
      hl7 hb7 hq6 hf6 hb6 he6 hLow6 hBack6 hNext6
  rcases hs6 with ⟨hqSix, hLow7, hBack7⟩
  have hl8 := low_bit q L 8 ha (Nat.le_trans (by decide : 8 ≤ 9) hL)
  have hb8 := back_bit q L 8 ha
  have hq7 : q 7 ≤ 18 := ha.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL)
  have hf7 := low_bounds q 7
  change 10 * carry q 8 ≤ q 7 + carry q 7 ∧
    q 7 + carry q 7 ≤ 10 * carry q 8 + 9 at hf7
  have hb7f := back_bounds q L 7 ha (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL)
  change 10 * backCarry q L 7 ≤ q 7 + backCarry q L 8 ∧
    q 7 + backCarry q L 8 ≤ 10 * backCarry q L 7 + 9 at hb7f
  have he7 := ng_relation q L 7 ha (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hg
  change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) =
    2 * q 7 + carry q 7 + backCarry q L 8 at he7
  have hs7 : q 7 = 12 ∧ carry q 8 = 1 ∧ backCarry q L 8 = 0 := by
    exact scalar_ng7 (carry q 8) (backCarry q L 8) (q 7) (carry q 7) (backCarry q L 7) (nextColumns q L 7) (q 6)
      hl8 hb8 hq7 hf7 hb7f he7 hLow7 hBack7 hNext7 hqSix
  rcases hs7 with ⟨hqSeven, hLow8, hBack8⟩
  have hl9 := low_bit q L 9 ha (Nat.le_trans (by decide : 9 ≤ 9) hL)
  have hb9 := back_bit q L 9 ha
  have hf8 := low_bounds q 8
  change 10 * carry q 9 ≤ q 8 + carry q 8 ∧
    q 8 + carry q 8 ≤ 10 * carry q 9 + 9 at hf8
  have he8 := ng_relation q L 8 ha (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hg
  change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 8) =
    2 * q 8 + carry q 8 + backCarry q L 9 at he8
  exact scalar_ng8 (carry q 9) (backCarry q L 9) (q 8) (carry q 8) (nextColumns q L 8) (backCarry q L 8) (q 7)
    hl9 hb9 hf8 he8 hLow8 hBack8 hqSeven

private theorem g_ninth_positive
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 9 ≤ L)
    (hg : carry q L = 1)
    (hQ5 : q 5 = 9) (hLow6 : carry q 6 = 1)
    (hBack5 : backCarry q L 5 = 0) (hBack6 : backCarry q L 6 = 0)
    (hNext6 : nextColumns q L 6 = 13)
    (hNext7 : nextColumns q L 7 = 5) :
    0 < nextColumns q L 8 := by
  have hl7 := low_bit q L 7 ha (Nat.le_trans (by decide : 7 ≤ 9) hL)
  have hb7 := back_bit q L 7 ha
  have hf6 := low_bounds q 6
  change 10 * carry q 7 ≤ q 6 + carry q 6 ∧
    q 6 + carry q 6 ≤ 10 * carry q 7 + 9 at hf6
  have hb6 := back_bounds q L 6 ha (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL)
  change 10 * backCarry q L 6 ≤ q 6 + backCarry q L 7 ∧
    q 6 + backCarry q L 7 ≤ 10 * backCarry q L 6 + 9 at hb6
  have he6 := g_relation q L 6 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL) hg
  change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
    q 6 + q 5 + carry q 6 + backCarry q L 6 at he6
  have hs6 : q 6 = 3 ∧ carry q 7 = 0 := by
    exact scalar_g6 (carry q 7) (backCarry q L 7) (backCarry q L 6) (q 6) (nextColumns q L 6) (backCarry q L 5) (q 5) (carry q 6)
      hl7 hb7 hb6 he6 hQ5 hLow6 hBack5 hBack6 hNext6 hf6
  rcases hs6 with ⟨hqSix, hLow7⟩
  have hl8 := low_bit q L 8 ha (Nat.le_trans (by decide : 8 ≤ 9) hL)
  have hb8 := back_bit q L 8 ha
  have he7 := g_relation q L 7 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hg
  change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
    q 7 + q 6 + carry q 7 + backCarry q L 7 at he7
  have hbOut7 := back_column_equation q L 7 ha.2.2.2.1 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL)
  change backOutput q L 7 + 10 * backCarry q L 7 =
    q 7 + backCarry q L 8 at hbOut7
  have hPositive : 0 < backOutput q L 7 := by
    exact scalar_g7 (carry q 8) (backCarry q L 7) (backCarry q L 8) (nextColumns q L 7) (backCarry q L 6) (q 7) (q 6) (carry q 7) (backOutput q L 7)
      hl8 hb7 hb8 he7 hbOut7 hqSix hLow7 hBack6 hNext7
  have he8 := g_emission q L 8 (by decide) (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hg
  change nextColumns q L 8 = output q 8 + backOutput q L 7 at he8
  exact scalar_g8 (nextColumns q L 8) (output q 8) (backOutput q L 7)
    he8 hPositive

private theorem positive_ninth
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 9 ≤ L)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,
      nextColumns q L 6,nextColumns q L 7] = [10,5,12,11,4,9,13,5]) :
    0 < nextColumns q L 8 := by
  have hp6 := congrArg (fun xs : List Nat =>
    [xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,xs[5]!]) hp
  change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
    nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] =
    [10,5,12,11,4,9] at hp6
  have hn6 := congrArg (fun xs : List Nat => xs[6]!) hp
  change nextColumns q L 6 = 13 at hn6
  have hn7 := congrArg (fun xs : List Nat => xs[7]!) hp
  change nextColumns q L 7 = 5 at hn7
  have hCarry := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hg : carry q L = 0
  · have hOld := nongrowing_predecessor_prefix q L ha (Nat.le_trans (by decide : 6 ≤ 9) hL) hg hp6
    have hLow6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.1
    change carry q 6 = 0 at hLow6
    have hBack6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.2
    change backCarry q L 6 = 1 at hBack6
    exact ng_ninth_positive q L ha hL hg hLow6 hBack6 hn6 hn7
  · have hgOne : carry q L = 1 := by
      exact scalar_carry_one (carry q L)
        hCarry hg
    have hOld := growing_predecessor_prefix q L ha (Nat.le_trans (by decide : 6 ≤ 9) hL) hgOne hp6
    have hQ5 := congrArg (fun xs : List Nat => xs[5]!) hOld.2.1
    change q 5 = 9 at hQ5
    have hLow6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.2.1
    change carry q 6 = 1 at hLow6
    have hBack5 := congrArg (fun xs : List Nat => xs[5]!) hOld.2.2.2.1
    change backCarry q L 5 = 0 at hBack5
    have hBack6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.2.2.1
    change backCarry q L 6 = 0 at hBack6
    exact g_ninth_positive q L ha hL hgOne hQ5 hLow6 hBack5 hBack6 hn6 hn7

theorem nine_column_prefix_impossible
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 9 ≤ L)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,
      nextColumns q L 6,nextColumns q L 7,nextColumns q L 8] =
      [10,5,12,11,4,9,13,5,0]) : False := by
  have hp8 := congrArg (fun xs : List Nat =>
    [xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,xs[5]!,xs[6]!,xs[7]!]) hp
  change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
    nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,
    nextColumns q L 6,nextColumns q L 7] = [10,5,12,11,4,9,13,5] at hp8
  have hn8 := congrArg (fun xs : List Nat => xs[8]!) hp
  change nextColumns q L 8 = 0 at hn8
  have hPositive := positive_ninth q L ha hL hp8
  exact scalar_ninth_false (nextColumns q L 8)
    hPositive hn8

theorem whole_x_word_no_folded_predecessor
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hWidth : nextWidth q L = 29)
    (hWord : (List.range 29).map (nextColumns q L) = [10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10]) : False := by
  have hL : 9 ≤ L := by
    by_cases hg : carry q L = 0
    · have hSize : L = 29 := by simpa only [nextWidth, hg, if_true] using hWidth
      exact scalar_width29 (L)
        hSize
    · have hSize : L+1 = 29 := by simpa only [nextWidth, hg, if_false] using hWidth
      exact scalar_width28 (L)
        hSize
  have hp9 := congrArg (fun xs : List Nat =>
    [xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,xs[5]!,xs[6]!,xs[7]!,xs[8]!]) hWord
  change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
    nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,
    nextColumns q L 6,nextColumns q L 7,nextColumns q L 8] =
    [10,5,12,11,4,9,13,5,0] at hp9
  exact nine_column_prefix_impossible q L ha hL hp9

theorem whole_x_word_no_numeric_predecessor
    : ¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧
      Canonical (Lychrel196.step n) e 29 ∧
      (List.range 29).map (columnSum e 29) = [10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10] := by
  rintro ⟨n, e, hn, he, hWord⟩
  obtain ⟨d, L, hc⟩ := canonical_exists n hn
  have ha : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨f, hf, hRep⟩ := representation_next n d (columnSum d L) L hc
    (fun _ _ => rfl)
  have hWidth : nextWidth (columnSum d L) L = 29 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (Lychrel196.step n) f (nextWidth (columnSum d L) L) hf).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (Lychrel196.step n) e 29 he)
  have hf29 : Canonical (Lychrel196.step n) f 29 := by
    simpa only [hWidth] using hf
  have hRep29 : ∀ i, i < 29 →
      columnSum f 29 i = nextColumns (columnSum d L) L i := by
    simpa only [hWidth] using hRep
  have hSame : ∀ i, i < 29 → columnSum f 29 i = columnSum e 29 i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums (Lychrel196.step n)
      (Lychrel196.step n) f e 29 hf29 he).mp rfl
  have hNext : ∀ i, i < 29 →
      nextColumns (columnSum d L) L i = columnSum e 29 i := by
    intro i hi
    exact (hRep29 i hi).symm.trans (hSame i hi)
  have hMap : (List.range 29).map (nextColumns (columnSum d L) L) =
      (List.range 29).map (columnSum e 29) := by
    change [nextColumns (columnSum d L) L 0,nextColumns (columnSum d L) L 1,nextColumns (columnSum d L) L 2,nextColumns (columnSum d L) L 3,nextColumns (columnSum d L) L 4,nextColumns (columnSum d L) L 5,nextColumns (columnSum d L) L 6,nextColumns (columnSum d L) L 7,nextColumns (columnSum d L) L 8,nextColumns (columnSum d L) L 9,nextColumns (columnSum d L) L 10,nextColumns (columnSum d L) L 11,nextColumns (columnSum d L) L 12,nextColumns (columnSum d L) L 13,nextColumns (columnSum d L) L 14,nextColumns (columnSum d L) L 15,nextColumns (columnSum d L) L 16,nextColumns (columnSum d L) L 17,nextColumns (columnSum d L) L 18,nextColumns (columnSum d L) L 19,nextColumns (columnSum d L) L 20,nextColumns (columnSum d L) L 21,nextColumns (columnSum d L) L 22,nextColumns (columnSum d L) L 23,nextColumns (columnSum d L) L 24,nextColumns (columnSum d L) L 25,nextColumns (columnSum d L) L 26,nextColumns (columnSum d L) L 27,nextColumns (columnSum d L) L 28] =
      [columnSum e 29 0,columnSum e 29 1,columnSum e 29 2,columnSum e 29 3,columnSum e 29 4,columnSum e 29 5,columnSum e 29 6,columnSum e 29 7,columnSum e 29 8,columnSum e 29 9,columnSum e 29 10,columnSum e 29 11,columnSum e 29 12,columnSum e 29 13,columnSum e 29 14,columnSum e 29 15,columnSum e 29 16,columnSum e 29 17,columnSum e 29 18,columnSum e 29 19,columnSum e 29 20,columnSum e 29 21,columnSum e 29 22,columnSum e 29 23,columnSum e 29 24,columnSum e 29 25,columnSum e 29 26,columnSum e 29 27,columnSum e 29 28]
    rw [hNext 0 (by decide),hNext 1 (by decide),hNext 2 (by decide),hNext 3 (by decide),hNext 4 (by decide),hNext 5 (by decide),hNext 6 (by decide),hNext 7 (by decide),hNext 8 (by decide),hNext 9 (by decide),hNext 10 (by decide),hNext 11 (by decide),hNext 12 (by decide),hNext 13 (by decide),hNext 14 (by decide),hNext 15 (by decide),hNext 16 (by decide),hNext 17 (by decide),hNext 18 (by decide),hNext 19 (by decide),hNext 20 (by decide),hNext 21 (by decide),hNext 22 (by decide),hNext 23 (by decide),hNext 24 (by decide),hNext 25 (by decide),hNext 26 (by decide),hNext 27 (by decide),hNext 28 (by decide)]
  exact whole_x_word_no_folded_predecessor (columnSum d L) L ha hWidth
    (hMap.trans hWord)

#print axioms nine_column_prefix_impossible
#print axioms whole_x_word_no_folded_predecessor
#print axioms whole_x_word_no_numeric_predecessor
end P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction
