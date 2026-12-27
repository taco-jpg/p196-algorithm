import P196.Foundations.LychrelDigitSums

/-! Source-only formalization of the saved three-row inverse prefix.
The original DATA is reused; no old rank/census producer is replayed.
The actual reflected carry bit at column2 remains correlated in the growing branch.
No actual196 occurrence or whole first-hit exclusion is asserted. -/
namespace P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor
open DecimalDigits FoldedDecimal DecimalZeroGap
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

/- Scalar arithmetic is proved before instantiation with recursive carry terms. -/
private theorem scalar_ng_hs0 (s0 s1 s2 s3 s4 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 10 + 10 * (s1 + s4) = 2 * s0 + s3 + s2)
    (_h6 : s3 = 0)
    (_h7 : s4 = 0) :
    s0 = 5 ∧ s1 = 0 ∧ s2 = 0 := by
  omega

private theorem scalar_ng_hs1 (s0 s1 s2 s3 s4 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 5 + 10 * (s1 + s4) = 2 * s0 + s3 + s2)
    (_h6 : s3 = 0)
    (_h7 : s4 = 0) :
    s0 = 2 ∧ s1 = 0 ∧ s2 = 1 := by
  omega

private theorem scalar_ng_hs2 (s0 s1 s2 s3 s4 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 12 + 10 * (s1 + s4) = 2 * s0 + s3 + s2)
    (_h6 : s3 = 0)
    (_h7 : s4 = 1) :
    s0 = 16 ∧ s1 = 1 ∧ s2 = 0 := by
  omega

private theorem scalar_ng_hs3 (s0 s1 s2 s3 s4 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 11 + 10 * (s1 + s4) = 2 * s0 + s3 + s2)
    (_h6 : s3 = 1)
    (_h7 : s4 = 0) :
    s0 = 5 ∧ s1 = 0 ∧ s2 = 0 := by
  omega

private theorem scalar_ng_hs4 (s0 s1 s2 s3 s4 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 4 + 10 * (s1 + s4) = 2 * s0 + s3 + s2)
    (_h6 : s3 = 0)
    (_h7 : s4 = 0) :
    s0 = 2 ∧ s1 = 0 ∧ s2 = 0 := by
  omega

private theorem scalar_ng_hs5 (s0 s1 s2 s3 s4 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 9 + 10 * (s1 + s4) = 2 * s0 + s3 + s2)
    (_h6 : s3 = 0)
    (_h7 : s4 = 0) :
    s0 = 4 ∧ s1 = 0 ∧ s2 = 1 := by
  omega

private theorem scalar_g_hs0 (s0 s1 s2 s3 s4 s5 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 10 + 10 * s1 = s0 + 1)
    (_h6 : s3 = 0)
    (_h7 : s4 = 1)
    (_h8 : s5 = 1) :
    s0 = 9 ∧ s1 = 0 ∧ s2 = 1 := by
  omega

private theorem scalar_g_hs1 (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 5 + 10 * (s1 + s5) = s0 + s6 + s3 + s4)
    (_h6 : s6 = 9)
    (_h7 : s3 = 0)
    (_h8 : s5 = 1)
    (_h9 : s4 = 1) :
    s0 = 15 ∧ s1 = 1 := by
  omega

private theorem scalar_g_hq2 (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : s3 ≤ 1)
    (_h4 : 10 * s1 ≤ s0 + s4 ∧ s0 + s4 ≤ 10 * s1 + 9)
    (_h5 : 10 * s2 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s2 + 9)
    (_h6 : 12 + 10 * (s1 + s5) = s0 + s6 + s4 + s2)
    (_h7 : s6 = 15)
    (_h8 : s4 = 1)
    (_h9 : s5 = 1) :
    s0 = 6 + 9 * s2 := by
  omega

private theorem scalar_g_hl3 (s0 s1 s2 s3 s4 s5 : Nat)
    (_h0 : 12 + 10 * (s0 + s1) = s2 + s3 + s4 + s5)
    (_h1 : s2 = 6 + 9 * s5)
    (_h2 : s3 = 15)
    (_h3 : s4 = 1)
    (_h4 : s1 = 1) :
    s0 = s5 := by
  omega

private theorem scalar_g_hq3param (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : s3 ≤ 1)
    (_h4 : s4 ≤ 1)
    (_h5 : 10 * s1 ≤ s0 + s5 ∧ s0 + s5 ≤ 10 * s1 + 9)
    (_h6 : 10 * s3 ≤ s0 + s4 ∧ s0 + s4 ≤ 10 * s3 + 9)
    (_h7 : 11 + 10 * (s1 + s2) = s0 + s6 + s5 + s3)
    (_h8 : s6 = 6 + 9 * s2)
    (_h9 : s5 = s2) :
    s0 = 5 + 9 * s3 := by
  omega

private theorem scalar_g_hl4param (s0 s1 s2 s3 s4 s5 : Nat)
    (_h0 : 11 + 10 * (s0 + s1) = s2 + s3 + s4 + s5)
    (_h1 : s2 = 5 + 9 * s5)
    (_h2 : s3 = 6 + 9 * s1)
    (_h3 : s4 = s1) :
    s0 = s5 := by
  omega

private theorem scalar_g_hs4 (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : s3 ≤ 1)
    (_h4 : s4 ≤ 1)
    (_h5 : 10 * s1 ≤ s0 + s5 ∧ s0 + s5 ≤ 10 * s1 + 9)
    (_h6 : 10 * s3 ≤ s0 + s4 ∧ s0 + s4 ≤ 10 * s3 + 9)
    (_h7 : 4 + 10 * (s1 + s2) = s0 + s6 + s5 + s3)
    (_h8 : s6 = 5 + 9 * s2)
    (_h9 : s5 = s2) :
    s0 = 9 ∧ s1 = 1 ∧ s2 = 1 ∧ s3 = 0 ∧ s4 = 0 := by
  have h1 : s1 = 0 ∨ s1 = 1 := by omega
  have h3 : s3 = 0 ∨ s3 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega

private theorem scalar_g_hq3 (s0 s1 : Nat)
    (_h0 : s0 = 5 + 9 * s1)
    (_h1 : s1 = 1) :
    s0 = 14 := by
  omega

private theorem scalar_g_hl4 (s0 s1 : Nat)
    (_h0 : s0 = s1)
    (_h1 : s1 = 1) :
    s0 = 1 := by
  omega

private theorem scalar_g_hs5 (s0 s1 s2 s3 s4 s5 s6 : Nat)
    (_h0 : s0 ≤ 18)
    (_h1 : s1 ≤ 1)
    (_h2 : s2 ≤ 1)
    (_h3 : 10 * s1 ≤ s0 + s3 ∧ s0 + s3 ≤ 10 * s1 + 9)
    (_h4 : 10 * s4 ≤ s0 + s2 ∧ s0 + s2 ≤ 10 * s4 + 9)
    (_h5 : 9 + 10 * (s1 + s5) = s0 + s6 + s3 + s4)
    (_h6 : s6 = 9)
    (_h7 : s3 = 1)
    (_h8 : s5 = 0)
    (_h9 : s4 = 0) :
    s0 = 9 ∧ s1 = 1 ∧ s2 = 0 := by
  omega

private theorem scalar_g_hDelayed (s0 s1 s2 s3 : Nat)
    (_h0 : s0 + 10 * s1 = s2 + s3)
    (_h1 : s2 = 9)
    (_h2 : s1 = 0)
    (_h3 : s3 = 0) :
    s0 = 9 := by
  omega

theorem nongrowing_predecessor_prefix
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L)
    (hg : carry q L = 0)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [10,5,12,11,4,9]) :
    [q 0,q 1,q 2,q 3,q 4,q 5] = [5,2,16,5,2,4] ∧
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,0,0,1,0,0,0] ∧
    [backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5,backCarry q L 6] = [0,0,1,0,0,0,1] := by
  rcases List.cons.inj hp with ⟨hn0, hp1⟩
  clear hp
  rcases List.cons.inj hp1 with ⟨hn1, hp2⟩
  clear hp1
  rcases List.cons.inj hp2 with ⟨hn2, hp3⟩
  clear hp2
  rcases List.cons.inj hp3 with ⟨hn3, hp4⟩
  clear hp3
  rcases List.cons.inj hp4 with ⟨hn4, hp5⟩
  clear hp4
  have hn5 := (List.cons.inj hp5).1
  clear hp5
  have hl0 : carry q 0 = 0 := rfl
  have hb0 : backCarry q L 0 = 0 := by simpa only [backCarry, Nat.sub_zero] using hg
  have hqBound0 : q 0 ≤ 18 := ha.2.2.1 0 (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL)
  have hlBound1 := low_bit q L 1 ha (Nat.le_trans (by decide : 1 ≤ 6) hL)
  have hbBound1 := back_bit q L 1 ha
  have hlFrame0 := low_bounds q 0
  change 10 * carry q 1 ≤ q 0 + carry q 0 ∧
    q 0 + carry q 0 ≤ 10 * carry q 1 + 9 at hlFrame0
  have hbFrame0 := back_bounds q L 0 ha (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL)
  change 10 * backCarry q L 0 ≤ q 0 + backCarry q L 1 ∧
    q 0 + backCarry q L 1 ≤ 10 * backCarry q L 0 + 9 at hbFrame0
  have he0 := ng_relation q L 0 ha (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL) hg
  change nextColumns q L 0 + 10 * (carry q 1 + backCarry q L 0) =
    2 * q 0 + carry q 0 + backCarry q L 1 at he0
  rw [hn0] at he0
  have hs0 : q 0 = 5 ∧ carry q 1 = 0 ∧ backCarry q L 1 = 0 := by 
    exact scalar_ng_hs0 (q 0) (carry q 1) (backCarry q L 1) (carry q 0) (backCarry q L 0)
      hqBound0 hlBound1 hbBound1 hlFrame0 hbFrame0 he0 hl0 hb0
  rcases hs0 with ⟨hq0, hl1, hb1⟩
  have hqBound1 : q 1 ≤ 18 := ha.2.2.1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL)
  have hlBound2 := low_bit q L 2 ha (Nat.le_trans (by decide : 2 ≤ 6) hL)
  have hbBound2 := back_bit q L 2 ha
  have hlFrame1 := low_bounds q 1
  change 10 * carry q 2 ≤ q 1 + carry q 1 ∧
    q 1 + carry q 1 ≤ 10 * carry q 2 + 9 at hlFrame1
  have hbFrame1 := back_bounds q L 1 ha (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL)
  change 10 * backCarry q L 1 ≤ q 1 + backCarry q L 2 ∧
    q 1 + backCarry q L 2 ≤ 10 * backCarry q L 1 + 9 at hbFrame1
  have he1 := ng_relation q L 1 ha (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL) hg
  change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 1) =
    2 * q 1 + carry q 1 + backCarry q L 2 at he1
  rw [hn1] at he1
  have hs1 : q 1 = 2 ∧ carry q 2 = 0 ∧ backCarry q L 2 = 1 := by 
    exact scalar_ng_hs1 (q 1) (carry q 2) (backCarry q L 2) (carry q 1) (backCarry q L 1)
      hqBound1 hlBound2 hbBound2 hlFrame1 hbFrame1 he1 hl1 hb1
  rcases hs1 with ⟨hq1, hl2, hb2⟩
  have hqBound2 : q 2 ≤ 18 := ha.2.2.1 2 (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL)
  have hlBound3 := low_bit q L 3 ha (Nat.le_trans (by decide : 3 ≤ 6) hL)
  have hbBound3 := back_bit q L 3 ha
  have hlFrame2 := low_bounds q 2
  change 10 * carry q 3 ≤ q 2 + carry q 2 ∧
    q 2 + carry q 2 ≤ 10 * carry q 3 + 9 at hlFrame2
  have hbFrame2 := back_bounds q L 2 ha (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL)
  change 10 * backCarry q L 2 ≤ q 2 + backCarry q L 3 ∧
    q 2 + backCarry q L 3 ≤ 10 * backCarry q L 2 + 9 at hbFrame2
  have he2 := ng_relation q L 2 ha (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL) hg
  change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 2) =
    2 * q 2 + carry q 2 + backCarry q L 3 at he2
  rw [hn2] at he2
  have hs2 : q 2 = 16 ∧ carry q 3 = 1 ∧ backCarry q L 3 = 0 := by 
    exact scalar_ng_hs2 (q 2) (carry q 3) (backCarry q L 3) (carry q 2) (backCarry q L 2)
      hqBound2 hlBound3 hbBound3 hlFrame2 hbFrame2 he2 hl2 hb2
  rcases hs2 with ⟨hq2, hl3, hb3⟩
  have hqBound3 : q 3 ≤ 18 := ha.2.2.1 3 (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL)
  have hlBound4 := low_bit q L 4 ha (Nat.le_trans (by decide : 4 ≤ 6) hL)
  have hbBound4 := back_bit q L 4 ha
  have hlFrame3 := low_bounds q 3
  change 10 * carry q 4 ≤ q 3 + carry q 3 ∧
    q 3 + carry q 3 ≤ 10 * carry q 4 + 9 at hlFrame3
  have hbFrame3 := back_bounds q L 3 ha (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL)
  change 10 * backCarry q L 3 ≤ q 3 + backCarry q L 4 ∧
    q 3 + backCarry q L 4 ≤ 10 * backCarry q L 3 + 9 at hbFrame3
  have he3 := ng_relation q L 3 ha (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL) hg
  change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 3) =
    2 * q 3 + carry q 3 + backCarry q L 4 at he3
  rw [hn3] at he3
  have hs3 : q 3 = 5 ∧ carry q 4 = 0 ∧ backCarry q L 4 = 0 := by 
    exact scalar_ng_hs3 (q 3) (carry q 4) (backCarry q L 4) (carry q 3) (backCarry q L 3)
      hqBound3 hlBound4 hbBound4 hlFrame3 hbFrame3 he3 hl3 hb3
  rcases hs3 with ⟨hq3, hl4, hb4⟩
  have hqBound4 : q 4 ≤ 18 := ha.2.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL)
  have hlBound5 := low_bit q L 5 ha (Nat.le_trans (by decide : 5 ≤ 6) hL)
  have hbBound5 := back_bit q L 5 ha
  have hlFrame4 := low_bounds q 4
  change 10 * carry q 5 ≤ q 4 + carry q 4 ∧
    q 4 + carry q 4 ≤ 10 * carry q 5 + 9 at hlFrame4
  have hbFrame4 := back_bounds q L 4 ha (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL)
  change 10 * backCarry q L 4 ≤ q 4 + backCarry q L 5 ∧
    q 4 + backCarry q L 5 ≤ 10 * backCarry q L 4 + 9 at hbFrame4
  have he4 := ng_relation q L 4 ha (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL) hg
  change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
    2 * q 4 + carry q 4 + backCarry q L 5 at he4
  rw [hn4] at he4
  have hs4 : q 4 = 2 ∧ carry q 5 = 0 ∧ backCarry q L 5 = 0 := by 
    exact scalar_ng_hs4 (q 4) (carry q 5) (backCarry q L 5) (carry q 4) (backCarry q L 4)
      hqBound4 hlBound5 hbBound5 hlFrame4 hbFrame4 he4 hl4 hb4
  rcases hs4 with ⟨hq4, hl5, hb5⟩
  have hqBound5 : q 5 ≤ 18 := ha.2.2.1 5 (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL)
  have hlBound6 := low_bit q L 6 ha (Nat.le_trans (by decide : 6 ≤ 6) hL)
  have hbBound6 := back_bit q L 6 ha
  have hlFrame5 := low_bounds q 5
  change 10 * carry q 6 ≤ q 5 + carry q 5 ∧
    q 5 + carry q 5 ≤ 10 * carry q 6 + 9 at hlFrame5
  have hbFrame5 := back_bounds q L 5 ha (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL)
  change 10 * backCarry q L 5 ≤ q 5 + backCarry q L 6 ∧
    q 5 + backCarry q L 6 ≤ 10 * backCarry q L 5 + 9 at hbFrame5
  have he5 := ng_relation q L 5 ha (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL) hg
  change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 5) =
    2 * q 5 + carry q 5 + backCarry q L 6 at he5
  rw [hn5] at he5
  have hs5 : q 5 = 4 ∧ carry q 6 = 0 ∧ backCarry q L 6 = 1 := by 
    exact scalar_ng_hs5 (q 5) (carry q 6) (backCarry q L 6) (carry q 5) (backCarry q L 5)
      hqBound5 hlBound6 hbBound6 hlFrame5 hbFrame5 he5 hl5 hb5
  rcases hs5 with ⟨hq5, hl6, hb6⟩
  exact ⟨by rw [hq0,hq1,hq2,hq3,hq4,hq5],
    by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6],
    by rw [hb0,hb1,hb2,hb3,hb4,hb5,hb6]⟩

theorem growing_predecessor_prefix
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L)
    (hg : carry q L = 1)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [10,5,12,11,4,9]) :
    backCarry q L 2 ≤ 1 ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [9,15,6+9*backCarry q L 2,14,9,9] ∧
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,0,1,backCarry q L 2,1,1,1] ∧
    [backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5,backCarry q L 6] = [1,1,backCarry q L 2,1,0,0,0] ∧
    backOutput q L 5 = 9 := by
  rcases List.cons.inj hp with ⟨hn0, hp1⟩
  clear hp
  rcases List.cons.inj hp1 with ⟨hn1, hp2⟩
  clear hp1
  rcases List.cons.inj hp2 with ⟨hn2, hp3⟩
  clear hp2
  rcases List.cons.inj hp3 with ⟨hn3, hp4⟩
  clear hp3
  rcases List.cons.inj hp4 with ⟨hn4, hp5⟩
  clear hp4
  have hn5 := (List.cons.inj hp5).1
  clear hp5
  have hl0 : carry q 0 = 0 := rfl
  have hb0 : backCarry q L 0 = 1 := by simpa only [backCarry, Nat.sub_zero] using hg
  have hqBound0 : q 0 ≤ 18 := ha.2.2.1 0 (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL)
  have hlBound1 := low_bit q L 1 ha (Nat.le_trans (by decide : 1 ≤ 6) hL)
  have hbBound1 := back_bit q L 1 ha
  have hlFrame0 := low_bounds q 0
  change 10 * carry q 1 ≤ q 0 + carry q 0 ∧
    q 0 + carry q 0 ≤ 10 * carry q 1 + 9 at hlFrame0
  have hbFrame0 := back_bounds q L 0 ha (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL)
  change 10 * backCarry q L 0 ≤ q 0 + backCarry q L 1 ∧
    q 0 + backCarry q L 1 ≤ 10 * backCarry q L 0 + 9 at hbFrame0
  have he0 := next_column_overflow_outer q L ha.1 hg
  rw [hn0] at he0
  have hs0 : q 0 = 9 ∧ carry q 1 = 0 ∧ backCarry q L 1 = 1 := by 
    exact scalar_g_hs0 (q 0) (carry q 1) (backCarry q L 1) (carry q 0) (backCarry q L 0) (carry q L)
      hqBound0 hlBound1 hbBound1 hlFrame0 hbFrame0 he0 hl0 hb0 hg
  rcases hs0 with ⟨hq0,hl1,hb1⟩
  have hqBound1 : q 1 ≤ 18 := ha.2.2.1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL)
  have hlBound2 := low_bit q L 2 ha (Nat.le_trans (by decide : 2 ≤ 6) hL)
  have hbBound2 := back_bit q L 2 ha
  have hlFrame1 := low_bounds q 1
  change 10 * carry q 2 ≤ q 1 + carry q 1 ∧
    q 1 + carry q 1 ≤ 10 * carry q 2 + 9 at hlFrame1
  have hbFrame1 := back_bounds q L 1 ha (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL)
  change 10 * backCarry q L 1 ≤ q 1 + backCarry q L 2 ∧
    q 1 + backCarry q L 2 ≤ 10 * backCarry q L 1 + 9 at hbFrame1
  have he1 := g_relation q L 1 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL) hg
  change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 0) =
    q 1 + q 0 + carry q 1 + backCarry q L 1 at he1
  rw [hn1] at he1
  have hs1 : q 1 = 15 ∧ carry q 2 = 1 := by 
    exact scalar_g_hs1 (q 1) (carry q 2) (backCarry q L 2) (carry q 1) (backCarry q L 1) (backCarry q L 0) (q 0)
      hqBound1 hlBound2 hbBound2 hlFrame1 hbFrame1 he1 hq0 hl1 hb0 hb1
  rcases hs1 with ⟨hq1,hl2⟩
  have hqBound2 : q 2 ≤ 18 := ha.2.2.1 2 (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL)
  have hlBound3 := low_bit q L 3 ha (Nat.le_trans (by decide : 3 ≤ 6) hL)
  have hbBound3 := back_bit q L 3 ha
  have hlFrame2 := low_bounds q 2
  change 10 * carry q 3 ≤ q 2 + carry q 2 ∧
    q 2 + carry q 2 ≤ 10 * carry q 3 + 9 at hlFrame2
  have hbFrame2 := back_bounds q L 2 ha (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL)
  change 10 * backCarry q L 2 ≤ q 2 + backCarry q L 3 ∧
    q 2 + backCarry q L 3 ≤ 10 * backCarry q L 2 + 9 at hbFrame2
  have he2 := g_relation q L 2 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL) hg
  change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 1) =
    q 2 + q 1 + carry q 2 + backCarry q L 2 at he2
  rw [hn2] at he2
  have hq2 : q 2 = 6 + 9 * backCarry q L 2 := by 
    exact scalar_g_hq2 (q 2) (carry q 3) (backCarry q L 2) (backCarry q L 3) (carry q 2) (backCarry q L 1) (q 1)
      hqBound2 hlBound3 hbBound2 hbBound3 hlFrame2 hbFrame2 he2 hq1 hl2 hb1
  have hl3 : carry q 3 = backCarry q L 2 := by 
    exact scalar_g_hl3 (carry q 3) (backCarry q L 1) (q 2) (q 1) (carry q 2) (backCarry q L 2)
      he2 hq2 hq1 hl2 hb1
  have hqBound3 : q 3 ≤ 18 := ha.2.2.1 3 (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL)
  have hlBound4 := low_bit q L 4 ha (Nat.le_trans (by decide : 4 ≤ 6) hL)
  have hbBound4 := back_bit q L 4 ha
  have hlFrame3 := low_bounds q 3
  change 10 * carry q 4 ≤ q 3 + carry q 3 ∧
    q 3 + carry q 3 ≤ 10 * carry q 4 + 9 at hlFrame3
  have hbFrame3 := back_bounds q L 3 ha (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL)
  change 10 * backCarry q L 3 ≤ q 3 + backCarry q L 4 ∧
    q 3 + backCarry q L 4 ≤ 10 * backCarry q L 3 + 9 at hbFrame3
  have he3 := g_relation q L 3 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL) hg
  change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 2) =
    q 3 + q 2 + carry q 3 + backCarry q L 3 at he3
  rw [hn3] at he3
  have hq3param : q 3 = 5 + 9 * backCarry q L 3 := by 
    exact scalar_g_hq3param (q 3) (carry q 4) (backCarry q L 2) (backCarry q L 3) (backCarry q L 4) (carry q 3) (q 2)
      hqBound3 hlBound4 hbBound2 hbBound3 hbBound4 hlFrame3 hbFrame3 he3 hq2 hl3
  have hl4param : carry q 4 = backCarry q L 3 := by 
    exact scalar_g_hl4param (carry q 4) (backCarry q L 2) (q 3) (q 2) (carry q 3) (backCarry q L 3)
      he3 hq3param hq2 hl3
  have hqBound4 : q 4 ≤ 18 := ha.2.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL)
  have hlBound5 := low_bit q L 5 ha (Nat.le_trans (by decide : 5 ≤ 6) hL)
  have hbBound5 := back_bit q L 5 ha
  have hlFrame4 := low_bounds q 4
  change 10 * carry q 5 ≤ q 4 + carry q 4 ∧
    q 4 + carry q 4 ≤ 10 * carry q 5 + 9 at hlFrame4
  have hbFrame4 := back_bounds q L 4 ha (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL)
  change 10 * backCarry q L 4 ≤ q 4 + backCarry q L 5 ∧
    q 4 + backCarry q L 5 ≤ 10 * backCarry q L 4 + 9 at hbFrame4
  have he4 := g_relation q L 4 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL) hg
  change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 3) =
    q 4 + q 3 + carry q 4 + backCarry q L 4 at he4
  rw [hn4] at he4
  have hs4 : q 4 = 9 ∧ carry q 5 = 1 ∧ backCarry q L 3 = 1 ∧ backCarry q L 4 = 0 ∧ backCarry q L 5 = 0 := by 
    exact scalar_g_hs4 (q 4) (carry q 5) (backCarry q L 3) (backCarry q L 4) (backCarry q L 5) (carry q 4) (q 3)
      hqBound4 hlBound5 hbBound3 hbBound4 hbBound5 hlFrame4 hbFrame4 he4 hq3param hl4param
  rcases hs4 with ⟨hq4,hl5,hb3,hb4,hb5⟩
  have hq3 : q 3 = 14 := by 
    exact scalar_g_hq3 (q 3) (backCarry q L 3)
      hq3param hb3
  have hl4 : carry q 4 = 1 := by 
    exact scalar_g_hl4 (carry q 4) (backCarry q L 3)
      hl4param hb3
  have hqBound5 : q 5 ≤ 18 := ha.2.2.1 5 (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL)
  have hlBound6 := low_bit q L 6 ha (Nat.le_trans (by decide : 6 ≤ 6) hL)
  have hbBound6 := back_bit q L 6 ha
  have hlFrame5 := low_bounds q 5
  change 10 * carry q 6 ≤ q 5 + carry q 5 ∧
    q 5 + carry q 5 ≤ 10 * carry q 6 + 9 at hlFrame5
  have hbFrame5 := back_bounds q L 5 ha (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL)
  change 10 * backCarry q L 5 ≤ q 5 + backCarry q L 6 ∧
    q 5 + backCarry q L 6 ≤ 10 * backCarry q L 5 + 9 at hbFrame5
  have he5 := g_relation q L 5 ha (by decide) (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL) hg
  change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 4) =
    q 5 + q 4 + carry q 5 + backCarry q L 5 at he5
  rw [hn5] at he5
  have hs5 : q 5 = 9 ∧ carry q 6 = 1 ∧ backCarry q L 6 = 0 := by 
    exact scalar_g_hs5 (q 5) (carry q 6) (backCarry q L 6) (carry q 5) (backCarry q L 5) (backCarry q L 4) (q 4)
      hqBound5 hlBound6 hbBound6 hlFrame5 hbFrame5 he5 hq4 hl5 hb4 hb5
  rcases hs5 with ⟨hq5,hl6,hb6⟩
  have hDelayed : backOutput q L 5 = 9 := by
    have h := back_column_equation q L 5 ha.2.2.2.1 (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL)
    exact scalar_g_hDelayed (backOutput q L 5) (backCarry q L 5) (q 5) (backCarry q L 6)
      h hq5 hb5 hb6
  exact ⟨hbBound2, by rw [hq0,hq1,hq2,hq3,hq4,hq5],
    by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6],
    by rw [hb0,hb1,hb3,hb4,hb5,hb6], hDelayed⟩

#print axioms P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.nongrowing_predecessor_prefix
#print axioms P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.growing_predecessor_prefix

end P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor
