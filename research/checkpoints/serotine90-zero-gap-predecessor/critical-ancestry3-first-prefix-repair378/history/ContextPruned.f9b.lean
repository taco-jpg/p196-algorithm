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
    clear hn5 hn4 hn3 hn2 hn1 hn0 hg hL ha
    omega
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
    clear hq0 he0 hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hb0 hl0 hn5
    clear hn4 hn3 hn2 hn1 hn0 hg hL ha
    omega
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
    clear hq1 he1 hbFrame1 hlFrame1 hbBound2 hlBound2 hqBound1 hb1 hl1 hq0
    clear he0 hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hb0 hl0 hn5 hn4
    clear hn3 hn2 hn1 hn0 hg hL ha
    omega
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
    clear hq2 he2 hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hb2 hl2 hq1
    clear he1 hbFrame1 hlFrame1 hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0
    clear hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3
    clear hn2 hn1 hn0 hg hL ha
    omega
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
    clear hq3 he3 hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 hb3 hl3 hq2
    clear he2 hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hb2 hl2 hq1 he1
    clear hbFrame1 hlFrame1 hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0
    clear hlFrame0 hbBound1 hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2
    clear hn1 hn0 hg hL ha
    omega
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
    clear hq4 he4 hbFrame4 hlFrame4 hbBound5 hlBound5 hqBound4 hb4 hl4 hq3
    clear he3 hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 hb3 hl3 hq2 he2
    clear hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hb2 hl2 hq1 he1 hbFrame1
    clear hlFrame1 hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0 hlFrame0
    clear hbBound1 hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1
    clear hn0 hg hL ha
    omega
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
    clear hn5 hn4 hn3 hn2 hn1 hn0 hL ha
    omega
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
    clear he0 hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hl0 hn5 hn4 hn3
    clear hn2 hn1 hn0 hg hL ha
    omega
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
    clear he1 hbFrame1 hlFrame1 hlBound2 hqBound1 hl1 hq0 he0 hbFrame0 hlFrame0
    clear hbBound1 hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1
    clear hn0 hg hL ha
    omega
  have hl3 : carry q 3 = backCarry q L 2 := by 
    clear hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 he1 hbFrame1 hlFrame1 hbBound2 hlBound2
    clear hqBound1 hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hb0
    clear hl0 hn5 hn4 hn3 hn2 hn1 hn0 hg hL ha
    omega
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
    clear he2 hbFrame2 hlFrame2 hlBound3 hqBound2 hl2 hq1 he1 hbFrame1 hlFrame1
    clear hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1 hlBound1
    clear hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1 hn0 hg
    clear hL ha
    omega
  have hl4param : carry q 4 = backCarry q L 3 := by 
    clear hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 he2 hbFrame2 hlFrame2 hbBound3 hlBound3
    clear hqBound2 hl2 hq1 he1 hbFrame1 hlFrame1 hbBound2 hlBound2 hqBound1 hb1
    clear hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hb0 hl0
    clear hn5 hn4 hn3 hn2 hn1 hn0 hg hL ha
    omega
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
    clear he3 hbFrame3 hlFrame3 hlBound4 hqBound3 hl3 hq2 he2 hbFrame2 hlFrame2
    clear hlBound3 hqBound2 hl2 hq1 he1 hbFrame1 hlFrame1 hbBound2 hlBound2 hqBound1
    clear hb1 hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1 hlBound1 hqBound0 hb0
    clear hl0 hn5 hn4 hn3 hn2 hn1 hn0 hg hL ha
    omega
  rcases hs4 with ⟨hq4,hl5,hb3,hb4,hb5⟩
  have hq3 : q 3 = 14 := by 
    clear hb5 hb4 hl5 hq4 he4 hbFrame4 hlFrame4 hbBound5 hlBound5 hqBound4
    clear hl4param he3 hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 hl3 hq2 he2
    clear hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hl2 hq1 he1 hbFrame1 hlFrame1
    clear hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1
    clear hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1 hn0
    clear hg hL ha
    omega
  have hl4 : carry q 4 = 1 := by 
    clear hq3 hb5 hb4 hl5 hq4 he4 hbFrame4 hlFrame4 hbBound5 hlBound5
    clear hqBound4 hq3param he3 hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 hl3 hq2
    clear he2 hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hl2 hq1 he1 hbFrame1
    clear hlFrame1 hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0 hlFrame0
    clear hbBound1 hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1
    clear hn0 hg hL ha
    omega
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
    clear hl4 hq3 hb3 he4 hbFrame4 hlFrame4 hbBound5 hlBound5 hqBound4 hl4param
    clear hq3param he3 hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 hl3 hq2 he2
    clear hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hl2 hq1 he1 hbFrame1 hlFrame1
    clear hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1
    clear hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1 hn0
    clear hg hL ha
    omega
  rcases hs5 with ⟨hq5,hl6,hb6⟩
  have hDelayed : backOutput q L 5 = 9 := by
    have h := back_column_equation q L 5 ha.2.2.2.1 (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL)
    clear hl6 he5 hbFrame5 hlFrame5 hbBound6 hlBound6 hqBound5 hl4 hq3 hb4
    clear hb3 hl5 hq4 he4 hbFrame4 hlFrame4 hbBound5 hlBound5 hqBound4 hl4param
    clear hq3param he3 hbFrame3 hlFrame3 hbBound4 hlBound4 hqBound3 hl3 hq2 he2
    clear hbFrame2 hlFrame2 hbBound3 hlBound3 hqBound2 hl2 hq1 he1 hbFrame1 hlFrame1
    clear hbBound2 hlBound2 hqBound1 hb1 hl1 hq0 he0 hbFrame0 hlFrame0 hbBound1
    clear hlBound1 hqBound0 hb0 hl0 hn5 hn4 hn3 hn2 hn1 hn0
    clear hg hL ha
    omega
  exact ⟨hbBound2, by rw [hq0,hq1,hq2,hq3,hq4,hq5],
    by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6],
    by rw [hb0,hb1,hb3,hb4,hb5,hb6], hDelayed⟩

#print axioms P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.nongrowing_predecessor_prefix
#print axioms P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.growing_predecessor_prefix

end P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor
