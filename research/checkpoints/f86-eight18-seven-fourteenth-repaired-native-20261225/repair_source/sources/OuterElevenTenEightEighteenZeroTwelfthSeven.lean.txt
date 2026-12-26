import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail

/-!
SOURCE_ONLY_UNCOMPILED. Retains the complete original seventeen-binder,
fourteen-premise contract, the five branch implications, and the full
ZeroTail conclusion. On the surviving (9,5,9,0) branch, U12=0 further
forces Q12=7 and the three reflected U/T/R cuts at L-13 to be one.
No original tuple is removed and no full-word realization is asserted.

All incoming A/P data use one existential witness from accepted Eight18.
A finite-width induction rules out an incoming nine-state; the SAME A/P
emissions then exclude Q12=4. No model is evaluated. The imported ZeroTail
and its QFiveSix dependency retain their pending status at this source
freeze; subsequent admission requires a separate genuine authority.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenZeroTwelfthSeven

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem row_bit (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (i : Nat) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem low_step (q : Nat → Nat) (i : Nat) :
    carry q (i + 1) = (q i + carry q i) / 10 := by
  rfl

private theorem high_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    (folded_carry_transition q L i hi hq.2.2.2.1).2

private theorem ng_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    folded_emission_no_overflow q L i hi hq.2.2.2.1 hc

private theorem grow_step (q : Nat → Nat) (L i : Nat)
    (hi : i + 1 < L) (hq : Admissible L q) (hc : carry q L = 1) :
    nextColumns q L (i + 1) =
      (q (i + 1) + carry q (i + 1)) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have hi' : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have he := folded_emission_overflow q L (i + 1) hi hc
  rw [folded_delay_update q L i hi' hq.2.2.2.1] at he
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using he

private theorem small_sum_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_future_constraints
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    (∀ i, i + 1 < L + 1 →
      Compatible (nextColumns (Q (columnSum d L) L) L i)
        (nextColumns (Q (columnSum d L) L) L (i + 1))) ∧
    (∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) i ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  constructor
  · intro i hi
    have hcompat := canonical_three_nongrowth_adjacent
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7 i hi
    simpa only [← hBrow] using hcompat
  · have hsmall := canonical_three_nongrowth_small
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7
    simpa only [← hBrow] using hsmall

private theorem width_sixteen (V W : Nat) (hV : 15 ≤ V) (hWV : W = V + 1) :
    16 ≤ W := by omega

private theorem into_next_width (W L i : Nat) (hLW : L = W + 1) (hi : i < W) :
    i < L := by omega

private theorem last_index_lt (W : Nat) (hW : 0 < W) : W - 1 < W := by omega

private theorem last_offset (W s : Nat) (hs : s < W) : s + (W - 1 - s) = W - 1 := by omega

private theorem zero_nine_carry (b : Nat) (hb : b ≤ 1)
    (h : 0 = (9 + b) / 10) : b = 0 := by omega

private theorem one_nine_carry (b : Nat) (hb : b ≤ 1)
    (h : 1 = (9 + b) / 10) : b = 1 := by omega

private theorem zero_quotient_sum (x b : Nat)
    (h : 0 = (x + b) / 10) : x + b ≤ 9 := by omega

private theorem sum_bound_left (x b : Nat) (h : x + b ≤ 9) : x ≤ 9 := by omega

private theorem remainder_nine (p : Nat) (hp : 9 ≤ p) (hp' : p ≤ 13)
    (h : 9 = p % 10) : p = 9 := by omega

private theorem plus_nine_bounded (x u : Nat) (h : u = x + 9) (hu : u ≤ 9) :
    x = 0 ∧ u = 9 := by omega

private theorem next_mod_zero (p : Nat) (hp : p ≤ 18)
    (h : (p + 1) % 10 = 0) : p = 9 := by omega

private theorem zero_eleven_predecessor (p b : Nat) (hp : p ≤ 18) (hb : b ≤ 1)
    (hz : 0 = p % 10) (hc : 1 = (p + b) / 10) : p = 10 := by omega

private theorem zero_twelfth_predecessor (p b : Nat) (hp : p ≤ 18) (hb : b ≤ 1)
    (h : 0 = (p + 1) % 10 + (10 + b) % 10) : p = 9 ∧ b = 0 := by
  have he : (10 + b) % 10 = b := by omega
  rw [he] at h
  omega

private theorem bit_positive_one (b : Nat) (hb : b ≤ 1) (hn : b ≠ 0) : b = 1 := by omega

private theorem first_zero_emission (b : Nat) (hb : b ≤ 1) :
    (0 + b) % 10 + (0 + 0) % 10 ≤ 1 := by omega

private theorem small_second_emission (x a : Nat) (hx : x ≤ 1) (ha : a ≤ 1) :
    (x + a) % 10 + (x + 0) % 10 ≤ 3 := by omega

private theorem one_double (b : Nat) (hb : b ≤ 1) :
    (1 + 0) % 10 + (1 + b) % 10 = 2 + b := by omega

private theorem two_double (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    (2 + b + 0) % 10 + (2 + b + c) % 10 = 4 + 2 * b + c := by omega

private theorem weighted_four_bounds (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    4 ≤ 4 + 2 * b + c ∧ 4 + 2 * b + c ≤ 7 := by omega

private theorem weighted_four_zero (b c : Nat) (h : 4 = 4 + 2 * b + c) :
    b = 0 ∧ c = 0 := by omega

private theorem weighted_seven_one (b c : Nat) (_hb : b ≤ 1) (hc : c ≤ 1)
    (h : 7 = 4 + 2 * b + c) : b = 1 ∧ c = 1 := by omega

private theorem compatible_sixteen_four_or_seven (q : Nat) (hq : 4 ≤ q) (hq' : q ≤ 7)
    (h : Compatible 16 (q + 7)) : q = 4 ∨ q = 7 := by
  have hcases : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases hcases with h4 | h5 | h6 | h7
  · exact Or.inl h4
  · subst q
    exact False.elim ((by decide : ¬ Compatible 16 12) h)
  · subst q
    exact False.elim ((by decide : ¬ Compatible 16 13) h)
  · exact Or.inr h7

private theorem a10_cases (a x l b : Nat) (ha : a = 3 ∨ a = 12)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 9 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 6 ∨ x = 15 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlow : (3 + l) / 10 = 0 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega
  · subst a
    have hlow : (12 + l) / 10 = 1 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega

private theorem a11_cases (a x l b : Nat) (ha : a = 6 ∨ a = 15)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 10 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 4 ∨ x = 13 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlow : (6 + l) / 10 = 0 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega
  · subst a
    have hlow : (15 + l) / 10 = 1 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega

private theorem a12_cases (a x l b : Nat) (ha : a = 4 ∨ a = 13)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 9 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 5 ∨ x = 14 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlow : (4 + l) / 10 = 0 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega
  · subst a
    have hlow : (13 + l) / 10 = 1 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega

private theorem a12_delay_lower (a b : Nat) (ha : a = 5 ∨ a = 14) (hb : b ≤ 1) :
    4 ≤ (a + b) % 10 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem add_lower (x y : Nat) (hy : 4 ≤ y) : 4 ≤ x + y := by omega

private theorem incoming_gap (p u : Nat) (hp : 4 ≤ p) (hp' : p ≤ 9)
    (h : u = (p + 1) % 10 + 9) : u = 9 ∨ 14 ≤ u := by
  by_cases he : p = 9
  · subst p
    exact Or.inl h
  · have hl : p + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hl] at h
    exact Or.inr (by omega)

private theorem zero_cut_half_bound (t b r c : Nat)
    (ht : t + b ≤ 9) (hr : r + c ≤ 9)
    (h : r = (t + 0) % 10 + (t + b) % 10) : t ≤ 4 := by
  have ht' : t < 10 := by omega
  have htb : t + b < 10 := by omega
  rw [Nat.add_zero, Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt htb] at h
  omega

private theorem one_cut_small_emission (u a t : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hc : 1 = (u + a) / 10)
    (h : t = (u + 0) % 10 + (u + a) % 10) (ht : t ≤ 4) :
    10 ≤ u ∧ u ≤ 12 := by omega

private theorem gap_not_middle (u : Nat) (hg : u = 9 ∨ 14 ≤ u)
    (hm : 10 ≤ u ∧ u ≤ 12) : False := by omega

private def IncomingNineState (P U : Nat → Nat) (W L i : Nat) : Prop :=
  P i = 9 ∧ carry P i = 1 ∧ carry P (W - i) = 0 ∧
  U i = 9 ∧ carry U (L - i) = 0

private theorem incoming_nine_step (P U : Nat → Nat) (W L : Nat)
    (hLW : L = W + 1) (hP : Admissible W P) (hU : Admissible L U)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (i : Nat) (hi : i + 1 < W) (hs : IncomingNineState P U W L i) :
    IncomingNineState P U W L (i + 1) := by
  obtain ⟨hPi, hLow, hPCut, hUi, hUCut⟩ := hs
  have hiP : i < W := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hiU : i < L := into_next_width W L i hLW hiP
  have hnU : i + 1 < L := into_next_width W L (i + 1) hLW hi
  have hPCutNext : carry P (W - (i + 1)) = 0 := by
    have h := high_step P W i hiP hP
    rw [hPCut, hPi] at h
    exact zero_nine_carry _ (row_bit P W hP _ (Nat.sub_le W (i + 1))) h
  have hUCutNext : carry U (L - (i + 1)) = 0 := by
    have h := high_step U L i hiU hU
    rw [hUCut, hUi] at h
    exact zero_nine_carry _ (row_bit U L hU _ (Nat.sub_le L (i + 1))) h
  have hLowNext : carry P (i + 1) = 1 := by
    rw [low_step P i, hPi, hLow]
  have hEmission : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have h := grow_step P W i hi hP hGrowP
    rw [hPU (i + 1) (Nat.lt_trans hi (Nat.lt_succ_self W)),
      hLowNext, hPi, hPCutNext] at h
    exact h
  have hUNext : U (i + 1) ≤ 9 := by
    have h := high_step U L (i + 1) hnU hU
    rw [hUCutNext] at h
    exact sum_bound_left _ _
      (zero_quotient_sum _ _ h)
  obtain ⟨hmod, hUNine⟩ := plus_nine_bounded _ _ hEmission hUNext
  have hPNine : P (i + 1) = 9 :=
    next_mod_zero _ (hP.2.2.1 (i + 1) hi) hmod
  exact ⟨hPNine, hLowNext, hPCutNext, hUNine, hUCutNext⟩

private theorem incoming_nine_impossible (P U : Nat → Nat) (W L : Nat)
    (hLW : L = W + 1) (hP : Admissible W P) (hU : Admissible L U)
    (hGrowP : carry P W = 1) (hcU : carry U L = 0)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (s : Nat) (hs : s < W) (hState : IncomingNineState P U W L s) : False := by
  have hAll : ∀ n : Nat, s + n < W → IncomingNineState P U W L (s + n) := by
    intro n
    induction n with
    | zero =>
      intro _hn
      exact hState
    | succ n ih =>
      intro hn
      have hn' : s + n + 1 < W := hn
      have hm : s + n < W := Nat.lt_trans (Nat.lt_succ_self (s + n)) hn'
      exact incoming_nine_step P U W L hLW hP hU hGrowP hPU
        (s + n) hn' (ih hm)
  have hLast : IncomingNineState P U W L (W - 1) := by
    have hEq := last_offset W s hs
    have hAt : s + (W - 1 - s) < W := by
      rw [hEq]
      exact last_index_lt W hP.1
    have h := hAll (W - 1 - s) hAt
    rw [hEq] at h
    exact h
  have hPzero : P 0 = 9 :=
    (hP.2.2.2.1 0 hP.1).trans hLast.1
  have hExtended : extended P W W = 1 := by
    simp only [extended, Nat.lt_irrefl, if_false, hGrowP]
  have hLowZero : carry P 0 = 0 := by rfl
  have hUzero : U 0 = 10 := by
    have h := folded_emission_overflow P W 0 hP.1 hGrowP
    rw [hPU 0 (Nat.lt_trans hP.1 (Nat.lt_succ_self W)),
      hPzero, hLowZero, Nat.sub_zero, hExtended] at h
    exact h
  have hBound : U 0 ≤ 9 := by
    have h := high_step U L 0 hU.1 hU
    simp only [Nat.sub_zero, hcU] at h
    exact sum_bound_left _ _ (zero_quotient_sum _ _ h)
  rw [hUzero] at hBound
  exact (by decide : ¬ (10 : Nat) ≤ 9) hBound

private theorem incoming_zero_data
    (P U : Nat → Nat) (W L : Nat) (hW : 16 ≤ W) (hLW : L = W + 1)
    (hP : Admissible W P) (hU : Admissible L U)
    (hGrowP : carry P W = 1) (hcU : carry U L = 0)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hP10lo : 9 ≤ P 10) (hP10hi : P 10 ≤ 13)
    (hU10eq : U 10 = P 10 % 10) (hPCut10 : carry P (W - 10) = 1)
    (hU10 : U 10 = 9) (hU11 : U 11 = 0) (hU12 : U 12 = 0) :
    P 10 = 9 ∧ P 11 = 10 ∧ P 12 = 9 ∧ P 13 ≤ 9 ∧
    U 13 = (P 13 + 1) % 10 + 9 ∧ carry U (L - 13) = 1 := by
  have hi8 : 8 < W := Nat.lt_of_lt_of_le (by decide : 8 < 16) hW
  have hi10 : 10 < W := Nat.lt_of_lt_of_le (by decide : 10 < 16) hW
  have hi11 : 11 < W := Nat.lt_of_lt_of_le (by decide : 11 < 16) hW
  have hi12 : 12 < W := Nat.lt_of_lt_of_le (by decide : 12 < 16) hW
  have hi13 : 13 < W := Nat.lt_of_lt_of_le (by decide : 13 < 16) hW
  have hP10 : P 10 = 9 := by
    rw [hU10] at hU10eq
    exact remainder_nine _ hP10lo hP10hi hU10eq
  have hLow9 : carry P 9 = 0 := by
    rw [low_step P 8, hP8]
    exact small_sum_div 8 _ (by decide) (row_bit P W hP 8 (Nat.le_of_lt hi8))
  have hLow10 : carry P 10 = 0 := by
    rw [low_step P 9, hP9, hLow9]
  have hLow11 : carry P 11 = 0 := by
    rw [low_step P 10, hP10, hLow10]
  have hPCut11 : carry P (W - 11) = 1 := by
    have h : carry P (W - 10) = (P 10 + carry P (W - 11)) / 10 :=
      high_step P W 10 hi10 hP
    rw [hPCut10, hP10] at h
    exact one_nine_carry _ (row_bit P W hP _ (Nat.sub_le W 11)) h
  have hP11mod : 0 = P 11 % 10 := by
    have h : nextColumns P W 11 = (P 11 + carry P 11) % 10 +
        (P 10 + carry P (W - 11)) % 10 :=
      grow_step P W 10 hi11 hP hGrowP
    rw [hPU 11 (Nat.lt_trans hi11 (Nat.lt_succ_self W)),
      hU11, hLow11, hP10, hPCut11] at h
    exact h
  have hP11 : P 11 = 10 := by
    have h : carry P (W - 11) = (P 11 + carry P (W - 12)) / 10 :=
      high_step P W 11 hi11 hP
    rw [hPCut11] at h
    exact zero_eleven_predecessor _ _ (hP.2.2.1 11 hi11)
      (row_bit P W hP _ (Nat.sub_le W 12)) hP11mod h
  have hLow12 : carry P 12 = 1 := by
    rw [low_step P 11, hP11, hLow11]
  have hP12data : P 12 = 9 ∧ carry P (W - 12) = 0 := by
    have h : nextColumns P W 12 = (P 12 + carry P 12) % 10 +
        (P 11 + carry P (W - 12)) % 10 :=
      grow_step P W 11 hi12 hP hGrowP
    rw [hPU 12 (Nat.lt_trans hi12 (Nat.lt_succ_self W)),
      hU12, hLow12, hP11] at h
    exact zero_twelfth_predecessor _ _ (hP.2.2.1 12 hi12)
      (row_bit P W hP _ (Nat.sub_le W 12)) h
  obtain ⟨hP12, hPCut12⟩ := hP12data
  have hLow13 : carry P 13 = 1 := by
    rw [low_step P 12, hP12, hLow12]
  have hPCut13 : carry P (W - 13) = 0 := by
    have h : carry P (W - 12) = (P 12 + carry P (W - 13)) / 10 :=
      high_step P W 12 hi12 hP
    rw [hPCut12, hP12] at h
    exact zero_nine_carry _ (row_bit P W hP _ (Nat.sub_le W 13)) h
  have hP13hi : P 13 ≤ 9 := by
    have h : carry P (W - 13) = (P 13 + carry P (W - 14)) / 10 :=
      high_step P W 13 hi13 hP
    rw [hPCut13] at h
    exact sum_bound_left _ _ (zero_quotient_sum _ _ h)
  have hU13 : U 13 = (P 13 + 1) % 10 + 9 := by
    have h : nextColumns P W 13 = (P 13 + carry P 13) % 10 +
        (P 12 + carry P (W - 13)) % 10 :=
      grow_step P W 12 hi13 hP hGrowP
    rw [hPU 13 (Nat.lt_trans hi13 (Nat.lt_succ_self W)),
      hLow13, hP12, hPCut13] at h
    exact h
  have hUCut13 : carry U (L - 13) = 1 := by
    apply bit_positive_one _ (row_bit U L hU _ (Nat.sub_le L 13))
    intro hz
    have hU13hi : U 13 ≤ 9 := by
      have h : carry U (L - 13) = (U 13 + carry U (L - 14)) / 10 :=
        high_step U L 13 (into_next_width W L 13 hLW hi13) hU
      rw [hz] at h
      exact sum_bound_left _ _ (zero_quotient_sum _ _ h)
    obtain ⟨hmod, hUNine⟩ := plus_nine_bounded _ _ hU13 hU13hi
    have hPNine := next_mod_zero _ (hP.2.2.1 13 hi13) hmod
    exact incoming_nine_impossible P U W L hLW hP hU hGrowP hcU hPU 13 hi13
      ⟨hPNine, hLow13, hPCut13, hUNine, hz⟩
  exact ⟨hP10, hP11, hP12, hP13hi, hU13, hUCut13⟩

private theorem ancestor_thirteen_lower
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA9 : A 9 = 3 ∨ A 9 = 12)
    (hP10 : P 10 = 9) (hP11 : P 11 = 10) (hP12 : P 12 = 9) :
    4 ≤ P 13 := by
  have hi9 : 9 < V := Nat.lt_of_lt_of_le (by decide : 9 < 15) hV
  have hi10 : 10 < V := Nat.lt_of_lt_of_le (by decide : 10 < 15) hV
  have hi11 : 11 < V := Nat.lt_of_lt_of_le (by decide : 11 < 15) hV
  have hi12 : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 15) hV
  have hi13 : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 15) hV
  have hA10 : A 10 = 6 ∨ A 10 = 15 := by
    have h : nextColumns A V 10 = (A 10 + carry A 10) % 10 +
        (A 9 + carry A (V - 10)) % 10 :=
      grow_step A V 9 hi10 hA hGrowA
    rw [hAP 10 (Nat.lt_trans hi10 (Nat.lt_succ_self V)), hP10,
      low_step A 9, high_step A V 10 hi10 hA] at h
    exact a10_cases _ _ _ _ hA9 (hA.2.2.1 10 hi10)
      (row_bit A V hA 9 (Nat.le_of_lt hi9))
      (row_bit A V hA _ (Nat.sub_le V 11)) h
  have hA11 : A 11 = 4 ∨ A 11 = 13 := by
    have h : nextColumns A V 11 = (A 11 + carry A 11) % 10 +
        (A 10 + carry A (V - 11)) % 10 :=
      grow_step A V 10 hi11 hA hGrowA
    rw [hAP 11 (Nat.lt_trans hi11 (Nat.lt_succ_self V)), hP11,
      low_step A 10, high_step A V 11 hi11 hA] at h
    exact a11_cases _ _ _ _ hA10 (hA.2.2.1 11 hi11)
      (row_bit A V hA 10 (Nat.le_of_lt hi10))
      (row_bit A V hA _ (Nat.sub_le V 12)) h
  have hA12 : A 12 = 5 ∨ A 12 = 14 := by
    have h : nextColumns A V 12 = (A 12 + carry A 12) % 10 +
        (A 11 + carry A (V - 12)) % 10 :=
      grow_step A V 11 hi12 hA hGrowA
    rw [hAP 12 (Nat.lt_trans hi12 (Nat.lt_succ_self V)), hP12,
      low_step A 11, high_step A V 12 hi12 hA] at h
    exact a12_cases _ _ _ _ hA11 (hA.2.2.1 12 hi12)
      (row_bit A V hA 11 (Nat.le_of_lt hi11))
      (row_bit A V hA _ (Nat.sub_le V 13)) h
  have hDelay : 4 ≤ (A 12 + carry A (V - 13)) % 10 :=
    a12_delay_lower _ _ hA12 (row_bit A V hA _ (Nat.sub_le V 13))
  have h : nextColumns A V 13 = (A 13 + carry A 13) % 10 +
      (A 12 + carry A (V - 13)) % 10 :=
    grow_step A V 12 hi13 hA hGrowA
  rw [hAP 13 (Nat.lt_trans hi13 (Nat.lt_succ_self V))] at h
  rw [h]
  exact add_lower _ _ hDelay

private theorem physical_zero_twelfth_seven
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQad : Admissible L (Q U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU11 : U 11 = 0) (hQ8 : Q U L 8 = 0) (hQ9 : Q U L 9 = 5)
    (hQ10 : Q U L 10 = 9) (hQ11 : Q U L 11 = 7)
    (hk : carry (Q U L) (L - 10) = 0)
    (hUHigh12 : carry U (L - 12) = 0)
    (hTHigh12 : carry (T U L) (L - 12) = 0)
    (hU12 : U 12 = 0) (hUHigh13 : carry U (L - 13) = 1)
    (hGap : U 13 = 9 ∨ 14 ≤ U 13)
    (hCompatible : Compatible (nextColumns (Q U L) L 11)
      (nextColumns (Q U L) L 12)) :
    Q U L 12 = 7 ∧ carry U (L - 13) = 1 ∧
    carry (T U L) (L - 13) = 1 ∧ carry (R U L) (L - 13) = 1 := by
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 17) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 17) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 17) hL
  have hi12 : 12 < L := Nat.lt_of_lt_of_le (by decide : 12 < 17) hL
  have hi13 : 13 < L := Nat.lt_of_lt_of_le (by decide : 13 < 17) hL
  have hULow12 : carry U 12 = 0 := by
    rw [low_step U 11, hU11]
    exact small_sum_div 0 _ (by decide) (row_bit U L hU 11 (Nat.le_of_lt hi11))
  have hT11small : T U L 11 ≤ 1 := by
    have h : T U L 11 = (U 11 + carry U 11) % 10 +
        (U 11 + carry U (L - 12)) % 10 :=
      ng_step U L 11 hi11 hU hcU
    rw [hU11, hUHigh12] at h
    rw [h]
    exact first_zero_emission _ (row_bit U L hU 11 (Nat.le_of_lt hi11))
  have hTLow12 : carry (T U L) 12 = 0 := by
    rw [low_step (T U L) 11]
    exact small_sum_div _ _ (Nat.le_trans hT11small (by decide))
      (row_bit (T U L) L hT 11 (Nat.le_of_lt hi11))
  have hR11small : R U L 11 ≤ 3 := by
    have h : R U L 11 = (T U L 11 + carry (T U L) 11) % 10 +
        (T U L 11 + carry (T U L) (L - 12)) % 10 :=
      ng_step (T U L) L 11 hi11 hT hcT
    rw [hTHigh12] at h
    rw [h]
    exact small_second_emission _ _ hT11small
      (row_bit (T U L) L hT 11 (Nat.le_of_lt hi11))
  have hRLow12 : carry (R U L) 12 = 0 := by
    rw [low_step (R U L) 11]
    exact small_sum_div _ _ (Nat.le_trans hR11small (by decide))
      (row_bit (R U L) L hR 11 (Nat.le_of_lt hi11))
  have hTBit13 := row_bit (T U L) L hT (L - 13) (Nat.sub_le L 13)
  have hRBit13 := row_bit (R U L) L hR (L - 13) (Nat.sub_le L 13)
  have hT12 : T U L 12 = 1 := by
    have h : T U L 12 = (U 12 + carry U 12) % 10 +
        (U 12 + carry U (L - 13)) % 10 :=
      ng_step U L 12 hi12 hU hcU
    rw [hU12, hULow12, hUHigh13] at h
    exact h
  have hR12 : R U L 12 = 2 + carry (T U L) (L - 13) := by
    have h : R U L 12 = (T U L 12 + carry (T U L) 12) % 10 +
        (T U L 12 + carry (T U L) (L - 13)) % 10 :=
      ng_step (T U L) L 12 hi12 hT hcT
    rw [hT12, hTLow12] at h
    exact h.trans (one_double _ hTBit13)
  have hQ12formula : Q U L 12 =
      4 + 2 * carry (T U L) (L - 13) + carry (R U L) (L - 13) := by
    have h : Q U L 12 = (R U L 12 + carry (R U L) 12) % 10 +
        (R U L 12 + carry (R U L) (L - 13)) % 10 :=
      ng_step (R U L) L 12 hi12 hR hcR
    rw [hR12, hRLow12] at h
    exact h.trans (two_double _ _ hTBit13 hRBit13)
  have hQ12bounds : 4 ≤ Q U L 12 ∧ Q U L 12 ≤ 7 := by
    rw [hQ12formula]
    exact weighted_four_bounds _ _ hTBit13 hRBit13
  have hQLow9 : carry (Q U L) 9 = 0 := by
    rw [low_step (Q U L) 8, hQ8]
    exact small_sum_div 0 _ (by decide)
      (row_bit (Q U L) L hQad 8 (Nat.le_of_lt hi8))
  have hQLow10 : carry (Q U L) 10 = 0 := by
    rw [low_step (Q U L) 9, hQ9, hQLow9]
  have hQLow11 : carry (Q U L) 11 = 0 := by
    rw [low_step (Q U L) 10, hQ10, hQLow10]
  have hQLow12 : carry (Q U L) 12 = 0 := by
    rw [low_step (Q U L) 11, hQ11, hQLow11]
  have hQHigh11 : carry (Q U L) (L - 11) = 0 := by
    have h : carry (Q U L) (L - 10) =
        (Q U L 10 + carry (Q U L) (L - 11)) / 10 :=
      high_step (Q U L) L 10 hi10 hQad
    rw [hk, hQ10] at h
    exact zero_nine_carry _ (row_bit (Q U L) L hQad _ (Nat.sub_le L 11)) h
  have hQHigh12 : carry (Q U L) (L - 12) = 0 := by
    have h : carry (Q U L) (L - 12) =
        (Q U L 12 + carry (Q U L) (L - 13)) / 10 :=
      high_step (Q U L) L 12 hi12 hQad
    exact h.trans (small_sum_div _ _ (Nat.le_trans hQ12bounds.2 (by decide))
      (row_bit (Q U L) L hQad _ (Nat.sub_le L 13)))
  have hB11 : nextColumns (Q U L) L 11 = 16 := by
    have h : nextColumns (Q U L) L 11 =
        (Q U L 11 + carry (Q U L) 11) % 10 +
        (Q U L 10 + carry (Q U L) (L - 11)) % 10 :=
      grow_step (Q U L) L 10 hi11 hQad hg
    rw [hQ11, hQLow11, hQ10, hQHigh11] at h
    exact h
  have hB12 : nextColumns (Q U L) L 12 = Q U L 12 + 7 := by
    have h : nextColumns (Q U L) L 12 =
        (Q U L 12 + carry (Q U L) 12) % 10 +
        (Q U L 11 + carry (Q U L) (L - 12)) % 10 :=
      grow_step (Q U L) L 11 hi12 hQad hg
    rw [hQLow12, hQ11, hQHigh12] at h
    simp only [Nat.add_zero] at h
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hQ12bounds.2 (by decide))] at h
    exact h
  rw [hB11, hB12] at hCompatible
  have hCases : Q U L 12 = 4 ∨ Q U L 12 = 7 :=
    compatible_sixteen_four_or_seven _ hQ12bounds.1 hQ12bounds.2 hCompatible
  have hQ12 : Q U L 12 = 7 := by
    rcases hCases with hFour | hSeven
    · have hWeighted := hQ12formula
      rw [hFour] at hWeighted
      obtain ⟨hTHigh13, hRHigh13⟩ := weighted_four_zero _ _ hWeighted
      have hULow13 : carry U 13 = 0 := by
        rw [low_step U 12, hU12, hULow12]
      have hTLow13 : carry (T U L) 13 = 0 := by
        rw [low_step (T U L) 12, hT12, hTLow12]
      have hTBound : T U L 13 + carry (T U L) (L - 14) ≤ 9 := by
        have h : carry (T U L) (L - 13) =
            (T U L 13 + carry (T U L) (L - 14)) / 10 :=
          high_step (T U L) L 13 hi13 hT
        rw [hTHigh13] at h
        exact zero_quotient_sum _ _ h
      have hRBound : R U L 13 + carry (R U L) (L - 14) ≤ 9 := by
        have h : carry (R U L) (L - 13) =
            (R U L 13 + carry (R U L) (L - 14)) / 10 :=
          high_step (R U L) L 13 hi13 hR
        rw [hRHigh13] at h
        exact zero_quotient_sum _ _ h
      have hREmission : R U L 13 = (T U L 13 + 0) % 10 +
          (T U L 13 + carry (T U L) (L - 14)) % 10 := by
        have h : R U L 13 = (T U L 13 + carry (T U L) 13) % 10 +
            (T U L 13 + carry (T U L) (L - 14)) % 10 :=
          ng_step (T U L) L 13 hi13 hT hcT
        rw [hTLow13] at h
        exact h
      have hTSmall : T U L 13 ≤ 4 :=
        zero_cut_half_bound _ _ _ _ hTBound hRBound hREmission
      have hUCut : 1 = (U 13 + carry U (L - 14)) / 10 := by
        have h : carry U (L - 13) = (U 13 + carry U (L - 14)) / 10 :=
          high_step U L 13 hi13 hU
        rw [hUHigh13] at h
        exact h
      have hTEmission : T U L 13 = (U 13 + 0) % 10 +
          (U 13 + carry U (L - 14)) % 10 := by
        have h : T U L 13 = (U 13 + carry U 13) % 10 +
            (U 13 + carry U (L - 14)) % 10 :=
          ng_step U L 13 hi13 hU hcU
        rw [hULow13] at h
        exact h
      have hMiddle := one_cut_small_emission _ _ _ (hU.2.2.1 13 hi13)
        (row_bit U L hU _ (Nat.sub_le L 14)) hUCut hTEmission hTSmall
      exact False.elim (gap_not_middle _ hGap hMiddle)
    · exact hSeven
  have hWeighted := hQ12formula
  rw [hQ12] at hWeighted
  obtain ⟨hTHigh13, hRHigh13⟩ :=
    weighted_seven_one _ _ hTBit13 hRBit13 hWeighted
  exact ⟨hQ12, hUHigh13, hTHigh13, hRHigh13⟩

theorem actual196_0001000_ten_eight_eighteen_zero_twelfth_seven
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →
    (
    (
    OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 = 9 → columnSum d L 11 ≤ 9) ∧
    Q (columnSum d L) L 9 ≠ 9 ∧
    (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6) ∧
    ThirtyOneSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10))
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 11 = 0 ∧ Q (columnSum d L) L 11 = 7 ∧
      carry (columnSum d L) (L - 12) = 0 ∧
      carry (T (columnSum d L) L) (L - 12) = 0 ∧
      carry (R (columnSum d L) L) (L - 12) = 0 ∧
      columnSum d L 12 ≤ 2)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 12 = 0 →
      Q (columnSum d L) L 12 = 7 ∧
      carry (columnSum d L) (L - 13) = 1 ∧
      carry (T (columnSum d L) L) (L - 13) = 1 ∧
      carry (R (columnSum d L) L) (L - 13) = 1) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightEighteenQFiveNineZeroTail.actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrior, ?_⟩
  intro hUten hQnine hQten hk hUtwelve
  obtain ⟨hUeleven, hQeleven, hUHigh12, hTHigh12, _hRHigh12, _hUtwelveBound⟩ :=
    hPrior.2 hUten hQnine hQten hk
  have hEarlier :=
    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hLseventeen, _hQsix, _hQseven, hQeight, _hPaired,
    a, p, V, W, ha, hp, hV, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
    _hA8, hA9, hP8, hP9, hP10lo, hP10hi, hU10eq, hPCut10⟩ := hEarlier
  have hA : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hQad : Admissible L (Q (columnSum d L) L) := by
    simpa only [nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hR
  have hW := width_sixteen V W hV hWV
  obtain ⟨hPten, hPeleven, hPtwelve, hP13upper, hU13eq, hUHigh13⟩ :=
    incoming_zero_data (columnSum p W) (columnSum d L) W L hW hLW hP hU
      hGrowP hcU hPU hP8 hP9 hP10lo hP10hi hU10eq hPCut10 hUten hUeleven hUtwelve
  have hP13lower : 4 ≤ columnSum p W 13 :=
    ancestor_thirteen_lower (columnSum a V) (columnSum p W) V hV hA hGrowA hAP
      hA9 hPten hPeleven hPtwelve
  have hGap := incoming_gap _ _ hP13lower hP13upper hU13eq
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hAdjacent11 := hFuture.1 11
    (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 12 < 17) hLseventeen)
      (Nat.lt_succ_self L))
  exact physical_zero_twelfth_seven (columnSum d L) L hLseventeen hU hT hR hQad
    hcU hcT hcR hg hUeleven hQeight hQnine hQten hQeleven hk
    hUHigh12 hTHigh12 hUtwelve hUHigh13 hGap hAdjacent11

#print axioms actual196_0001000_ten_eight_eighteen_zero_twelfth_seven

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenZeroTwelfthSeven
