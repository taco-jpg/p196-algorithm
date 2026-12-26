import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenZeroTwelfthSeven

/-!
SOURCE_ONLY_UNCOMPILED. This source preserves the full original seventeen-binder,
fourteen-premise endpoint and five conclusion implications. It retains all prior
ZeroTail and conditional twelfth-seven support, then proves U12=0 on the same
(9,5,9,0) branch. The U12=1 and U12=2 cases are excluded using the one actual
incoming A/P witness and actual Q-to-B-to-C-to-D history. No original tuple
is removed and no full-word realization is asserted.

The ZeroTail source has genuine independent static approval; its native object
and this source's TwelfthSeven dependency remain pending. QFiveSix is separately
accepted at29f704. Historical pending-source records are not rewritten.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero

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

private theorem future_one_nine_scalar (b c j x y d e : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hj : j = (9 + b) / 10)
    (hx : x = 3 + j)
    (hy : y = 9 + (9 + b) % 10)
    (hd : d = (x + 1) % 10 + (x + (y + c) / 10) % 10)
    (he : e = y % 10 + (y + c) % 10)
    (hdSmall : d ≤ 9) (heSmall : e ≤ 9) : False := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with hzero | hone <;> subst b <;> omega

private theorem future_prefix_scalar (b c x y : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = (16 + 1) % 10 + (16 + b) % 10)
    (hy : y = (x + 1) % 10 + (x + c) % 10)
    (hySmall : y ≤ 9) :
    x = 13 + b ∧ (b = 1 → c = 0) := by omega

private theorem future_large_scalar (x b c y : Nat)
    (hxlo : 14 ≤ x) (hxhi : x ≤ 16) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = (x + 1) % 10 + (x + b) % 10)
    (hz : 0 = (y + c) / 10) :
    x = 14 ∧ b = 0 ∧ y = 9 ∧ c = 0 := by omega

private theorem future_small_scalar (x b c y d : Nat)
    (hxlo : 1 ≤ x) (hxhi : x ≤ 2) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = (x + 1) % 10 + (x + b) % 10)
    (hd : d = (y + 1) % 10 + (y + c) % 10)
    (hdSmall : d ≤ 9) : x = 1 := by omega

private theorem future_zero_cut_scalar (x b c y : Nat)
    (hxlo : 6 ≤ x) (hxhi : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hxcut : 0 = (x + b) / 10)
    (hy : y = (x + 1) % 10 + (x + b) % 10)
    (hycut : 0 = (y + c) / 10) :
    x = 9 ∧ b = 0 ∧ y = 9 ∧ c = 0 := by omega

private theorem three_zero_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 0 = (u + a) / 10) (ht : 0 = (t + b) / 10)
    (hr : 0 = (r + c) / 10)
    (hT : t = u % 10 + (u + a) % 10)
    (hR : r = t % 10 + (t + b) % 10)
    (hQ : q = r % 10 + (r + c) % 10) :
    u ≤ 2 ∧ t = 2 * u + a ∧ r = 4 * u + 2 * a + b ∧
    q = 8 * u + 4 * a + 2 * b + c ∧ t ≤ 9 ∧ r ≤ 9 := by
  have huSmall : u + a < 10 := by omega
  have htSmall : t + b < 10 := by omega
  have hrSmall : r + c < 10 := by omega
  have hu' : u < 10 := by omega
  have ht' : t < 10 := by omega
  have hr' : r < 10 := by omega
  rw [Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt huSmall] at hT
  rw [Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt htSmall] at hR
  rw [Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hrSmall] at hQ
  omega

private theorem three_011_scalar (u t r q a b c : Nat)
    (huBound : u ≤ 6) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 0 = (u + a) / 10) (ht : 1 = (t + b) / 10)
    (hr : 1 = (r + c) / 10)
    (hT : t = u % 10 + (u + a) % 10)
    (hR : r = t % 10 + (t + b) % 10)
    (hQ : q = r % 10 + (r + c) % 10) :
    u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
  have huSmall : u + a < 10 := by
    clear huBound ha hb hc ht hr hT hR hQ
    omega
  have huSmall' : u < 10 := by omega
  rw [Nat.mod_eq_of_lt huSmall', Nat.mod_eq_of_lt huSmall] at hT
  have htBound : t ≤ 13 := by omega
  by_cases htSmall : t < 10
  · have htNine : t = 9 := by omega
    have hbOne : b = 1 := by omega
    rcases htNine with rfl
    rcases hbOne with rfl
    have hrNine : r = 9 := hR
    rcases hrNine with rfl
    have hcOne : c = 1 := by omega
    rcases hcOne with rfl
    have hqNine : q = 9 := hQ
    rcases hqNine with rfl
    have huFour : u = 4 := by omega
    have haOne : a = 1 := by omega
    exact ⟨huFour, rfl, rfl, rfl, haOne, rfl, rfl⟩
  · have htTen : 10 ≤ t := by omega
    have htMod : t % 10 = t - 10 := by omega
    have htbMod : (t + b) % 10 = t + b - 10 := by omega
    rw [htMod, htbMod] at hR
    have hrBound : r ≤ 7 := by omega
    omega

private theorem three_111_scalar (u t r q a b c : Nat)
    (huBound : u ≤ 13) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 1 = (u + a) / 10) (ht : 1 = (t + b) / 10)
    (hr : 1 = (r + c) / 10)
    (hT : t = u % 10 + (u + a) % 10)
    (hR : r = t % 10 + (t + b) % 10)
    (hQ : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
  have huLower : 9 ≤ u := by omega
  by_cases huSmall : u < 10
  · have huNine : u = 9 := by omega
    rcases huNine with rfl
    have haOne : a = 1 := by omega
    rcases haOne with rfl
    have htNine : t = 9 := hT
    rcases htNine with rfl
    have hbOne : b = 1 := by omega
    rcases hbOne with rfl
    have hrNine : r = 9 := hR
    rcases hrNine with rfl
    have hcOne : c = 1 := by omega
    rcases hcOne with rfl
    have hqNine : q = 9 := hQ
    rcases hqNine with rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have huTen : 10 ≤ u := by omega
    have huMod : u % 10 = u - 10 := by omega
    have huaMod : (u + a) % 10 = u + a - 10 := by omega
    rw [huMod, huaMod] at hT
    have htBound : t ≤ 7 := by omega
    omega

private theorem one_row_cases_scalar (a b c q k z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hz : z ≤ 1)
    (hq : q = 8 + 4 * a + 2 * b + c)
    (hk : k = (q + z) / 10)
    (hCompatible : Compatible 16 (q % 10 + 7 + k)) :
    (q = 8 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ k = 0) ∨
    (q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ k = 0) ∨
    (q = 11 ∧ a = 0 ∧ b = 1 ∧ c = 1 ∧ k = 1) ∨
    (q = 12 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ k = 1) ∨
    (q = 13 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ k = 1) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases ha' with ha' | ha' <;> subst a
  all_goals rcases hb' with hb' | hb' <;> subst b
  all_goals rcases hc' with hc' | hc' <;> subst c
  all_goals rcases hz' with hz' | hz' <;> subst z
  all_goals subst q
  all_goals subst k
  all_goals revert hCompatible
  all_goals decide

private theorem two_row_scalar (a b c r q : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hr : r = 8 + 2 * a + b) (hz : 0 = (r + c) / 10)
    (hq : q = 16 + 4 * a + 2 * b + c) :
    a = 0 ∧ (q = 16 ∨ q = 17 ∨ q = 18) := by omega

private theorem q_from_nine_emission (q k b : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1)
    (hk : k = (q + b) / 10)
    (h : 9 = (q + 1) % 10 + 6 + k) :
    q = 2 ∨ q = 11 := by
  have hkCases : k = 0 ∨ k = 1 := by omega
  rcases hkCases with rfl | rfl <;> omega

private theorem weighted_two_eleven (u a b c q : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hq : q = 8 * u + 4 * a + 2 * b + c)
    (hcases : q = 2 ∨ q = 11) :
    (u = 0 ∧ q = 2 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 1 ∧ q = 11 ∧ a = 0 ∧ b = 1 ∧ c = 1) := by omega

private theorem bound_quotient_zero (x b : Nat) (hx : x ≤ 6) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by omega

private theorem nine_qcut_zero (k : Nat) (hk : k ≤ 1) (h : 0 = (9 + k) / 10) :
    k = 0 := by omega

private theorem one_growing_remainder (k : Nat) (hk : k ≤ 1) :
    (9 + 1) % 10 + (11 + k) % 10 = 1 + k := by omega

private theorem predecessor_next_upper (p b u : Nat) (hb : b ≤ 1)
    (h : u = (p + 1) % 10 + (13 + b) % 10) : u ≤ 13 := by
  have hm : (p + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
  omega

private theorem one_add_lower (b : Nat) : 1 ≤ 1 + b := by omega

private theorem zero_one_two_of_le (x : Nat) (hx : x ≤ 2) :
    x = 0 ∨ x = 1 ∨ x = 2 := by omega

private theorem future_one_nine_impossible
    (B : Nat → Nat) (N i : Nat) (hi : i + 1 < N)
    (hB : Admissible N B) (hC : Admissible N (T B N))
    (hcB : carry B N = 0) (hcC : carry (T B N) N = 0)
    (hBi : B i = 1) (hBn : B (i + 1) = 9)
    (hBLow : carry B i = 1) (hCLow : carry (T B N) i = 1)
    (hDi : R B N i ≤ 9) (hDn : R B N (i + 1) ≤ 9) : False := by
  have hi' : i < N := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hBHigh := high_step B N (i + 1) hi hB
  rw [hBn] at hBHigh
  have hBLowNext : carry B (i + 1) = 0 := by
    rw [low_step B i, hBi, hBLow]
  have hCi : T B N i = 3 + carry B (N - (i + 1)) := by
    have h : T B N i = (B i + carry B i) % 10 +
        (B i + carry B (N - (i + 1))) % 10 :=
      ng_step B N i hi' hB hcB
    rw [hBi, hBLow] at h
    have hb := row_bit B N hB _ (Nat.sub_le N (i + 1))
    omega
  have hCn : T B N (i + 1) = 9 + (9 + carry B (N - (i + 2))) % 10 := by
    have h : T B N (i + 1) = (B (i + 1) + carry B (i + 1)) % 10 +
        (B (i + 1) + carry B (N - (i + 2))) % 10 :=
      ng_step B N (i + 1) hi hB hcB
    rw [hBn, hBLowNext] at h
    exact h
  have hCLowNext : carry (T B N) (i + 1) = 0 := by
    rw [low_step (T B N) i, hCi, hCLow]
    have hb := row_bit B N hB _ (Nat.sub_le N (i + 1))
    omega
  have hCHigh := high_step (T B N) N (i + 1) hi hC
  have hDEq : R B N i = (T B N i + 1) % 10 +
      (T B N i + (T B N (i + 1) + carry (T B N) (N - (i + 2))) / 10) % 10 := by
    have h : R B N i = (T B N i + carry (T B N) i) % 10 +
        (T B N i + carry (T B N) (N - (i + 1))) % 10 :=
      ng_step (T B N) N i hi' hC hcC
    rw [hCLow, hCHigh] at h
    exact h
  have hDNext : R B N (i + 1) = T B N (i + 1) % 10 +
      (T B N (i + 1) + carry (T B N) (N - (i + 2))) % 10 := by
    have h : R B N (i + 1) = (T B N (i + 1) + carry (T B N) (i + 1)) % 10 +
        (T B N (i + 1) + carry (T B N) (N - (i + 2))) % 10 :=
      ng_step (T B N) N (i + 1) hi hC hcC
    rw [hCLowNext] at h
    exact h
  exact future_one_nine_scalar _ _ _ _ _ _ _
    (row_bit B N hB _ (Nat.sub_le N (i + 2)))
    (row_bit (T B N) N hC _ (Nat.sub_le N (i + 2)))
    hBHigh hCi hCn hDEq hDNext hDi hDn

private theorem future_small_is_one
    (B : Nat → Nat) (N i : Nat) (hi : i < N)
    (hB : Admissible N B) (hC : Admissible N (T B N))
    (hcB : carry B N = 0) (hcC : carry (T B N) N = 0)
    (hlo : 1 ≤ B i) (hhi : B i ≤ 2)
    (hBLow : carry B i = 1) (hCLow : carry (T B N) i = 1)
    (hD : R B N i ≤ 9) : B i = 1 := by
  have hCEq : T B N i = (B i + 1) % 10 +
      (B i + carry B (N - (i + 1))) % 10 := by
    have h := ng_step B N i hi hB hcB
    rw [hBLow] at h
    exact h
  have hDEq : R B N i = (T B N i + 1) % 10 +
      (T B N i + carry (T B N) (N - (i + 1))) % 10 := by
    have h := ng_step (T B N) N i hi hC hcC
    rw [hCLow] at h
    exact h
  exact future_small_scalar _ _ _ _ _ hlo hhi
    (row_bit B N hB _ (Nat.sub_le N (i + 1)))
    (row_bit (T B N) N hC _ (Nat.sub_le N (i + 1))) hCEq hDEq hD

private theorem future_zero_cuts_nine
    (B : Nat → Nat) (N i : Nat) (hi : i < N)
    (hB : Admissible N B) (hC : Admissible N (T B N))
    (hcB : carry B N = 0)
    (hlo : 6 ≤ B i) (hBLow : carry B i = 1)
    (hBHigh : carry B (N - i) = 0)
    (hCHigh : carry (T B N) (N - i) = 0) :
    B i = 9 ∧ carry B (N - (i + 1)) = 0 ∧
    T B N i = 9 ∧ carry (T B N) (N - (i + 1)) = 0 := by
  have hBEq := high_step B N i hi hB
  rw [hBHigh] at hBEq
  have hCEq := high_step (T B N) N i hi hC
  rw [hCHigh] at hCEq
  have hEmission : T B N i = (B i + 1) % 10 +
      (B i + carry B (N - (i + 1))) % 10 := by
    have h := ng_step B N i hi hB hcB
    rw [hBLow] at h
    exact h
  exact future_zero_cut_scalar _ _ _ _ hlo (hB.2.2.1 i hi)
    (row_bit B N hB _ (Nat.sub_le N (i + 1)))
    (row_bit (T B N) N hC _ (Nat.sub_le N (i + 1)))
    hBEq hEmission hCEq

private theorem future_prefix
    (B : Nat → Nat) (N : Nat) (hN : 13 < N)
    (hB : Admissible N B) (hC : Admissible N (T B N))
    (hcB : carry B N = 0) (hcC : carry (T B N) N = 0)
    (hB9 : B 9 = 5) (hB10 : B 10 = 14) (hB11 : B 11 = 16)
    (hD11 : R B N 11 ≤ 9) :
    carry B 12 = 1 ∧ carry (T B N) 12 = 1 ∧
    T B N 11 = 13 + carry B (N - 12) ∧
    (carry B (N - 12) = 1 → carry (T B N) (N - 12) = 0) := by
  have hi9 : 9 < N := by omega
  have hi10 : 10 < N := by omega
  have hi11 : 11 < N := by omega
  have hBLow10 : carry B 10 = 0 := by
    rw [low_step B 9, hB9]
    exact small_sum_div _ _ (by decide) (row_bit B N hB 9 (Nat.le_of_lt hi9))
  have hBLow11 : carry B 11 = 1 := by
    rw [low_step B 10, hB10, hBLow10]
  have hBLow12 : carry B 12 = 1 := by
    rw [low_step B 11, hB11, hBLow11]
  have hBHigh11 : carry B (N - 11) = 1 := by
    rw [high_step B N 11 hi11 hB, hB11]
    change (16 + carry B (N - 12)) / 10 = 1
    have hb := row_bit B N hB _ (Nat.sub_le N 12)
    omega
  have hBHigh10 : carry B (N - 10) = 1 := by
    rw [high_step B N 10 hi10 hB, hB10, hBHigh11]
  have hC9 : T B N 9 = 11 + carry B 9 := by
    have h := ng_step B N 9 hi9 hB hcB
    change T B N 9 = _ at h
    rw [hB9, hBHigh10] at h
    have hb := row_bit B N hB 9 (Nat.le_of_lt hi9)
    have hmod : (5 + carry B 9) % 10 = 5 + carry B 9 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at h
    omega
  have hCLow10 : carry (T B N) 10 = 1 := by
    rw [low_step (T B N) 9, hC9]
    have hb := row_bit B N hB 9 (Nat.le_of_lt hi9)
    have hc := row_bit (T B N) N hC 9 (Nat.le_of_lt hi9)
    omega
  have hC10 : T B N 10 = 9 := by
    have h := ng_step B N 10 hi10 hB hcB
    rw [hB10, hBLow10, hBHigh11] at h
    exact h
  have hCLow11 : carry (T B N) 11 = 1 := by
    rw [low_step (T B N) 10, hC10, hCLow10]
  have hC11 : T B N 11 = (16 + 1) % 10 + (16 + carry B (N - 12)) % 10 := by
    have h := ng_step B N 11 hi11 hB hcB
    rw [hB11, hBLow11] at h
    exact h
  have hDEq : R B N 11 = (T B N 11 + 1) % 10 +
      (T B N 11 + carry (T B N) (N - 12)) % 10 := by
    have h := ng_step (T B N) N 11 hi11 hC hcC
    rw [hCLow11] at h
    exact h
  obtain ⟨hC11Eq, hCut⟩ := future_prefix_scalar _ _ _ _
    (row_bit B N hB _ (Nat.sub_le N 12))
    (row_bit (T B N) N hC _ (Nat.sub_le N 12)) hC11 hDEq hD11
  have hCLow12 : carry (T B N) 12 = 1 := by
    rw [low_step (T B N) 11, hC11Eq, hCLow11]
    have hb := row_bit B N hB _ (Nat.sub_le N 12)
    omega
  exact ⟨hBLow12, hCLow12, hC11Eq, hCut⟩

private theorem future_large_twelve
    (B : Nat → Nat) (N : Nat) (hi : 12 < N)
    (hB : Admissible N B) (hC : Admissible N (T B N))
    (hcB : carry B N = 0) (hLow : carry B 12 = 1)
    (hCut : carry B (N - 12) = 1 → carry (T B N) (N - 12) = 0)
    (hlo : 14 ≤ B 12) (hhi : B 12 ≤ 16) :
    B 12 = 14 ∧ carry B (N - 13) = 0 ∧
    T B N 12 = 9 ∧ carry (T B N) (N - 13) = 0 := by
  have hBHigh : carry B (N - 12) = 1 := by
    rw [high_step B N 12 hi hB]
    change (B 12 + carry B (N - 13)) / 10 = 1
    have hb := row_bit B N hB _ (Nat.sub_le N 13)
    omega
  have hCHigh := hCut hBHigh
  have hCEq := high_step (T B N) N 12 hi hC
  rw [hCHigh] at hCEq
  have hEmission : T B N 12 = (B 12 + 1) % 10 +
      (B 12 + carry B (N - 13)) % 10 := by
    have h := ng_step B N 12 hi hB hcB
    rw [hLow] at h
    exact h
  exact future_large_scalar _ _ _ _ hlo hhi
    (row_bit B N hB _ (Nat.sub_le N 13))
    (row_bit (T B N) N hC _ (Nat.sub_le N 13)) hEmission hCEq

private theorem physical_three_zero
    (U : Nat → Nat) (L i : Nat) (hi : i < L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hlU : carry U i = 0) (hlT : carry (T U L) i = 0)
    (hlR : carry (R U L) i = 0)
    (hkU : carry U (L - i) = 0) (hkT : carry (T U L) (L - i) = 0)
    (hkR : carry (R U L) (L - i) = 0) :
    U i ≤ 2 ∧ T U L i = 2 * U i + carry U (L - (i + 1)) ∧
    R U L i = 4 * U i + 2 * carry U (L - (i + 1)) + carry (T U L) (L - (i + 1)) ∧
    Q U L i = 8 * U i + 4 * carry U (L - (i + 1)) +
      2 * carry (T U L) (L - (i + 1)) + carry (R U L) (L - (i + 1)) ∧
    T U L i ≤ 9 ∧ R U L i ≤ 9 := by
  have hUHigh := high_step U L i hi hU
  have hTHigh := high_step (T U L) L i hi hT
  have hRHigh := high_step (R U L) L i hi hR
  rw [hkU] at hUHigh
  rw [hkT] at hTHigh
  rw [hkR] at hRHigh
  have hTe : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    have h := ng_step U L i hi hU hcU
    rw [hlU] at h
    exact h
  have hRe : R U L i = T U L i % 10 +
      (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    have h := ng_step (T U L) L i hi hT hcT
    rw [hlT] at h
    exact h
  have hQe : Q U L i = R U L i % 10 +
      (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    have h := ng_step (R U L) L i hi hR hcR
    rw [hlR] at h
    exact h
  exact three_zero_scalar _ _ _ _ _ _ _ 
    (row_bit U L hU _ (Nat.sub_le L (i + 1)))
    (row_bit (T U L) L hT _ (Nat.sub_le L (i + 1)))
    (row_bit (R U L) L hR _ (Nat.sub_le L (i + 1)))
    hUHigh hTHigh hRHigh hTe hRe hQe

private theorem physical_three_011
    (U : Nat → Nat) (L i : Nat) (hi : i < L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hlU : carry U i = 0) (hlT : carry (T U L) i = 0)
    (hlR : carry (R U L) i = 0)
    (hBound : U i ≤ 6)
    (hkU : carry U (L - i) = 0) (hkT : carry (T U L) (L - i) = 1)
    (hkR : carry (R U L) (L - i) = 1) :
    U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧ Q U L i = 9 ∧
    carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
    carry (R U L) (L - (i + 1)) = 1 := by
  have hUHigh := high_step U L i hi hU
  have hTHigh := high_step (T U L) L i hi hT
  have hRHigh := high_step (R U L) L i hi hR
  rw [hkU] at hUHigh
  rw [hkT] at hTHigh
  rw [hkR] at hRHigh
  have hTe : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    have h := ng_step U L i hi hU hcU
    rw [hlU] at h
    exact h
  have hRe : R U L i = T U L i % 10 +
      (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    have h := ng_step (T U L) L i hi hT hcT
    rw [hlT] at h
    exact h
  have hQe : Q U L i = R U L i % 10 +
      (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    have h := ng_step (R U L) L i hi hR hcR
    rw [hlR] at h
    exact h
  exact three_011_scalar _ _ _ _ _ _ _ hBound
    
    (row_bit U L hU _ (Nat.sub_le L (i + 1)))
    (row_bit (T U L) L hT _ (Nat.sub_le L (i + 1)))
    (row_bit (R U L) L hR _ (Nat.sub_le L (i + 1)))
    hUHigh hTHigh hRHigh hTe hRe hQe

private theorem physical_three_111
    (U : Nat → Nat) (L i : Nat) (hi : i < L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hlU : carry U i = 0) (hlT : carry (T U L) i = 0)
    (hlR : carry (R U L) i = 0)
    (hBound : U i ≤ 13)
    (hkU : carry U (L - i) = 1) (hkT : carry (T U L) (L - i) = 1)
    (hkR : carry (R U L) (L - i) = 1) :
    U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ Q U L i = 9 ∧
    carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
    carry (R U L) (L - (i + 1)) = 1 := by
  have hUHigh := high_step U L i hi hU
  have hTHigh := high_step (T U L) L i hi hT
  have hRHigh := high_step (R U L) L i hi hR
  rw [hkU] at hUHigh
  rw [hkT] at hTHigh
  rw [hkR] at hRHigh
  have hTe : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    have h := ng_step U L i hi hU hcU
    rw [hlU] at h
    exact h
  have hRe : R U L i = T U L i % 10 +
      (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    have h := ng_step (T U L) L i hi hT hcT
    rw [hlT] at h
    exact h
  have hQe : Q U L i = R U L i % 10 +
      (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    have h := ng_step (R U L) L i hi hR hcR
    rw [hlR] at h
    exact h
  exact three_111_scalar _ _ _ _ _ _ _ hBound
    
    (row_bit U L hU _ (Nat.sub_le L (i + 1)))
    (row_bit (T U L) L hT _ (Nat.sub_le L (i + 1)))
    (row_bit (R U L) L hR _ (Nat.sub_le L (i + 1)))
    hUHigh hTHigh hRHigh hTe hRe hQe

private theorem actual_low_prefix
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hU11 : U 11 = 0) (hUHigh12 : carry U (L - 12) = 0)
    (hTHigh12 : carry (T U L) (L - 12) = 0) :
    carry U 12 = 0 ∧ carry (T U L) 12 = 0 ∧ carry (R U L) 12 = 0 := by
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 17) hL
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
  exact ⟨hULow12, hTLow12, hRLow12⟩

private theorem q_future_prefix
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hQad : Admissible L (Q U L)) (hg : carry (Q U L) L = 1)
    (hQ8 : Q U L 8 = 0) (hQ9 : Q U L 9 = 5)
    (hQ10 : Q U L 10 = 9) (hQ11 : Q U L 11 = 7)
    (hk : carry (Q U L) (L - 10) = 0) :
    carry (Q U L) 12 = 0 ∧ nextColumns (Q U L) L 9 = 5 ∧
    nextColumns (Q U L) L 10 = 14 ∧ nextColumns (Q U L) L 11 = 16 := by
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 17) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 17) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 17) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 17) hL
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
  have hQHigh9 : carry (Q U L) (L - 9) = 0 := by
    rw [high_step (Q U L) L 9 hi9 hQad, hQ9, hk]
  have hQHigh11 : carry (Q U L) (L - 11) = 0 := by
    have h : carry (Q U L) (L - 10) =
        (Q U L 10 + carry (Q U L) (L - 11)) / 10 :=
      high_step (Q U L) L 10 hi10 hQad
    rw [hk, hQ10] at h
    exact zero_nine_carry _
      (row_bit (Q U L) L hQad _ (Nat.sub_le L 11)) h
  have hB9 : nextColumns (Q U L) L 9 = 5 := by
    have h := grow_step (Q U L) L 8 hi9 hQad hg
    rw [hQ9, hQLow9, hQ8, hQHigh9] at h
    exact h
  have hB10 : nextColumns (Q U L) L 10 = 14 := by
    have h := grow_step (Q U L) L 9 hi10 hQad hg
    rw [hQ10, hQLow10, hQ9, hk] at h
    exact h
  have hB11 : nextColumns (Q U L) L 11 = 16 := by
    have h := grow_step (Q U L) L 10 hi11 hQad hg
    rw [hQ11, hQLow11, hQ10, hQHigh11] at h
    exact h
  exact ⟨hQLow12, hB9, hB10, hB11⟩

private theorem incoming_prefix
    (P U : Nat → Nat) (W L : Nat) (hW : 16 ≤ W) (_hLW : L = W + 1)
    (hP : Admissible W P) (_hU : Admissible L U)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hP10lo : 9 ≤ P 10) (hP10hi : P 10 ≤ 13)
    (hU10eq : U 10 = P 10 % 10) (hPCut10 : carry P (W - 10) = 1)
    (hU10 : U 10 = 9) (hU11 : U 11 = 0) :
    P 10 = 9 ∧ P 11 = 10 ∧ carry P 12 = 1 ∧ carry P (W - 11) = 1 := by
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
  exact ⟨hP10, hP11, hLow12, hPCut11⟩

private theorem a11_delay_bounds (a b : Nat) (ha : a = 4 ∨ a = 13) (hb : b ≤ 1) :
    3 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 5 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem a12_ten_cases (a x l b : Nat) (ha : a = 4 ∨ a = 13)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 10 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 6 ∨ x = 15 := by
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

private theorem a13_nine_cases (a x l b : Nat) (ha : a = 6 ∨ a = 15)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 9 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 3 ∨ x = 12 := by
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

private theorem delay_five_fourteen (a b : Nat) (ha : a = 5 ∨ a = 14) (hb : b ≤ 1) :
    4 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 6 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem delay_six_fifteen (a b : Nat) (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem delay_three_twelve (a b : Nat) (ha : a = 3 ∨ a = 12) (hb : b ≤ 1) :
    (a + b) % 10 ≤ 4 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem parent_next_bounds
    (A P : Nat → Nat) (V i lo hi : Nat) (hIndex : i + 1 < V)
    (hA : Admissible V A) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hlo : lo ≤ (A i + carry A (V - (i + 1))) % 10)
    (hhi : (A i + carry A (V - (i + 1))) % 10 ≤ hi) :
    lo ≤ P (i + 1) ∧ P (i + 1) ≤ 9 + hi := by
  have h := grow_step A V i hIndex hA hGrowA
  rw [hAP (i + 1) (Nat.lt_trans hIndex (Nat.lt_succ_self V))] at h
  have hm : (A (i + 1) + carry A (i + 1)) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  omega

private theorem ancestor_common
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA9 : A 9 = 3 ∨ A 9 = 12)
    (hP10 : P 10 = 9) (hP11 : P 11 = 10) :
    (A 10 = 6 ∨ A 10 = 15) ∧ (A 11 = 4 ∨ A 11 = 13) ∧ 3 ≤ P 12 := by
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
  have hDelay := a11_delay_bounds _ _ hA11
    (row_bit A V hA _ (Nat.sub_le V 12))
  have hBounds := parent_next_bounds A P V 11 3 5 hi12 hA hGrowA hAP
    hDelay.1 hDelay.2
  exact ⟨hA10, hA11, hBounds.1⟩

private theorem ancestor_twelve_nine
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPrev : A 11 = 4 ∨ A 11 = 13) (hP : P 12 = 9) : A 12 = 5 ∨ A 12 = 14 := by
  have hi : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 15) hV
  have hp : 11 < V := Nat.lt_of_lt_of_le (by decide : 11 < 15) hV
  have h : nextColumns A V 12 = (A 12 + carry A 12) % 10 +
      (A 11 + carry A (V - 12)) % 10 :=
    grow_step A V 11 hi hA hGrowA
  rw [hAP 12 (Nat.lt_trans hi (Nat.lt_succ_self V)), hP,
    low_step A 11, high_step A V 12 hi hA] at h
  exact a12_cases _ _ _ _ hPrev (hA.2.2.1 12 hi)
    (row_bit A V hA 11 (Nat.le_of_lt hp))
    (row_bit A V hA _ (Nat.sub_le V 13)) h

private theorem ancestor_twelve_ten
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPrev : A 11 = 4 ∨ A 11 = 13) (hP : P 12 = 10) : A 12 = 6 ∨ A 12 = 15 := by
  have hi : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 15) hV
  have hp : 11 < V := Nat.lt_of_lt_of_le (by decide : 11 < 15) hV
  have h : nextColumns A V 12 = (A 12 + carry A 12) % 10 +
      (A 11 + carry A (V - 12)) % 10 :=
    grow_step A V 11 hi hA hGrowA
  rw [hAP 12 (Nat.lt_trans hi (Nat.lt_succ_self V)), hP,
    low_step A 11, high_step A V 12 hi hA] at h
  exact a12_ten_cases _ _ _ _ hPrev (hA.2.2.1 12 hi)
    (row_bit A V hA 11 (Nat.le_of_lt hp))
    (row_bit A V hA _ (Nat.sub_le V 13)) h

private theorem ancestor_thirteen_nine
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPrev : A 12 = 6 ∨ A 12 = 15) (hP : P 13 = 9) : A 13 = 3 ∨ A 13 = 12 := by
  have hi : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 15) hV
  have hp : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 15) hV
  have h : nextColumns A V 13 = (A 13 + carry A 13) % 10 +
      (A 12 + carry A (V - 13)) % 10 :=
    grow_step A V 12 hi hA hGrowA
  rw [hAP 13 (Nat.lt_trans hi (Nat.lt_succ_self V)), hP,
    low_step A 12, high_step A V 13 hi hA] at h
  exact a13_nine_cases _ _ _ _ hPrev (hA.2.2.1 13 hi)
    (row_bit A V hA 12 (Nat.le_of_lt hp))
    (row_bit A V hA _ (Nat.sub_le V 14)) h

private abbrev FutureB (U : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (Q U L) L

private structure TailFrame (A P U : Nat → Nat) (V W L : Nat) : Prop where
  hV : 15 ≤ V
  hW : 16 ≤ W
  hL : 17 ≤ L
  hWV : W = V + 1
  hLW : L = W + 1
  hA : Admissible V A
  hP : Admissible W P
  hU : Admissible L U
  hT : Admissible L (T U L)
  hR : Admissible L (R U L)
  hQad : Admissible L (Q U L)
  hB : Admissible (L + 1) (FutureB U L)
  hC : Admissible (L + 1) (T (FutureB U L) (L + 1))
  hGrowA : carry A V = 1
  hGrowP : carry P W = 1
  hcU : carry U L = 0
  hcT : carry (T U L) L = 0
  hcR : carry (R U L) L = 0
  hg : carry (Q U L) L = 1
  hcB : carry (FutureB U L) (L + 1) = 0
  hcC : carry (T (FutureB U L) (L + 1)) (L + 1) = 0
  hAP : ∀ i, i < V + 1 → nextColumns A V i = P i
  hPU : ∀ i, i < W + 1 → nextColumns P W i = U i
  hD : ∀ i, i < L + 1 → R (FutureB U L) (L + 1) i ≤ 9
  hCompatible : Compatible (FutureB U L 11) (FutureB U L 12)
  hA11 : A 11 = 4 ∨ A 11 = 13
  hP11 : P 11 = 10
  hP12Lower : 3 ≤ P 12
  hPLow12 : carry P 12 = 1
  hULow12 : carry U 12 = 0
  hTLow12 : carry (T U L) 12 = 0
  hRLow12 : carry (R U L) 12 = 0
  hQLow12 : carry (Q U L) 12 = 0
  hUHigh12 : carry U (L - 12) = 0
  hTHigh12 : carry (T U L) (L - 12) = 0
  hRHigh12 : carry (R U L) (L - 12) = 0
  hQ11 : Q U L 11 = 7
  hB9 : FutureB U L 9 = 5
  hB10 : FutureB U L 10 = 14
  hB11 : FutureB U L 11 = 16

private theorem indexL (L i : Nat) (hL : 17 ≤ L) (hi : i < 17) : i < L :=
  Nat.lt_of_lt_of_le hi hL

private theorem indexW (W i : Nat) (hW : 16 ≤ W) (hi : i < 16) : i < W :=
  Nat.lt_of_lt_of_le hi hW

private theorem indexV (V i : Nat) (hV : 15 ≤ V) (hi : i < 15) : i < V :=
  Nat.lt_of_lt_of_le hi hV

private theorem one_predecessor_scalar (p b c : Nat)
    (hp : 3 ≤ p) (hp' : p ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : 1 = (p + 1) % 10 + (10 + b) % 10)
    (hh : b = (p + c) / 10) :
    p = 9 ∧ b = 1 ∧ c = 1 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals omega

private theorem two_predecessor_scalar (p b c : Nat)
    (hp : 3 ≤ p) (hp' : p ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : 2 = (p + 1) % 10 + (10 + b) % 10)
    (hh : b = (p + c) / 10) :
    p = 10 ∧ b = 1 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals omega

private theorem one_next_upper (p u : Nat) (hp : 9 ≤ p) (hp' : p ≤ 15)
    (he : u = (p + 1) % 10) : u ≤ 6 := by omega

private theorem two_next_upper (p b c u : Nat)
    (hp : 5 ≤ p) (hp' : p ≤ 16) (_hb : b ≤ 1) (hc : c ≤ 1)
    (hh : b = (p + c) / 10) (he : u = (p + 1) % 10 + b) :
    u ≤ 9 := by omega

private theorem two_next_zero (p b c : Nat)
    (hp : 5 ≤ p) (hp' : p ≤ 16) (hb : b ≤ 1) (hc : c ≤ 1)
    (hh : b = (p + c) / 10) (he : 0 = (p + 1) % 10 + b) :
    p = 9 ∧ b = 0 := by
  have hpCases : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
      p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals revert hh he
  all_goals decide

private theorem two_next_one (p b c : Nat)
    (hp : 5 ≤ p) (hp' : p ≤ 16) (hb : b ≤ 1) (hc : c ≤ 1)
    (hh : b = (p + c) / 10) (he : 1 = (p + 1) % 10 + b) :
    p = 9 ∧ b = 1 ∧ c = 1 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals omega

private theorem nine_predecessor_four (p u : Nat)
    (hp : 9 ≤ p) (hp' : p ≤ 15)
    (he : u = (p + 1) % 10) (hu : u = 4) : p = 13 := by omega

private theorem cut_one_lower (p b : Nat) (hb : b ≤ 1)
    (h : 1 = (p + b) / 10) : 9 ≤ p := by omega

private theorem incoming_one
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L)
    (hu : U 12 = 1) :
    P 12 = 9 ∧ carry P (W - 12) = 1 ∧ carry P (W - 13) = 1 ∧
    carry P 13 = 1 ∧ 9 ≤ P 13 ∧ P 13 ≤ 15 ∧
    U 13 = (P 13 + 1) % 10 ∧ U 13 ≤ 6 := by
  have hi12 := indexW W 12 F.hW (by decide)
  have hi13 := indexW W 13 F.hW (by decide)
  have he := grow_step P W 11 hi12 F.hP F.hGrowP
  rw [F.hPU 12 (Nat.lt_trans hi12 (Nat.lt_succ_self W)), hu,
    F.hPLow12, F.hP11] at he
  have hh := high_step P W 12 hi12 F.hP
  obtain ⟨hP12, hcut12, hcut13⟩ := one_predecessor_scalar _ _ _
    F.hP12Lower (F.hP.2.2.1 12 hi12)
    (row_bit P W F.hP _ (Nat.sub_le W 12))
    (row_bit P W F.hP _ (Nat.sub_le W 13)) he hh
  have hLow13 : carry P 13 = 1 := by
    rw [low_step P 12, hP12, F.hPLow12]
  have hP13Lower : 9 ≤ P 13 := by
    have h := high_step P W 13 hi13 F.hP
    rw [hcut13] at h
    exact cut_one_lower _ _ (row_bit P W F.hP _ (Nat.sub_le W 14)) h
  have hA12 := ancestor_twelve_nine A P V F.hV F.hA F.hGrowA F.hAP F.hA11 hP12
  have hd := delay_five_fourteen _ _ hA12
    (row_bit A V F.hA _ (Nat.sub_le V 13))
  have hb := parent_next_bounds A P V 12 4 6 (indexV V 13 F.hV (by decide))
    F.hA F.hGrowA F.hAP hd.1 hd.2
  have hU13 : U 13 = (P 13 + 1) % 10 := by
    have h := grow_step P W 12 hi13 F.hP F.hGrowP
    rw [F.hPU 13 (Nat.lt_trans hi13 (Nat.lt_succ_self W)), hLow13, hP12, hcut13] at h
    exact h
  exact ⟨hP12, hcut12, hcut13, hLow13, hP13Lower, hb.2, hU13,
    one_next_upper _ _ hP13Lower hb.2 hU13⟩

private theorem incoming_two
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L)
    (hu : U 12 = 2) :
    P 12 = 10 ∧ carry P (W - 12) = 1 ∧ carry P 13 = 1 ∧
    (A 12 = 6 ∨ A 12 = 15) ∧ 5 ≤ P 13 ∧ P 13 ≤ 16 ∧
    U 13 = (P 13 + 1) % 10 + carry P (W - 13) ∧ U 13 ≤ 9 := by
  have hi12 := indexW W 12 F.hW (by decide)
  have hi13 := indexW W 13 F.hW (by decide)
  have he := grow_step P W 11 hi12 F.hP F.hGrowP
  rw [F.hPU 12 (Nat.lt_trans hi12 (Nat.lt_succ_self W)), hu,
    F.hPLow12, F.hP11] at he
  have hh := high_step P W 12 hi12 F.hP
  obtain ⟨hP12, hcut12⟩ := two_predecessor_scalar _ _ _
    F.hP12Lower (F.hP.2.2.1 12 hi12)
    (row_bit P W F.hP _ (Nat.sub_le W 12))
    (row_bit P W F.hP _ (Nat.sub_le W 13)) he hh
  have hLow13 : carry P 13 = 1 := by
    rw [low_step P 12, hP12, F.hPLow12]
  have hA12 := ancestor_twelve_ten A P V F.hV F.hA F.hGrowA F.hAP F.hA11 hP12
  have hd := delay_six_fifteen _ _ hA12
    (row_bit A V F.hA _ (Nat.sub_le V 13))
  have hb := parent_next_bounds A P V 12 5 7 (indexV V 13 F.hV (by decide))
    F.hA F.hGrowA F.hAP hd.1 hd.2
  have hU13 : U 13 = (P 13 + 1) % 10 + carry P (W - 13) := by
    have h := grow_step P W 12 hi13 F.hP F.hGrowP
    rw [F.hPU 13 (Nat.lt_trans hi13 (Nat.lt_succ_self W)), hLow13, hP12] at h
    have hbit := row_bit P W F.hP _ (Nat.sub_le W 13)
    have hr : (10 + carry P (W - 13)) % 10 = carry P (W - 13) := by omega
    rw [hr] at h
    exact h
  have hU13Bound := two_next_upper _ _ _ _ hb.1 hb.2
    (row_bit P W F.hP _ (Nat.sub_le W 13))
    (row_bit P W F.hP _ (Nat.sub_le W 14))
    (high_step P W 13 hi13 F.hP) hU13
  exact ⟨hP12, hcut12, hLow13, hA12, hb.1, hb.2, hU13, hU13Bound⟩

private theorem indexB (L i : Nat) (hL : 17 ≤ L) (hi : i < 18) :
    i < L + 1 := by omega

private theorem below_ten_div (x : Nat) (hx : x ≤ 9) : x / 10 = 0 := by omega

private theorem zero_low_next (q : Nat → Nat) (i : Nat)
    (hl : carry q i = 0) (hx : q i ≤ 9) : carry q (i + 1) = 0 := by
  rw [low_step q i, hl, Nat.add_zero]
  exact below_ten_div _ hx

private theorem frame_future
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L) :
    carry (FutureB U L) 12 = 1 ∧ carry (T (FutureB U L) (L + 1)) 12 = 1 ∧
    T (FutureB U L) (L + 1) 11 = 13 + carry (FutureB U L) (L + 1 - 12) ∧
    (carry (FutureB U L) (L + 1 - 12) = 1 →
      carry (T (FutureB U L) (L + 1)) (L + 1 - 12) = 0) :=
  future_prefix (FutureB U L) (L + 1) (indexB L 13 F.hL (by decide))
    F.hB F.hC F.hcB F.hcC F.hB9 F.hB10 F.hB11 (F.hD 11 (indexB L 11 F.hL (by decide)))

private theorem frame_B12
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L) :
    FutureB U L 12 = Q U L 12 % 10 + 7 + carry (Q U L) (L - 12) := by
  have h := grow_step (Q U L) L 11 (indexL L 12 F.hL (by decide)) F.hQad F.hg
  rw [F.hQLow12, F.hQ11] at h
  have hb := row_bit (Q U L) L F.hQad _ (Nat.sub_le L 12)
  have hr : (7 + carry (Q U L) (L - 12)) % 10 =
      7 + carry (Q U L) (L - 12) := by omega
  rw [hr, Nat.add_zero] at h
  exact h.trans (Nat.add_assoc _ _ _).symm

private theorem frame_twelve
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L) :
    U 12 ≤ 2 ∧ T U L 12 = 2 * U 12 + carry U (L - 13) ∧
    R U L 12 = 4 * U 12 + 2 * carry U (L - 13) + carry (T U L) (L - 13) ∧
    Q U L 12 = 8 * U 12 + 4 * carry U (L - 13) +
      2 * carry (T U L) (L - 13) + carry (R U L) (L - 13) ∧
    T U L 12 ≤ 9 ∧ R U L 12 ≤ 9 :=
  physical_three_zero U L 12 (indexL L 12 F.hL (by decide))
    F.hU F.hT F.hR F.hcU F.hcT F.hcR
    F.hULow12 F.hTLow12 F.hRLow12 F.hUHigh12 F.hTHigh12 F.hRHigh12

private theorem twelfth_one_impossible
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L)
    (hu : U 12 = 1) : False := by
  obtain ⟨hP12, hPCut12, hPCut13, hPLow13, hP13lo, hP13hi, hU13eq, hU13hi⟩ :=
    incoming_one A P U V W L F hu
  obtain ⟨_hU12hi, hT12, hR12, hQ12eq, hT12hi, hR12hi⟩ := frame_twelve A P U V W L F
  rw [hu] at hT12 hR12 hQ12eq
  have hUHigh13 : carry U (L - 13) = 0 := by
    rw [high_step U L 13 (indexL L 13 F.hL (by decide)) F.hU]
    exact bound_quotient_zero _ _ hU13hi (row_bit U L F.hU _ (Nat.sub_le L 14))
  have hB12eq := frame_B12 A P U V W L F
  have hCompat := F.hCompatible
  rw [F.hB11, hB12eq] at hCompat
  have hQ12cases := one_row_cases_scalar _ _ _ _ _ _
    (row_bit U L F.hU _ (Nat.sub_le L 13))
    (row_bit (T U L) L F.hT _ (Nat.sub_le L 13))
    (row_bit (R U L) L F.hR _ (Nat.sub_le L 13))
    (row_bit (Q U L) L F.hQad _ (Nat.sub_le L 13))
    hQ12eq (high_step (Q U L) L 12 (indexL L 12 F.hL (by decide)) F.hQad)
    hCompat
  obtain ⟨hBLow12, hCLow12, hC11, hCut⟩ := frame_future A P U V W L F
  have hQ12data : Q U L 12 = 11 ∧ carry (T U L) (L - 13) = 1 ∧
      carry (R U L) (L - 13) = 1 := by
    rcases hQ12cases with h8 | h9 | h11 | h12 | h13
    · have hB12 : FutureB U L 12 = 15 := by
        rw [h8.1, h8.2.2.2.2] at hB12eq
        exact hB12eq
      have hLarge := future_large_twelve (FutureB U L) (L + 1)
        (indexB L 12 F.hL (by decide)) F.hB F.hC F.hcB hBLow12 hCut
        (by rw [hB12]; decide) (by rw [hB12]; decide)
      have hbad := hLarge.1
      rw [hB12] at hbad
      exact False.elim ((by decide : ¬ (15 : Nat) = 14) hbad)
    · have hB12 : FutureB U L 12 = 16 := by
        rw [h9.1, h9.2.2.2.2] at hB12eq
        exact hB12eq
      have hLarge := future_large_twelve (FutureB U L) (L + 1)
        (indexB L 12 F.hL (by decide)) F.hB F.hC F.hcB hBLow12 hCut
        (by rw [hB12]; decide) (by rw [hB12]; decide)
      have hbad := hLarge.1
      rw [hB12] at hbad
      exact False.elim ((by decide : ¬ (16 : Nat) = 14) hbad)
    · exact ⟨h11.1, h11.2.2.1, h11.2.2.2.1⟩
    · have hbad := h12.2.1
      rw [hUHigh13] at hbad
      exact False.elim ((by decide : ¬ (0 : Nat) = 1) hbad)
    · have hbad := h13.2.1
      rw [hUHigh13] at hbad
      exact False.elim ((by decide : ¬ (0 : Nat) = 1) hbad)
  obtain ⟨hQ12, hTHigh13, hRHigh13⟩ := hQ12data
  have hULow13 : carry U 13 = 0 :=
    zero_low_next U 12 F.hULow12 (by rw [hu]; decide)
  have hTLow13 : carry (T U L) 13 = 0 :=
    zero_low_next (T U L) 12 F.hTLow12 hT12hi
  have hRLow13 : carry (R U L) 13 = 0 :=
    zero_low_next (R U L) 12 F.hRLow12 hR12hi
  obtain ⟨hU13, hT13, hR13, hQ13, hUHigh14, hTHigh14, hRHigh14⟩ :=
    physical_three_011 U L 13 (indexL L 13 F.hL (by decide))
      F.hU F.hT F.hR F.hcU F.hcT F.hcR hULow13 hTLow13 hRLow13 hU13hi
      hUHigh13 hTHigh13 hRHigh13
  have hQLow13 : carry (Q U L) 13 = 1 := by
    rw [low_step (Q U L) 12, hQ12, F.hQLow12]
  have hB13eq : FutureB U L 13 = 1 + carry (Q U L) (L - 13) := by
    have h := grow_step (Q U L) L 12 (indexL L 13 F.hL (by decide)) F.hQad F.hg
    rw [hQ13, hQLow13, hQ12] at h
    exact h.trans (one_growing_remainder _ (row_bit (Q U L) L F.hQad _ (Nat.sub_le L 13)))
  have hB13lo : 1 ≤ FutureB U L 13 := by
    rw [hB13eq]
    exact one_add_lower _
  have hB13hi : FutureB U L 13 ≤ 2 := by
    rw [hB13eq]
    have hb := row_bit (Q U L) L F.hQad _ (Nat.sub_le L 13)
    omega
  have hBHigh13 : carry (FutureB U L) (L + 1 - 13) = 0 := by
    rw [high_step (FutureB U L) (L + 1) 13 (indexB L 13 F.hL (by decide)) F.hB]
    exact small_sum_div _ _ (Nat.le_trans hB13hi (by decide))
      (row_bit (FutureB U L) (L + 1) F.hB _ (Nat.sub_le (L + 1) 14))
  have hQHigh12 : carry (Q U L) (L - 12) = 1 := by
    rw [high_step (Q U L) L 12 (indexL L 12 F.hL (by decide)) F.hQad, hQ12]
    change (11 + carry (Q U L) (L - 13)) / 10 = 1
    have hb := row_bit (Q U L) L F.hQad _ (Nat.sub_le L 13)
    omega
  have hB12 : FutureB U L 12 = 9 := by
    rw [hQ12, hQHigh12] at hB12eq
    exact hB12eq
  have hC12 : T (FutureB U L) (L + 1) 12 = 9 := by
    have h := ng_step (FutureB U L) (L + 1) 12 (indexB L 12 F.hL (by decide)) F.hB F.hcB
    rw [hB12, hBLow12, hBHigh13] at h
    exact h
  have hBLow13 : carry (FutureB U L) 13 = 1 := by
    rw [low_step (FutureB U L) 12, hB12, hBLow12]
  have hCLow13 : carry (T (FutureB U L) (L + 1)) 13 = 1 := by
    rw [low_step (T (FutureB U L) (L + 1)) 12, hC12, hCLow12]
  have hB13 : FutureB U L 13 = 1 :=
    future_small_is_one (FutureB U L) (L + 1) 13 (indexB L 13 F.hL (by decide))
      F.hB F.hC F.hcB F.hcC hB13lo hB13hi hBLow13 hCLow13
      (F.hD 13 (indexB L 13 F.hL (by decide)))
  have hQHigh13 : carry (Q U L) (L - 13) = 0 := by
    rw [hB13] at hB13eq
    omega
  have hQHigh14 : carry (Q U L) (L - 14) = 0 := by
    have h := high_step (Q U L) L 13 (indexL L 13 F.hL (by decide)) F.hQad
    rw [hQ13, hQHigh13] at h
    exact zero_nine_carry _ (row_bit (Q U L) L F.hQad _ (Nat.sub_le L 14)) h
  have hP13 : P 13 = 13 := nine_predecessor_four _ _ hP13lo hP13hi hU13eq hU13
  have hPLow14 : carry P 14 = 1 := by
    rw [low_step P 13, hP13, hPLow13]
  have hU14hi : U 14 ≤ 13 := by
    have hi := indexW W 14 F.hW (by decide)
    have h := grow_step P W 13 hi F.hP F.hGrowP
    rw [F.hPU 14 (Nat.lt_trans hi (Nat.lt_succ_self W)), hP13, hPLow14] at h
    exact predecessor_next_upper _ _ _
      (row_bit P W F.hP _ (Nat.sub_le W 14)) h
  have hULow14 : carry U 14 = 0 :=
    zero_low_next U 13 hULow13 (by rw [hU13]; decide)
  have hTLow14 : carry (T U L) 14 = 0 :=
    zero_low_next (T U L) 13 hTLow13 (by rw [hT13]; decide)
  have hRLow14 : carry (R U L) 14 = 0 :=
    zero_low_next (R U L) 13 hRLow13 (by rw [hR13]; decide)
  obtain ⟨_hU14, _hT14, _hR14, hQ14, _hUHigh15, _hTHigh15, _hRHigh15⟩ :=
    physical_three_111 U L 14 (indexL L 14 F.hL (by decide))
      F.hU F.hT F.hR F.hcU F.hcT F.hcR hULow14 hTLow14 hRLow14 hU14hi
      hUHigh14 hTHigh14 hRHigh14
  have hQLow14 : carry (Q U L) 14 = 1 := by
    rw [low_step (Q U L) 13, hQ13, hQLow13]
  have hB14 : FutureB U L 14 = 9 := by
    have h := grow_step (Q U L) L 13 (indexL L 14 F.hL (by decide)) F.hQad F.hg
    rw [hQ14, hQLow14, hQ13, hQHigh14] at h
    exact h
  exact future_one_nine_impossible (FutureB U L) (L + 1) 13
    (indexB L 14 F.hL (by decide)) F.hB F.hC F.hcB F.hcC
    hB13 hB14 hBLow13 hCLow13
    (F.hD 13 (indexB L 13 F.hL (by decide)))
    (F.hD 14 (indexB L 14 F.hL (by decide)))

private theorem twelfth_two_impossible
    (A P U : Nat → Nat) (V W L : Nat) (F : TailFrame A P U V W L)
    (hu : U 12 = 2) : False := by
  obtain ⟨hP12, hPCut12, hPLow13, hA12, hP13lo, hP13hi, hU13eq, _hU13hi⟩ :=
    incoming_two A P U V W L F hu
  obtain ⟨_hU12hi, hT12, hR12, hQ12eq, hT12hi, hR12hi⟩ := frame_twelve A P U V W L F
  rw [hu] at hT12 hR12 hQ12eq
  have hR12cut := high_step (R U L) L 12 (indexL L 12 F.hL (by decide)) F.hR
  rw [F.hRHigh12] at hR12cut
  obtain ⟨hUHigh13, hQ12cases⟩ := two_row_scalar _ _ _ _ _
    (row_bit U L F.hU _ (Nat.sub_le L 13))
    (row_bit (T U L) L F.hT _ (Nat.sub_le L 13))
    (row_bit (R U L) L F.hR _ (Nat.sub_le L 13)) hR12 hR12cut hQ12eq
  have hQ12bounds : 16 ≤ Q U L 12 ∧ Q U L 12 ≤ 18 := by omega
  have hQHigh12 : carry (Q U L) (L - 12) = 1 := by
    rw [high_step (Q U L) L 12 (indexL L 12 F.hL (by decide)) F.hQad]
    change (Q U L 12 + carry (Q U L) (L - 13)) / 10 = 1
    have hb := row_bit (Q U L) L F.hQad _ (Nat.sub_le L 13)
    omega
  have hB12eq := frame_B12 A P U V W L F
  rw [hQHigh12] at hB12eq
  have hB12bounds : 14 ≤ FutureB U L 12 ∧ FutureB U L 12 ≤ 16 := by
    omega
  obtain ⟨hBLow12, hCLow12, _hC11, hCut⟩ := frame_future A P U V W L F
  obtain ⟨hB12, hBHigh13, hC12, hCHigh13⟩ :=
    future_large_twelve (FutureB U L) (L + 1) (indexB L 12 F.hL (by decide))
      F.hB F.hC F.hcB hBLow12 hCut hB12bounds.1 hB12bounds.2
  have hQ12 : Q U L 12 = 16 := by
    rw [hB12] at hB12eq
    omega
  have hTHigh13 : carry (T U L) (L - 13) = 0 := by
    rw [hQ12, hUHigh13] at hQ12eq
    omega
  have hRHigh13 : carry (R U L) (L - 13) = 0 := by
    rw [hQ12, hUHigh13] at hQ12eq
    omega
  have hULow13 : carry U 13 = 0 :=
    zero_low_next U 12 F.hULow12 (by rw [hu]; decide)
  have hTLow13 : carry (T U L) 13 = 0 :=
    zero_low_next (T U L) 12 F.hTLow12 hT12hi
  have hRLow13 : carry (R U L) 13 = 0 :=
    zero_low_next (R U L) 12 F.hRLow12 hR12hi
  have hQLow13 : carry (Q U L) 13 = 1 := by
    rw [low_step (Q U L) 12, hQ12, F.hQLow12]
  have hBLow13 : carry (FutureB U L) 13 = 1 := by
    rw [low_step (FutureB U L) 12, hB12, hBLow12]
  have hCLow13 : carry (T (FutureB U L) (L + 1)) 13 = 1 := by
    rw [low_step (T (FutureB U L) (L + 1)) 12, hC12, hCLow12]
  have hB13eq : FutureB U L 13 =
      (Q U L 13 + 1) % 10 + 6 + carry (Q U L) (L - 13) := by
    have h := grow_step (Q U L) L 12 (indexL L 13 F.hL (by decide)) F.hQad F.hg
    rw [hQLow13, hQ12] at h
    have hb := row_bit (Q U L) L F.hQad _ (Nat.sub_le L 13)
    have hr : (16 + carry (Q U L) (L - 13)) % 10 =
        6 + carry (Q U L) (L - 13) := by omega
    rw [hr] at h
    exact h.trans (Nat.add_assoc _ _ _).symm
  have hB13lo : 6 ≤ FutureB U L 13 := by
    rw [hB13eq]
    omega
  obtain ⟨hB13, hBHigh14, hC13, hCHigh14⟩ :=
    future_zero_cuts_nine (FutureB U L) (L + 1) 13
      (indexB L 13 F.hL (by decide)) F.hB F.hC F.hcB hB13lo hBLow13 hBHigh13 hCHigh13
  have hQ13cases : Q U L 13 = 2 ∨ Q U L 13 = 11 := by
    rw [hB13] at hB13eq
    exact q_from_nine_emission _ _ _ (F.hQad.2.2.1 13 (indexL L 13 F.hL (by decide)))
      (row_bit (Q U L) L F.hQad _ (Nat.sub_le L 14))
      (high_step (Q U L) L 13 (indexL L 13 F.hL (by decide)) F.hQad) hB13eq
  obtain ⟨_hU13bound, _hT13, _hR13, hQ13eq, hT13hi, hR13hi⟩ :=
    physical_three_zero U L 13 (indexL L 13 F.hL (by decide))
      F.hU F.hT F.hR F.hcU F.hcT F.hcR hULow13 hTLow13 hRLow13
      hUHigh13 hTHigh13 hRHigh13
  have hCases := weighted_two_eleven _ _ _ _ _
    (row_bit U L F.hU _ (Nat.sub_le L 14))
    (row_bit (T U L) L F.hT _ (Nat.sub_le L 14))
    (row_bit (R U L) L F.hR _ (Nat.sub_le L 14)) hQ13eq hQ13cases
  rcases hCases with hz | ho
  · have hP13data : P 13 = 9 ∧ carry P (W - 13) = 0 := by
      have h := hU13eq
      rw [hz.1] at h
      exact two_next_zero _ _ _ hP13lo hP13hi
        (row_bit P W F.hP _ (Nat.sub_le W 13))
        (row_bit P W F.hP _ (Nat.sub_le W 14))
        (high_step P W 13 (indexW W 13 F.hW (by decide)) F.hP) h
    obtain ⟨hP13, hPCut13⟩ := hP13data
    have hPCut14 : carry P (W - 14) = 0 := by
      have h := high_step P W 13 (indexW W 13 F.hW (by decide)) F.hP
      rw [hP13, hPCut13] at h
      exact zero_nine_carry _ (row_bit P W F.hP _ (Nat.sub_le W 14)) h
    have hPLow14 : carry P 14 = 1 := by
      rw [low_step P 13, hP13, hPLow13]
    have hU14eq : U 14 = (P 14 + 1) % 10 + 9 := by
      have hi := indexW W 14 F.hW (by decide)
      have h := grow_step P W 13 hi F.hP F.hGrowP
      rw [F.hPU 14 (Nat.lt_trans hi (Nat.lt_succ_self W)),
        hP13, hPCut14, hPLow14] at h
      exact h
    have hUHigh14 := hz.2.2.1
    have hU14hi : U 14 ≤ 9 := by
      have h := high_step U L 14 (indexL L 14 F.hL (by decide)) F.hU
      rw [hUHigh14] at h
      exact sum_bound_left _ _ (zero_quotient_sum _ _ h)
    obtain ⟨hMod, hU14⟩ := plus_nine_bounded _ _ hU14eq hU14hi
    have hP14 : P 14 = 9 :=
      next_mod_zero _ (F.hP.2.2.1 14 (indexW W 14 F.hW (by decide))) hMod
    exact incoming_nine_impossible P U W L F.hLW F.hP F.hU F.hGrowP F.hcU F.hPU
      14 (indexW W 14 F.hW (by decide)) ⟨hP14, hPLow14, hPCut14, hU14, hUHigh14⟩
  · have hP13data : P 13 = 9 ∧ carry P (W - 13) = 1 ∧ carry P (W - 14) = 1 := by
      have h := hU13eq
      rw [ho.1] at h
      exact two_next_one _ _ _ hP13lo hP13hi
        (row_bit P W F.hP _ (Nat.sub_le W 13))
        (row_bit P W F.hP _ (Nat.sub_le W 14))
        (high_step P W 13 (indexW W 13 F.hW (by decide)) F.hP) h
    obtain ⟨hP13, hPCut13, hPCut14⟩ := hP13data
    have hPLow14 : carry P 14 = 1 := by
      rw [low_step P 13, hP13, hPLow13]
    have hA13 := ancestor_thirteen_nine A P V F.hV F.hA F.hGrowA F.hAP hA12 hP13
    have hDelay := delay_three_twelve _ _ hA13
      (row_bit A V F.hA _ (Nat.sub_le V 14))
    have hP14bounds := parent_next_bounds A P V 13 0 4
      (indexV V 14 F.hV (by decide)) F.hA F.hGrowA F.hAP (Nat.zero_le _) hDelay
    have hP14lo : 9 ≤ P 14 := by
      have h := high_step P W 14 (indexW W 14 F.hW (by decide)) F.hP
      rw [hPCut14] at h
      exact cut_one_lower _ _ (row_bit P W F.hP _ (Nat.sub_le W 15)) h
    have hU14eq : U 14 = (P 14 + 1) % 10 := by
      have hi := indexW W 14 F.hW (by decide)
      have h := grow_step P W 13 hi F.hP F.hGrowP
      rw [F.hPU 14 (Nat.lt_trans hi (Nat.lt_succ_self W)),
        hP13, hPCut14, hPLow14] at h
      exact h
    have hU14hi : U 14 ≤ 6 :=
      one_next_upper _ _ hP14lo (Nat.le_trans hP14bounds.2 (by decide)) hU14eq
    have hULow14 : carry U 14 = 0 :=
      zero_low_next U 13 hULow13 (by rw [ho.1]; decide)
    have hTLow14 : carry (T U L) 14 = 0 :=
      zero_low_next (T U L) 13 hTLow13 hT13hi
    have hRLow14 : carry (R U L) 14 = 0 :=
      zero_low_next (R U L) 13 hRLow13 hR13hi
    obtain ⟨hU14, hT14, hR14, hQ14, hUHigh15, hTHigh15, hRHigh15⟩ :=
      physical_three_011 U L 14 (indexL L 14 F.hL (by decide))
        F.hU F.hT F.hR F.hcU F.hcT F.hcR hULow14 hTLow14 hRLow14 hU14hi
        ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2
    have hQ13 := ho.2.1
    have hQLow14 : carry (Q U L) 14 = 1 := by
      rw [low_step (Q U L) 13, hQ13, hQLow13]
    have hB14eq : FutureB U L 14 = 1 + carry (Q U L) (L - 14) := by
      have h := grow_step (Q U L) L 13 (indexL L 14 F.hL (by decide)) F.hQad F.hg
      rw [hQ14, hQLow14, hQ13] at h
      exact h.trans (one_growing_remainder _ (row_bit (Q U L) L F.hQad _ (Nat.sub_le L 14)))
    have hB14lo : 1 ≤ FutureB U L 14 := by
      rw [hB14eq]
      exact one_add_lower _
    have hB14hi : FutureB U L 14 ≤ 2 := by
      rw [hB14eq]
      have hb := row_bit (Q U L) L F.hQad _ (Nat.sub_le L 14)
      omega
    have hBLow14 : carry (FutureB U L) 14 = 1 := by
      rw [low_step (FutureB U L) 13, hB13, hBLow13]
    have hCLow14 : carry (T (FutureB U L) (L + 1)) 14 = 1 := by
      rw [low_step (T (FutureB U L) (L + 1)) 13, hC13, hCLow13]
    have hB14 : FutureB U L 14 = 1 :=
      future_small_is_one (FutureB U L) (L + 1) 14 (indexB L 14 F.hL (by decide))
        F.hB F.hC F.hcB F.hcC hB14lo hB14hi hBLow14 hCLow14
        (F.hD 14 (indexB L 14 F.hL (by decide)))
    have hQHigh14 : carry (Q U L) (L - 14) = 0 := by
      rw [hB14] at hB14eq
      omega
    have hQHigh15 : carry (Q U L) (L - 15) = 0 := by
      have h := high_step (Q U L) L 14 (indexL L 14 F.hL (by decide)) F.hQad
      rw [hQ14, hQHigh14] at h
      exact zero_nine_carry _ (row_bit (Q U L) L F.hQad _ (Nat.sub_le L 15)) h
    have hP14 : P 14 = 13 := nine_predecessor_four _ _ hP14lo
      (Nat.le_trans hP14bounds.2 (by decide)) hU14eq hU14
    have hPLow15 : carry P 15 = 1 := by
      rw [low_step P 14, hP14, hPLow14]
    have hU15hi : U 15 ≤ 13 := by
      have hi := indexW W 15 F.hW (by decide)
      have h := grow_step P W 14 hi F.hP F.hGrowP
      rw [F.hPU 15 (Nat.lt_trans hi (Nat.lt_succ_self W)), hP14, hPLow15] at h
      exact predecessor_next_upper _ _ _
        (row_bit P W F.hP _ (Nat.sub_le W 15)) h
    have hULow15 : carry U 15 = 0 :=
      zero_low_next U 14 hULow14 (by rw [hU14]; decide)
    have hTLow15 : carry (T U L) 15 = 0 :=
      zero_low_next (T U L) 14 hTLow14 (by rw [hT14]; decide)
    have hRLow15 : carry (R U L) 15 = 0 :=
      zero_low_next (R U L) 14 hRLow14 (by rw [hR14]; decide)
    obtain ⟨_hU15, _hT15, _hR15, hQ15, _hUHigh16, _hTHigh16, _hRHigh16⟩ :=
      physical_three_111 U L 15 (indexL L 15 F.hL (by decide))
        F.hU F.hT F.hR F.hcU F.hcT F.hcR hULow15 hTLow15 hRLow15 hU15hi
        hUHigh15 hTHigh15 hRHigh15
    have hQLow15 : carry (Q U L) 15 = 1 := by
      rw [low_step (Q U L) 14, hQ14, hQLow14]
    have hB15 : FutureB U L 15 = 9 := by
      have h := grow_step (Q U L) L 14 (indexL L 15 F.hL (by decide)) F.hQad F.hg
      rw [hQ15, hQLow15, hQ14, hQHigh15] at h
      exact h
    exact future_one_nine_impossible (FutureB U L) (L + 1) 14
      (indexB L 15 F.hL (by decide)) F.hB F.hC F.hcB F.hcC
      hB14 hB15 hBLow14 hCLow14
      (F.hD 14 (indexB L 14 F.hL (by decide)))
      (F.hD 15 (indexB L 15 F.hL (by decide)))

theorem actual196_0001000_ten_eight_eighteen_twelfth_zero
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
      carry (R (columnSum d L) L) (L - 13) = 1)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 12 = 0 ∧ Q (columnSum d L) L 12 = 7 ∧
      carry (columnSum d L) (L - 13) = 1 ∧
      carry (T (columnSum d L) L) (L - 13) = 1 ∧
      carry (R (columnSum d L) L) (L - 13) = 1) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightEighteenZeroTwelfthSeven.actual196_0001000_ten_eight_eighteen_zero_twelfth_seven
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrior, ?_⟩
  intro hUten hQnine hQten hk
  obtain ⟨hUeleven, hQeleven, hUHigh12, hTHigh12, hRHigh12, hUtwelveBound⟩ :=
    hPrior.1.2 hUten hQnine hQten hk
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
  have hB : Admissible (L + 1) (FutureB (columnSum d L) L) := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next (Q (columnSum d L) L) L hQad
  have hC : Admissible (L + 1) (T (FutureB (columnSum d L) L) (L + 1)) := by
    simpa only [nextWidth, h0, if_true] using
      NormalizationBridge.admissible_next (FutureB (columnSum d L) L) (L + 1) hB
  have hW := width_sixteen V W hV hWV
  obtain ⟨hPten, hPeleven, hPLow12, _hPCut11⟩ :=
    incoming_prefix (columnSum p W) (columnSum d L) W L hW hLW hP hU hGrowP hPU
      hP8 hP9 hP10lo hP10hi hU10eq hPCut10 hUten hUeleven
  obtain ⟨_hA10, hA11, hP12Lower⟩ :=
    ancestor_common (columnSum a V) (columnSum p W) V hV hA hGrowA hAP hA9 hPten hPeleven
  obtain ⟨hULow12, hTLow12, hRLow12⟩ :=
    actual_low_prefix (columnSum d L) L hLseventeen hU hT hR hcU hcT
      hUeleven hUHigh12 hTHigh12
  obtain ⟨hQLow12, hB9, hB10, hB11⟩ :=
    q_future_prefix (columnSum d L) L hLseventeen hQad hg hQeight hQnine hQten hQeleven hk
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have F : TailFrame (columnSum a V) (columnSum p W) (columnSum d L) V W L := {
    hV := hV
    hW := hW
    hL := hLseventeen
    hWV := hWV
    hLW := hLW
    hA := hA
    hP := hP
    hU := hU
    hT := hT
    hR := hR
    hQad := hQad
    hB := hB
    hC := hC
    hGrowA := hGrowA
    hGrowP := hGrowP
    hcU := hcU
    hcT := hcT
    hcR := hcR
    hg := hg
    hcB := h0
    hcC := h1
    hAP := hAP
    hPU := hPU
    hD := hFuture.2
    hCompatible := hFuture.1 11 (indexB L 12 hLseventeen (by decide))
    hA11 := hA11
    hP11 := hPeleven
    hP12Lower := hP12Lower
    hPLow12 := hPLow12
    hULow12 := hULow12
    hTLow12 := hTLow12
    hRLow12 := hRLow12
    hQLow12 := hQLow12
    hUHigh12 := hUHigh12
    hTHigh12 := hTHigh12
    hRHigh12 := hRHigh12
    hQ11 := hQeleven
    hB9 := hB9
    hB10 := hB10
    hB11 := hB11 }
  have hUtwelve : columnSum d L 12 = 0 := by
    rcases zero_one_two_of_le _ hUtwelveBound with hz | hone | htwo
    · exact hz
    · exact False.elim (twelfth_one_impossible (columnSum a V) (columnSum p W)
        (columnSum d L) V W L F hone)
    · exact False.elim (twelfth_two_impossible (columnSum a V) (columnSum p W)
        (columnSum d L) V W L F htwo)
  exact ⟨hUtwelve, hPrior.2 hUten hQnine hQten hk hUtwelve⟩

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero
