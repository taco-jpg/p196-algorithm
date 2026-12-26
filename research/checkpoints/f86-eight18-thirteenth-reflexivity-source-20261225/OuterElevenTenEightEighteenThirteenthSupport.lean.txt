import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero

/-!
SOURCE_ONLY_UNCOMPILED. This theorem retains the full original seventeen-binder,
fourteen-premise endpoint, its five conclusion implications, and the complete
TwelfthZero conclusion. On the same (9,5,9,0) branch, it derives the two correlated
thirteenth-column states and the two actual future-row values and reflected cuts.
No original tuple is removed and no independent row or witness is introduced.

QFiveSix is accepted at29f704. ZeroTail, TwelfthSeven and TwelfthZero remain
native-pending dependencies; this source does not promote their proof objects.
No finite model or native proof was executed during construction.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenThirteenthSupport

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


private theorem zero_nine_carry (b : Nat) (hb : b ≤ 1)
    (h : 0 = (9 + b) / 10) : b = 0 := by omega


private theorem first_zero_emission (b : Nat) (hb : b ≤ 1) :
    (0 + b) % 10 + (0 + 0) % 10 ≤ 1 := by omega


private theorem small_second_emission (x a : Nat) (hx : x ≤ 1) (ha : a ≤ 1) :
    (x + a) % 10 + (x + 0) % 10 ≤ 3 := by omega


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


private theorem future_zero_cut_scalar (x b c y : Nat)
    (hxlo : 6 ≤ x) (hxhi : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hxcut : 0 = (x + b) / 10)
    (hy : y = (x + 1) % 10 + (x + b) % 10)
    (hycut : 0 = (y + c) / 10) :
    x = 9 ∧ b = 0 ∧ y = 9 ∧ c = 0 := by omega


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


private abbrev FutureB (U : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (Q U L) L


private theorem indexL (L i : Nat) (hL : 17 ≤ L) (hi : i < 17) : i < L :=
  Nat.lt_of_lt_of_le hi hL


private theorem indexB (L i : Nat) (hL : 17 ≤ L) (hi : i < 18) :
    i < L + 1 := by omega


private theorem below_ten_div (x : Nat) (hx : x ≤ 9) : x / 10 = 0 := by omega


private theorem zero_low_next (q : Nat → Nat) (i : Nat)
    (hl : carry q i = 0) (hx : q i ≤ 9) : carry q (i + 1) = 0 := by
  rw [low_step q i, hl, Nat.add_zero]
  exact below_ten_div _ hx

private theorem q_after_seven_scalar (q k b : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1)
    (hk : k = (q + b) / 10)
    (he : 9 = q % 10 + 7 + k) : q = 2 ∨ q = 11 := by
  have hkCases : k = 0 ∨ k = 1 := by
    clear he
    omega
  rcases hkCases with rfl | rfl
  · left
    omega
  · right
    omega

private theorem three_high_two_eleven_scalar (u t r q a b c : Nat)
    (huBound : u ≤ 18) (htBound : t ≤ 18) (hrBound : r ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 1 = (u + a) / 10) (ht : 1 = (t + b) / 10)
    (hr : 1 = (r + c) / 10)
    (hT : t = u % 10 + (u + a) % 10)
    (hR : r = t % 10 + (t + b) % 10)
    (hQ : q = r % 10 + (r + c) % 10)
    (hCases : q = 2 ∨ q = 11) :
    (u = 17 ∧ t = 15 ∧ r = 11 ∧ q = 2 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (u = 18 ∧ t = 17 ∧ r = 15 ∧ q = 11 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear hT hR hQ hCases hu ht hr
    omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  subst t r q
  rcases huCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl
  all_goals revert hu ht hr hCases
  all_goals decide

private theorem actual_thirteenth_support
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQad : Admissible L (Q U L))
    (hB : Admissible (L + 1) (FutureB U L))
    (hC : Admissible (L + 1) (T (FutureB U L) (L + 1)))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hcB : carry (FutureB U L) (L + 1) = 0)
    (hcC : carry (T (FutureB U L) (L + 1)) (L + 1) = 0)
    (hD11 : R (FutureB U L) (L + 1) 11 ≤ 9)
    (hU11 : U 11 = 0) (hQ8 : Q U L 8 = 0) (hQ9 : Q U L 9 = 5)
    (hQ10 : Q U L 10 = 9) (hQ11 : Q U L 11 = 7)
    (hk : carry (Q U L) (L - 10) = 0)
    (hUHigh12 : carry U (L - 12) = 0)
    (hTHigh12 : carry (T U L) (L - 12) = 0)
    (hU12 : U 12 = 0) (hQ12 : Q U L 12 = 7)
    (hUHigh13 : carry U (L - 13) = 1)
    (hTHigh13 : carry (T U L) (L - 13) = 1)
    (hRHigh13 : carry (R U L) (L - 13) = 1) :
    ((U 13 = 17 ∧ T U L 13 = 15 ∧ R U L 13 = 11 ∧ Q U L 13 = 2 ∧
      carry U (L - 14) = 1 ∧ carry (T U L) (L - 14) = 1 ∧
      carry (R U L) (L - 14) = 0) ∨
     (U 13 = 18 ∧ T U L 13 = 17 ∧ R U L 13 = 15 ∧ Q U L 13 = 11 ∧
      carry U (L - 14) = 1 ∧ carry (T U L) (L - 14) = 1 ∧
      carry (R U L) (L - 14) = 1)) ∧
    FutureB U L 13 = 9 ∧ T (FutureB U L) (L + 1) 13 = 9 ∧
    carry (FutureB U L) (L + 1 - 14) = 0 ∧
    carry (T (FutureB U L) (L + 1)) (L + 1 - 14) = 0 := by
  obtain ⟨hULow12, hTLow12, hRLow12⟩ :=
    actual_low_prefix U L hL hU hT hR hcU hcT hU11 hUHigh12 hTHigh12
  obtain ⟨hQLow12, hB9, hB10, hB11⟩ :=
    q_future_prefix U L hL hQad hg hQ8 hQ9 hQ10 hQ11 hk
  have hT12 : T U L 12 = 1 := by
    have h := ng_step U L 12 (indexL L 12 hL (by decide)) hU hcU
    rw [hU12, hULow12, hUHigh13] at h
    exact h
  have hR12 : R U L 12 = 3 := by
    have h := ng_step (T U L) L 12 (indexL L 12 hL (by decide)) hT hcT
    rw [hT12, hTLow12, hTHigh13] at h
    exact h
  have hULow13 : carry U 13 = 0 := zero_low_next U 12 hULow12 (by rw [hU12]; decide)
  have hTLow13 : carry (T U L) 13 = 0 :=
    zero_low_next (T U L) 12 hTLow12 (by rw [hT12]; decide)
  have hRLow13 : carry (R U L) 13 = 0 :=
    zero_low_next (R U L) 12 hRLow12 (by rw [hR12]; decide)
  have hQLow13 : carry (Q U L) 13 = 0 := by
    rw [low_step (Q U L) 12, hQ12, hQLow12]
  have hQHigh12 : carry (Q U L) (L - 12) = 0 := by
    rw [high_step (Q U L) L 12 (indexL L 12 hL (by decide)) hQad, hQ12]
    exact small_sum_div 7 _ (by decide) (row_bit (Q U L) L hQad _ (Nat.sub_le L 13))
  have hB12 : FutureB U L 12 = 14 := by
    have h : FutureB U L 12 = (Q U L 12 + carry (Q U L) 12) % 10 +
        (Q U L 11 + carry (Q U L) (L - 12)) % 10 :=
      grow_step (Q U L) L 11 (indexL L 12 hL (by decide)) hQad hg
    rw [hQ12, hQLow12, hQ11, hQHigh12] at h
    exact h
  obtain ⟨hBLow12, hCLow12, _hC11, hCut⟩ :=
    future_prefix (FutureB U L) (L + 1) (indexB L 13 hL (by decide))
      hB hC hcB hcC hB9 hB10 hB11 hD11
  obtain ⟨_hB12, hBHigh13, hC12, hCHigh13⟩ :=
    future_large_twelve (FutureB U L) (L + 1) (indexB L 12 hL (by decide))
      hB hC hcB hBLow12 hCut (by rw [hB12]; decide) (by rw [hB12]; decide)
  have hBLow13 : carry (FutureB U L) 13 = 1 := by
    rw [low_step (FutureB U L) 12, hB12, hBLow12]
  have hCLow13 : carry (T (FutureB U L) (L + 1)) 13 = 1 := by
    rw [low_step (T (FutureB U L) (L + 1)) 12, hC12, hCLow12]
  have hB13eq : FutureB U L 13 = Q U L 13 % 10 + 7 + carry (Q U L) (L - 13) := by
    have h : FutureB U L 13 = (Q U L 13 + carry (Q U L) 13) % 10 +
        (Q U L 12 + carry (Q U L) (L - 13)) % 10 :=
      grow_step (Q U L) L 12 (indexL L 13 hL (by decide)) hQad hg
    rw [hQLow13, hQ12, Nat.add_zero] at h
    have hb := row_bit (Q U L) L hQad _ (Nat.sub_le L 13)
    have hr : (7 + carry (Q U L) (L - 13)) % 10 = 7 + carry (Q U L) (L - 13) := by omega
    rw [hr] at h
    exact h.trans (Nat.add_assoc _ _ _).symm
  have hB13lo : 6 ≤ FutureB U L 13 := by
    rw [hB13eq]
    omega
  obtain ⟨hB13, hBHigh14, hC13, hCHigh14⟩ :=
    future_zero_cuts_nine (FutureB U L) (L + 1) 13 (indexB L 13 hL (by decide))
      hB hC hcB hB13lo hBLow13 hBHigh13 hCHigh13
  have hQ13cases : Q U L 13 = 2 ∨ Q U L 13 = 11 := by
    rw [hB13] at hB13eq
    exact q_after_seven_scalar _ _ _ (hQad.2.2.1 13 (indexL L 13 hL (by decide)))
      (row_bit (Q U L) L hQad _ (Nat.sub_le L 14))
      (high_step (Q U L) L 13 (indexL L 13 hL (by decide)) hQad) hB13eq
  have hUHigh := high_step U L 13 (indexL L 13 hL (by decide)) hU
  have hTHigh := high_step (T U L) L 13 (indexL L 13 hL (by decide)) hT
  have hRHigh := high_step (R U L) L 13 (indexL L 13 hL (by decide)) hR
  rw [hUHigh13] at hUHigh
  rw [hTHigh13] at hTHigh
  rw [hRHigh13] at hRHigh
  have hTe : T U L 13 = U 13 % 10 + (U 13 + carry U (L - 14)) % 10 := by
    have h := ng_step U L 13 (indexL L 13 hL (by decide)) hU hcU
    rw [hULow13] at h
    exact h
  have hRe : R U L 13 = T U L 13 % 10 +
      (T U L 13 + carry (T U L) (L - 14)) % 10 := by
    have h := ng_step (T U L) L 13 (indexL L 13 hL (by decide)) hT hcT
    rw [hTLow13] at h
    exact h
  have hQe : Q U L 13 = R U L 13 % 10 +
      (R U L 13 + carry (R U L) (L - 14)) % 10 := by
    have h := ng_step (R U L) L 13 (indexL L 13 hL (by decide)) hR hcR
    rw [hRLow13] at h
    exact h
  have hRows := three_high_two_eleven_scalar _ _ _ _ _ _ _
    (hU.2.2.1 13 (indexL L 13 hL (by decide)))
    (hT.2.2.1 13 (indexL L 13 hL (by decide)))
    (hR.2.2.1 13 (indexL L 13 hL (by decide)))
    (row_bit U L hU _ (Nat.sub_le L 14))
    (row_bit (T U L) L hT _ (Nat.sub_le L 14))
    (row_bit (R U L) L hR _ (Nat.sub_le L 14))
    hUHigh hTHigh hRHigh hTe hRe hQe hQ13cases
  exact ⟨hRows, hB13, hC13, hBHigh14, hCHigh14⟩


theorem actual196_0001000_ten_eight_eighteen_thirteenth_support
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
      carry (R (columnSum d L) L) (L - 13) = 1)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      ((columnSum d L 13 = 17 ∧ T (columnSum d L) L 13 = 15 ∧
        R (columnSum d L) L 13 = 11 ∧ Q (columnSum d L) L 13 = 2 ∧
        carry (columnSum d L) (L - 14) = 1 ∧
        carry (T (columnSum d L) L) (L - 14) = 1 ∧
        carry (R (columnSum d L) L) (L - 14) = 0) ∨
       (columnSum d L 13 = 18 ∧ T (columnSum d L) L 13 = 17 ∧
        R (columnSum d L) L 13 = 15 ∧ Q (columnSum d L) L 13 = 11 ∧
        carry (columnSum d L) (L - 14) = 1 ∧
        carry (T (columnSum d L) L) (L - 14) = 1 ∧
        carry (R (columnSum d L) L) (L - 14) = 1)) ∧
      nextColumns (Q (columnSum d L) L) L 13 = 9 ∧
      T (nextColumns (Q (columnSum d L) L) L) (L + 1) 13 = 9 ∧
      carry (nextColumns (Q (columnSum d L) L) L) (L + 1 - 14) = 0 ∧
      carry (T (nextColumns (Q (columnSum d L) L) L) (L + 1))
        (L + 1 - 14) = 0) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightEighteenTwelfthZero.actual196_0001000_ten_eight_eighteen_twelfth_zero
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrior, ?_⟩
  intro hUten hQnine hQten hk
  obtain ⟨hUeleven, hQeleven, hUHigh12, hTHigh12, _hRHigh12, _hU12Bound⟩ :=
    hPrior.1.1.2 hUten hQnine hQten hk
  obtain ⟨hUtwelve, hQtwelve, hUHigh13, hTHigh13, hRHigh13⟩ :=
    hPrior.2 hUten hQnine hQten hk
  have hEarlier :=
    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  have hLseventeen : 17 ≤ L := hEarlier.1
  have hQeight : Q (columnSum d L) L 8 = 0 := hEarlier.2.2.2.1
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
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  exact actual_thirteenth_support (columnSum d L) L hLseventeen hU hT hR hQad hB hC
    hcU hcT hcR hg h0 h1 (hFuture.2 11 (indexB L 11 hLseventeen (by decide)))
    hUeleven hQeight hQnine hQten hQeleven hk hUHigh12 hTHigh12
    hUtwelve hQtwelve hUHigh13 hTHigh13 hRHigh13

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenThirteenthSupport
