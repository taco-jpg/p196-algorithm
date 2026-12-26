import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport

/-!
SOURCE_ONLY_UNCOMPILED.
The exact original seventeen binders, fourteen premises, and five branch
implications are retained, together with the entire pending QFiveSix result.
On its surviving tuple (U10,Q9,Q10,carry Q (L-10)) = (9,5,9,0), the SAME
actual reflected carries force U11=0, Q11=7, the three U/T/R cuts at L-12
to vanish, and U12<=2. No tuple is deleted and no realization is asserted.

The only imported project module is the independently source-reviewed
QFiveSix module. Its original native execution and admission remain pending
at this freeze. Its transitive Tenth dependency is genuinely accepted.
The proof uses symbolic arithmetic and actual row recurrences, not a new
finite model. All copies of private accepted proof text are new proof text
in this module and require compilation.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail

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

private theorem weaken_width (L : Nat) (hL : 17 ≤ L) : 15 ≤ L := by
  omega

private theorem at_most_ten_lt (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i < L := by
  omega

private theorem at_most_ten_le (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i ≤ L := by
  omega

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

private theorem eighteen_div (a : Nat) (ha : a ≤ 1) :
    (18 + a) / 10 = 1 := by omega

private theorem sixteen_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (16 + a + b) / 10 = 1 := by omega

private theorem first_eighteen (a : Nat) (ha : a ≤ 1) :
    (18 + 0) % 10 + (18 + a) % 10 = 16 + a := by omega

private theorem six_emission (b : Nat) (hb : b ≤ 1) :
    (6 + b) % 10 + (6 + 1) % 10 = 13 + b := by omega

private theorem second_eighteen (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (16 + a + 0) % 10 + (16 + a + b) % 10 = 12 + 2 * a + b := by omega

private theorem thirteen_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (13 + a + b) / 10 = 1 := by omega

private theorem twelve_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (12 + 2 * a + b + 1) / 10 = 1 := by omega

private theorem third_eighteen (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (12 + 2 * a + b + 1) % 10 + (12 + 2 * a + b + c) % 10 =
      5 + 4 * a + 2 * b + c := by omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_tail_low_data
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 18) :
    (Q U L 9 = 5 + 4 * carry U (L - 10) +
      2 * carry (T U L) (L - 10) + carry (R U L) (L - 10) ∧
    T U L 10 = (U 10 + 1) % 10 + (U 10 + carry U (L - 11)) % 10 ∧
    R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 ∧
    Q U L 10 = (R U L 10 + 1) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10) ∧
    carry U 10 = 1 ∧ carry (T U L) 10 = 1 ∧ carry (R U L) 10 = 1 := by
  have hL15 := weaken_width L hL
  have hi6 : 6 < L := at_most_ten_lt L 6 hL15 (by decide)
  have hi7 : 7 < L := at_most_ten_lt L 7 hL15 (by decide)
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  let a := carry U (L - 10)
  let b := carry (T U L) (L - 10)
  let c := carry (R U L) (L - 10)
  have ha : a ≤ 1 := row_bit U L hU (L - 10) (Nat.sub_le L 10)
  have hb : b ≤ 1 := row_bit (T U L) L hT (L - 10) (Nat.sub_le L 10)
  have hc : c ≤ 1 := row_bit (R U L) L hR (L - 10) (Nat.sub_le L 10)
  have hU5bit := row_bit U L hU 5 (at_most_ten_le L 5 hL15 (by decide))
  have hULow6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hU5]
    exact small_sum_div 8 (carry U 5) (by decide) hU5bit
  have hULow7 : carry U 7 = 0 := by
    rw [low_step U 6, hU6, hULow6]
  have hULow8 : carry U 8 = 0 := by
    rw [low_step U 7, hU7, hULow7]
  have hULow9 : carry U 9 = 0 := by
    rw [low_step U 8, hU8, hULow8]
  have hULow10 : carry U 10 = 1 := by
    rw [low_step U 9, hU9, hULow9]
  have hUHigh9 : carry U (L - 9) = 1 := by
    have h := high_step U L 9 hi9 hU
    rw [hU9] at h
    exact h.trans (eighteen_div a ha)
  have hUHigh8 : carry U (L - 8) = 1 := by
    rw [high_step U L 8 hi8 hU, hU8, hUHigh9]
  have hUHigh7 : carry U (L - 7) = 0 := by
    rw [high_step U L 7 hi7 hU, hU7, hUHigh8]
  have hT6 : T U L 6 = 6 := by
    have h := ng_step U L 6 hi6 hU hcU
    rw [hU6, hULow6, hUHigh7] at h
    exact h
  have hT7 : T U L 7 = 9 := by
    have h := ng_step U L 7 hi7 hU hcU
    rw [hU7, hULow7, hUHigh8] at h
    exact h
  have hT8 : T U L 8 = 9 := by
    have h := ng_step U L 8 hi8 hU hcU
    rw [hU8, hULow8, hUHigh9] at h
    exact h
  have hT9 : T U L 9 = 16 + a := by
    have h := ng_step U L 9 hi9 hU hcU
    rw [hU9, hULow9] at h
    exact h.trans (first_eighteen a ha)
  have hT6bit := row_bit (T U L) L hT 6 (Nat.le_of_lt hi6)
  have hTLow7 : carry (T U L) 7 = 0 := by
    rw [low_step (T U L) 6, hT6]
    exact small_sum_div 6 (carry (T U L) 6) (by decide) hT6bit
  have hTLow8 : carry (T U L) 8 = 0 := by
    rw [low_step (T U L) 7, hT7, hTLow7]
  have hTLow9 : carry (T U L) 9 = 0 := by
    rw [low_step (T U L) 8, hT8, hTLow8]
  have hTLow10 : carry (T U L) 10 = 1 := by
    rw [low_step (T U L) 9, hT9, hTLow9]
    exact sixteen_div a 0 ha (by decide)
  have hTHigh9 : carry (T U L) (L - 9) = 1 := by
    have h := high_step (T U L) L 9 hi9 hT
    rw [hT9] at h
    exact h.trans (sixteen_div a b ha hb)
  have hTHigh8 : carry (T U L) (L - 8) = 1 := by
    rw [high_step (T U L) L 8 hi8 hT, hT8, hTHigh9]
  have hTHigh7 : carry (T U L) (L - 7) = 1 := by
    rw [high_step (T U L) L 7 hi7 hT, hT7, hTHigh8]
  have hR6 : R U L 6 = 13 + carry (T U L) 6 := by
    have h := ng_step (T U L) L 6 hi6 hT hcT
    rw [hT6, hTHigh7] at h
    exact h.trans (six_emission (carry (T U L) 6) hT6bit)
  have hR7 : R U L 7 = 9 := by
    have h := ng_step (T U L) L 7 hi7 hT hcT
    rw [hT7, hTLow7, hTHigh8] at h
    exact h
  have hR8 : R U L 8 = 9 := by
    have h := ng_step (T U L) L 8 hi8 hT hcT
    rw [hT8, hTLow8, hTHigh9] at h
    exact h
  have hR9 : R U L 9 = 12 + 2 * a + b := by
    have h := ng_step (T U L) L 9 hi9 hT hcT
    rw [hT9, hTLow9] at h
    exact h.trans (second_eighteen a b ha hb)
  have hR6bit := row_bit (R U L) L hR 6 (Nat.le_of_lt hi6)
  have hRLow7 : carry (R U L) 7 = 1 := by
    rw [low_step (R U L) 6, hR6]
    exact thirteen_div (carry (T U L) 6) (carry (R U L) 6) hT6bit hR6bit
  have hRLow8 : carry (R U L) 8 = 1 := by
    rw [low_step (R U L) 7, hR7, hRLow7]
  have hRLow9 : carry (R U L) 9 = 1 := by
    rw [low_step (R U L) 8, hR8, hRLow8]
  have hRLow10 : carry (R U L) 10 = 1 := by
    rw [low_step (R U L) 9, hR9, hRLow9]
    exact twelve_div a b ha hb
  have hQ9 : Q U L 9 = 5 + 4 * a + 2 * b + c := by
    have h := ng_step (R U L) L 9 hi9 hR hcR
    rw [hR9, hRLow9] at h
    exact h.trans (third_eighteen a b c ha hb hc)
  have hT10 := ng_step U L 10 hi10 hU hcU
  rw [hULow10] at hT10
  have hR10 := ng_step (T U L) L 10 hi10 hT hcT
  rw [hTLow10] at hR10
  have hQ10 := ng_step (R U L) L 10 hi10 hR hcR
  rw [hRLow10] at hQ10
  exact ⟨⟨hQ9, hT10, hR10, hQ10⟩, hULow10, hTLow10, hRLow10⟩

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

private theorem weighted_five_zero (a b c : Nat)
    (h : 5 = 5 + 4 * a + 2 * b + c) : a = 0 ∧ b = 0 ∧ c = 0 := by
  omega

private theorem zero_nine_carry (b : Nat) (hb : b ≤ 1)
    (h : 0 = (9 + b) / 10) : b = 0 := by
  omega

private theorem zero_quotient_sum (x b : Nat)
    (h : 0 = (x + b) / 10) : x + b ≤ 9 := by
  omega

private theorem sum_bound_left (x b : Nat) (h : x + b ≤ 9) : x ≤ 9 := by
  omega

private theorem low_one_sum (x b y : Nat) (hcut : x + b ≤ 9)
    (h : y = (x + 1) % 10 + (x + b) % 10) :
    (x = 9 ∧ y = 9) ∨ y = 2 * x + 1 + b := by
  by_cases hx : x = 9
  · have hb : b = 0 := by omega
    subst x
    subst b
    exact Or.inl ⟨rfl, h⟩
  · have hx' : x + 1 < 10 := by omega
    have hs : x + b < 10 := by omega
    rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hs] at h
    exact Or.inr (by omega)

private theorem compatible_fourteen_q_bound (q : Nat) (hq : q ≤ 9)
    (h : Compatible 14 (q + 9)) : q ≤ 8 := by
  have hnot : q ≠ 9 := by
    intro heq
    subst q
    exact h.2.2.2.1 (by decide)
  omega

private theorem not_compatible_fourteen_seventeen : ¬ Compatible 14 17 := by
  decide

private theorem zero_five_scalar
    (z a t b r c q : Nat)
    (hzcut : z + a ≤ 9) (htcut : t + b ≤ 9) (hrcut : r + c ≤ 9)
    (hq : q ≤ 9)
    (hT : t = (z + 1) % 10 + (z + a) % 10)
    (hR : r = (t + 1) % 10 + (t + b) % 10)
    (hQ : q = (r + 1) % 10 + (r + c) % 10)
    (hCompatible : Compatible 14 (q + 9)) :
    z = 0 ∧ t = 1 ∧ r = 3 ∧ q = 7 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hq8 : q ≤ 8 := compatible_fourteen_q_bound q hq hCompatible
  have hQlinear : q = 2 * r + 1 + c := by
    rcases low_one_sum r c q hrcut hQ with hwrap | hlinear
    · omega
    · exact hlinear
  have hr3 : r ≤ 3 := by omega
  have hRlinear : r = 2 * t + 1 + b := by
    rcases low_one_sum t b r htcut hR with hwrap | hlinear
    · omega
    · exact hlinear
  have ht1 : t ≤ 1 := by omega
  have hTlinear : t = 2 * z + 1 + a := by
    rcases low_one_sum z a t hzcut hT with hwrap | hlinear
    · omega
    · exact hlinear
  have hz0 : z = 0 := by omega
  have ha0 : a = 0 := by omega
  have htOne : t = 1 := by omega
  have hb0 : b = 0 := by omega
  have hrThree : r = 3 := by omega
  have hc0 : c = 0 := by
    by_cases hnot : c = 0
    · exact hnot
    · have hc1 : c = 1 := by omega
      have hqEight : q = 8 := by omega
      have hbad := hCompatible
      rw [hqEight] at hbad
      exact False.elim (not_compatible_fourteen_seventeen hbad)
  have hqSeven : q = 7 := by omega
  exact ⟨hz0, htOne, hrThree, hqSeven, ha0, hb0, hc0⟩

private theorem zero_low_next_bound
    (x a t b r c : Nat)
    (hxcut : x + a ≤ 9) (htcut : t + b ≤ 9) (hrcut : r + c ≤ 9)
    (hT : t = (x + 0) % 10 + (x + a) % 10)
    (hR : r = (t + 0) % 10 + (t + b) % 10) : x ≤ 2 := by
  have hx : x < 10 := by omega
  have hxa : x + a < 10 := by omega
  have ht : t < 10 := by omega
  have htb : t + b < 10 := by omega
  rw [Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxa] at hT
  rw [Nat.add_zero, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt htb] at hR
  omega

private theorem physical_zero_tail
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQad : Admissible L (Q U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 18) (hQ8 : Q U L 8 = 0)
    (hU10 : U 10 = 9) (hQ9 : Q U L 9 = 5) (hQ10 : Q U L 10 = 9)
    (hk : carry (Q U L) (L - 10) = 0)
    (hCompatible : Compatible (nextColumns (Q U L) L 10)
      (nextColumns (Q U L) L 11)) :
    U 11 = 0 ∧ Q U L 11 = 7 ∧
    carry U (L - 12) = 0 ∧ carry (T U L) (L - 12) = 0 ∧
    carry (R U L) (L - 12) = 0 ∧ U 12 ≤ 2 := by
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 17) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 17) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 17) hL
  have hi12 : 12 < L := Nat.lt_of_lt_of_le (by decide : 12 < 17) hL
  obtain ⟨⟨hWeighted, hTten, hRten, _hQten⟩, hULow10, hTLow10, hRLow10⟩ :=
    actual_tail_low_data U L hL hU hT hR hcU hcT hcR hU5 hU6 hU7 hU8 hU9
  rw [hQ9] at hWeighted
  obtain ⟨hUHigh10, hTHigh10, hRHigh10⟩ :=
    weighted_five_zero (carry U (L - 10)) (carry (T U L) (L - 10))
      (carry (R U L) (L - 10)) hWeighted
  have hUHigh11 : carry U (L - 11) = 0 := by
    have h : carry U (L - 10) = (U 10 + carry U (L - 11)) / 10 :=
      high_step U L 10 hi10 hU
    rw [hUHigh10, hU10] at h
    exact zero_nine_carry (carry U (L - 11))
      (row_bit U L hU (L - 11) (Nat.sub_le L 11)) h
  have hT10 : T U L 10 = 9 := by
    rw [hU10, hUHigh11] at hTten
    exact hTten
  have hTHigh11 : carry (T U L) (L - 11) = 0 := by
    have h : carry (T U L) (L - 10) =
        (T U L 10 + carry (T U L) (L - 11)) / 10 :=
      high_step (T U L) L 10 hi10 hT
    rw [hTHigh10, hT10] at h
    exact zero_nine_carry (carry (T U L) (L - 11))
      (row_bit (T U L) L hT (L - 11) (Nat.sub_le L 11)) h
  have hR10 : R U L 10 = 9 := by
    rw [hT10, hTHigh11] at hRten
    exact hRten
  have hRHigh11 : carry (R U L) (L - 11) = 0 := by
    have h : carry (R U L) (L - 10) =
        (R U L 10 + carry (R U L) (L - 11)) / 10 :=
      high_step (R U L) L 10 hi10 hR
    rw [hRHigh10, hR10] at h
    exact zero_nine_carry (carry (R U L) (L - 11))
      (row_bit (R U L) L hR (L - 11) (Nat.sub_le L 11)) h
  have hQHigh11 : carry (Q U L) (L - 11) = 0 := by
    have h : carry (Q U L) (L - 10) =
        (Q U L 10 + carry (Q U L) (L - 11)) / 10 :=
      high_step (Q U L) L 10 hi10 hQad
    rw [hk, hQ10] at h
    exact zero_nine_carry (carry (Q U L) (L - 11))
      (row_bit (Q U L) L hQad (L - 11) (Nat.sub_le L 11)) h
  have hULow11 : carry U 11 = 1 := by
    rw [low_step U 10, hU10, hULow10]
  have hTLow11 : carry (T U L) 11 = 1 := by
    rw [low_step (T U L) 10, hT10, hTLow10]
  have hRLow11 : carry (R U L) 11 = 1 := by
    rw [low_step (R U L) 10, hR10, hRLow10]
  have hQLow9 : carry (Q U L) 9 = 0 := by
    rw [low_step (Q U L) 8, hQ8]
    exact small_sum_div 0 (carry (Q U L) 8) (by decide)
      (row_bit (Q U L) L hQad 8 (Nat.le_of_lt hi8))
  have hQLow10 : carry (Q U L) 10 = 0 := by
    rw [low_step (Q U L) 9, hQ9, hQLow9]
  have hQLow11 : carry (Q U L) 11 = 0 := by
    rw [low_step (Q U L) 10, hQ10, hQLow10]
  have hUBound : U 11 + carry U (L - 12) ≤ 9 := by
    have h : carry U (L - 11) = (U 11 + carry U (L - 12)) / 10 :=
      high_step U L 11 hi11 hU
    rw [hUHigh11] at h
    exact zero_quotient_sum (U 11) (carry U (L - 12)) h
  have hTBound : T U L 11 + carry (T U L) (L - 12) ≤ 9 := by
    have h : carry (T U L) (L - 11) =
        (T U L 11 + carry (T U L) (L - 12)) / 10 :=
      high_step (T U L) L 11 hi11 hT
    rw [hTHigh11] at h
    exact zero_quotient_sum (T U L 11) (carry (T U L) (L - 12)) h
  have hRBound : R U L 11 + carry (R U L) (L - 12) ≤ 9 := by
    have h : carry (R U L) (L - 11) =
        (R U L 11 + carry (R U L) (L - 12)) / 10 :=
      high_step (R U L) L 11 hi11 hR
    rw [hRHigh11] at h
    exact zero_quotient_sum (R U L 11) (carry (R U L) (L - 12)) h
  have hQBound : Q U L 11 + carry (Q U L) (L - 12) ≤ 9 := by
    have h : carry (Q U L) (L - 11) =
        (Q U L 11 + carry (Q U L) (L - 12)) / 10 :=
      high_step (Q U L) L 11 hi11 hQad
    rw [hQHigh11] at h
    exact zero_quotient_sum (Q U L 11) (carry (Q U L) (L - 12)) h
  have hQSmall : Q U L 11 ≤ 9 :=
    sum_bound_left (Q U L 11) (carry (Q U L) (L - 12)) hQBound
  have hT11 : T U L 11 =
      (U 11 + 1) % 10 + (U 11 + carry U (L - 12)) % 10 := by
    have h : T U L 11 = (U 11 + carry U 11) % 10 +
        (U 11 + carry U (L - 12)) % 10 :=
      ng_step U L 11 hi11 hU hcU
    rw [hULow11] at h
    exact h
  have hR11 : R U L 11 =
      (T U L 11 + 1) % 10 + (T U L 11 + carry (T U L) (L - 12)) % 10 := by
    have h : R U L 11 = (T U L 11 + carry (T U L) 11) % 10 +
        (T U L 11 + carry (T U L) (L - 12)) % 10 :=
      ng_step (T U L) L 11 hi11 hT hcT
    rw [hTLow11] at h
    exact h
  have hQ11 : Q U L 11 =
      (R U L 11 + 1) % 10 + (R U L 11 + carry (R U L) (L - 12)) % 10 := by
    have h : Q U L 11 = (R U L 11 + carry (R U L) 11) % 10 +
        (R U L 11 + carry (R U L) (L - 12)) % 10 :=
      ng_step (R U L) L 11 hi11 hR hcR
    rw [hRLow11] at h
    exact h
  have hB10 : nextColumns (Q U L) L 10 = 14 := by
    have h : nextColumns (Q U L) L 10 =
        (Q U L 10 + carry (Q U L) 10) % 10 +
        (Q U L 9 + carry (Q U L) (L - 10)) % 10 :=
      grow_step (Q U L) L 9 hi10 hQad hg
    rw [hQLow10, hQ10, hQ9, hk] at h
    exact h
  have hB11 : nextColumns (Q U L) L 11 = Q U L 11 + 9 := by
    have h : nextColumns (Q U L) L 11 =
        (Q U L 11 + carry (Q U L) 11) % 10 +
        (Q U L 10 + carry (Q U L) (L - 11)) % 10 :=
      grow_step (Q U L) L 10 hi11 hQad hg
    rw [hQLow11, hQ10, hQHigh11] at h
    simp only [Nat.add_zero] at h
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hQSmall)] at h
    exact h
  rw [hB10, hB11] at hCompatible
  obtain ⟨hU11zero, hT11one, _hR11three, hQ11seven, hUHigh12, hTHigh12, hRHigh12⟩ :=
    zero_five_scalar (U 11) (carry U (L - 12)) (T U L 11)
      (carry (T U L) (L - 12)) (R U L 11) (carry (R U L) (L - 12))
      (Q U L 11) hUBound hTBound hRBound hQSmall hT11 hR11 hQ11 hCompatible
  have hULow12 : carry U 12 = 0 := by
    rw [low_step U 11, hU11zero, hULow11]
  have hTLow12 : carry (T U L) 12 = 0 := by
    rw [low_step (T U L) 11, hT11one, hTLow11]
  have hUBound12 : U 12 + carry U (L - 13) ≤ 9 := by
    have h : carry U (L - 12) = (U 12 + carry U (L - 13)) / 10 :=
      high_step U L 12 hi12 hU
    rw [hUHigh12] at h
    exact zero_quotient_sum (U 12) (carry U (L - 13)) h
  have hTBound12 : T U L 12 + carry (T U L) (L - 13) ≤ 9 := by
    have h : carry (T U L) (L - 12) =
        (T U L 12 + carry (T U L) (L - 13)) / 10 :=
      high_step (T U L) L 12 hi12 hT
    rw [hTHigh12] at h
    exact zero_quotient_sum (T U L 12) (carry (T U L) (L - 13)) h
  have hRBound12 : R U L 12 + carry (R U L) (L - 13) ≤ 9 := by
    have h : carry (R U L) (L - 12) =
        (R U L 12 + carry (R U L) (L - 13)) / 10 :=
      high_step (R U L) L 12 hi12 hR
    rw [hRHigh12] at h
    exact zero_quotient_sum (R U L 12) (carry (R U L) (L - 13)) h
  have hT12 : T U L 12 =
      (U 12 + 0) % 10 + (U 12 + carry U (L - 13)) % 10 := by
    have h : T U L 12 = (U 12 + carry U 12) % 10 +
        (U 12 + carry U (L - 13)) % 10 :=
      ng_step U L 12 hi12 hU hcU
    rw [hULow12] at h
    exact h
  have hR12 : R U L 12 =
      (T U L 12 + 0) % 10 + (T U L 12 + carry (T U L) (L - 13)) % 10 := by
    have h : R U L 12 = (T U L 12 + carry (T U L) 12) % 10 +
        (T U L 12 + carry (T U L) (L - 13)) % 10 :=
      ng_step (T U L) L 12 hi12 hT hcT
    rw [hTLow12] at h
    exact h
  have hU12 : U 12 ≤ 2 :=
    zero_low_next_bound (U 12) (carry U (L - 13)) (T U L 12)
      (carry (T U L) (L - 13)) (R U L 12) (carry (R U L) (L - 13))
      hUBound12 hTBound12 hRBound12 hT12 hR12
  exact ⟨hU11zero, hQ11seven, hUHigh12, hTHigh12, hRHigh12, hU12⟩

theorem actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail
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
      columnSum d L 12 ≤ 2) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightEighteenQFiveSixSupport.actual196_0001000_ten_eight_eighteen_qfive_six_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrior, ?_⟩
  intro hUten hQnine hQten hk
  have hEarlier :=
    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hLseventeen, _hQsix, _hQseven, hQeight, _hPaired, _history⟩ := hEarlier
  have hUsix : columnSum d L 6 = 3 := by
    have hContinuation :=
      OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
    · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
        (by simpa only [hUfour] using hsmall))
    · rcases hCases with hEight | hNine
      · exact hEight.2.1
      · exact False.elim ((by decide : (8 : Nat) ≠ 9) (hUfive.symm.trans hNine.1))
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
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hAdjacent10 := hFuture.1 10
    (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 11 < 17) hLseventeen)
      (Nat.lt_succ_self L))
  exact physical_zero_tail (columnSum d L) L hLseventeen hU hT hR hQad
    hcU hcT hcR hg hUfive hUsix hUseven hUeight hUnine hQeight
    hUten hQnine hQten hk hAdjacent10

#print axioms actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail
