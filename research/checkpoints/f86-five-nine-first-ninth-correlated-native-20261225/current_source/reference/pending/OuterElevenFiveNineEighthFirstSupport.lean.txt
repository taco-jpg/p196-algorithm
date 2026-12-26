import P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport

/-!
SOURCE_ONLY_UNCOMPILED.
The first correlated seventh-column branch of the accepted SAME actual196
FiveNine history forces a ten-pair eighth-column continuation. Indices are
zero-based. The original nineteen binders and sixteen premises are unchanged;
the branch condition U6=4 is an implication in the conclusion.
The canonical width is derived internally. Local support does not assert
actual orbit existence or exclude the full FiveNine branch.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenFiveNineFuture OuterElevenFiveNineSeventhSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

def FirstEighthPairs (u q : Nat) : Prop :=
  (u = 17 ∧ (q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 9)) ∨
  (u = 18 ∧ (q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 11 ∨ q = 12 ∨ q = 13))

instance (u q : Nat) : Decidable (FirstEighthPairs u q) := by
  unfold FirstEighthPairs
  infer_instance

private theorem bit_cases (a : Nat) (ha : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  omega

private theorem seven_or_eight (L : Nat) (hL : 7 ≤ L) :
    L = 7 ∨ 8 ≤ L := by
  omega

private theorem four_not_one (x : Nat) (h4 : 4 ≤ x) (h1 : x = 1) :
    False := by
  omega

private theorem small_bit_quotient (x a : Nat) (hx : x ≤ 8) (ha : a ≤ 1) :
    (x + a) / 10 = 0 := by
  omega

private theorem eighteen_bit_quotient (a : Nat) (ha : a ≤ 1) :
    (18 + a) / 10 = 1 := by
  omega

private theorem back_indices (L : Nat) (hL : 8 ≤ L) :
    (L - 6 + 1 = L - 5) ∧ (L - 7 + 1 = L - 6) := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem first_branch_of_seventh (p q : Nat)
    (h : FiveNineSeventhSupport p 4 q) : p = 16 ∧ q = 2 := by
  simp only [FiveNineSeventhSupport] at h
  simp at h
  exact h

/-- Only the three actual column6 reflected carry bits occur here. -/
private theorem sixth_ports
    (a b c y z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = 4 % 10 + (4 + a) % 10)
    (hB : 1 = (y + b) / 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10)
    (hq : 2 = (z + 1) % 10 + (z + c) % 10) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ y = 9 ∧ z = 0 := by
  subst y
  subst z
  rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals revert hB hq
  all_goals decide

private theorem quotient_one_bounds (n : Nat) (h : 1 = n / 10) :
    10 ≤ n ∧ n ≤ 19 := by
  omega

private theorem nine_or_ten (n : Nat) (h : 9 ≤ n) :
    n = 9 ∨ 10 ≤ n := by
  omega

private theorem first_nine_impossible (a b c y z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hA : 1 = (9 + a) / 10)
    (hy : y = 9 % 10 + (9 + a) % 10)
    (hB : 1 = (y + b) / 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10)
    (hC : 1 = (z + c) / 10) : False := by
  subst y
  subst z
  rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals revert hA hB hC
  all_goals decide

private theorem second_nine_impossible (b c z : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hB : 1 = (9 + b) / 10)
    (hz : z = (9 + 1) % 10 + (9 + b) % 10)
    (hC : 1 = (z + c) / 10) : False := by
  subst z
  rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals revert hB hC
  all_goals decide

private theorem first_digit_relation (x a y : Nat)
    (hx0 : 10 ≤ x) (hx1 : x ≤ 18) (ha : a ≤ 1)
    (hy : y = x % 10 + (x + a) % 10) :
    y + 20 = 2 * x + a := by
  omega

private theorem second_digit_relation (y b z : Nat)
    (hy0 : 10 ≤ y) (hy1 : y ≤ 17) (hb : b ≤ 1)
    (hz : z = (y + 1) % 10 + (y + b) % 10) :
    z + 20 = 2 * y + 1 + b := by
  omega

private theorem first_digit_upper (x a y : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hy : y + 20 = 2 * x + a) :
    y ≤ 17 := by
  omega

private theorem quotient_with_bit_lower (x a : Nat)
    (ha : a ≤ 1) (h : 10 ≤ x + a) : 9 ≤ x := by
  omega

private theorem chained_lower (x a y b z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hfirst : y + 20 = 2 * x + a)
    (hsecond : z + 20 = 2 * y + 1 + b)
    (hz : 9 ≤ z) : 17 ≤ x := by
  omega

private theorem seventeen_or_eighteen (x : Nat)
    (h0 : 17 ≤ x) (h1 : x ≤ 18) : x = 17 ∨ x = 18 := by
  omega

/-- The lower bound follows from the three SAME reflected carry1 links.
Arithmetic is confined to small Nat-only lemmas. -/
private theorem seventh_lower (x a b c y z : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hA : 1 = (x + a) / 10)
    (hy : y = x % 10 + (x + a) % 10)
    (hB : 1 = (y + b) / 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10)
    (hC : 1 = (z + c) / 10) : 17 ≤ x := by
  have hx9 := quotient_with_bit_lower x a ha (quotient_one_bounds (x + a) hA).1
  have hx10 : 10 ≤ x := by
    rcases nine_or_ten x hx9 with hx9 | hx10
    · subst x
      exact False.elim (first_nine_impossible a b c y z ha hb hc hA hy hB hz hC)
    · exact hx10
  have hfirst := first_digit_relation x a y hx10 hx ha hy
  have hy17 := first_digit_upper x a y hx ha hfirst
  have hy9 := quotient_with_bit_lower y b hb (quotient_one_bounds (y + b) hB).1
  have hy10 : 10 ≤ y := by
    rcases nine_or_ten y hy9 with hy9 | hy10
    · rw [hy9] at hB hz
      exact False.elim (second_nine_impossible b c z hb hc hB hz hC)
    · exact hy10
  have hsecond := second_digit_relation y b z hy10 hy17 hb hz
  have hz9 := quotient_with_bit_lower z c hc (quotient_one_bounds (z + c) hC).1
  exact chained_lower x a y b z ha hb hfirst hsecond hz9

private theorem growth_six_value (v : Nat)
    (h : v + 10 * (0 + 1) = 2 + 16 + 1 + 0) : v = 9 := by
  omega

private theorem subtract_from_add (v s r : Nat)
    (h : v + s = r) : v = r - s := by
  omega

/-- The final finite split has two x values and four bits, hence32 cases.
Every quotient/remainder is closed before Compatible is simplified. -/
private theorem scalar_first_eighth (x a b c e y z q v : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hA : 1 = (x + a) / 10)
    (hy : y = x % 10 + (x + a) % 10)
    (hB : 1 = (y + b) / 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10)
    (hC : 1 = (z + c) / 10)
    (hq : q = z % 10 + (z + c) % 10)
    (hGrowth : v + 10 * (q / 10) = q + 2 + (q + e) / 10)
    (hCompatible : Compatible 9 v) : FirstEighthPairs x q := by
  have hlo := seventh_lower x a b c y z hx ha hb hc hA hy hB hz hC
  have hv : v = q + 2 + (q + e) / 10 - 10 * (q / 10) :=
    subtract_from_add v (10 * (q / 10)) (q + 2 + (q + e) / 10) hGrowth
  subst v
  subst q
  subst z
  subst y
  rcases seventeen_or_eighteen x hlo hx with rfl | rfl
  all_goals rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals rcases bit_cases e he with rfl | rfl
  all_goals revert hA hB hC hGrowth hCompatible
  all_goals decide

private theorem actual_growing_sixth_adjacent
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 8 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7))) :
    Compatible (nextColumns (Q (columnSum d L) L) L 6)
      (nextColumns (Q (columnSum d L) L) L 7) := by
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
  have hi : 6 + 1 < L + 1 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) (Nat.lt_succ_self L)
  have hcompat := canonical_three_nongrowth_adjacent
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7 6 hi
  simpa only [← hBrow] using hcompat

private theorem physical_first_eighth
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 8 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hUfour : U 4 = 5) (hUfive : U 5 = 9) (hUsix : U 6 = 4)
    (hTfive : T U L 5 = 18) (hRfive : R U L 5 = 18)
    (hQfour : Q U L 4 = 7) (hQfive : Q U L 5 = 16) (hQsix : Q U L 6 = 2)
    (hThigh6 : carry (T U L) (L - 6) = 1)
    (hCompatible : Compatible (nextColumns (Q U L) L 6)
      (nextColumns (Q U L) L 7)) :
    T U L 6 = 9 ∧ R U L 6 = 0 ∧
    carry U (L - 7) = 1 ∧ carry (T U L) (L - 7) = 1 ∧
    carry (R U L) (L - 7) = 1 ∧ nextColumns (Q U L) L 6 = 9 ∧
    FirstEighthPairs (U 7) (Q U L 7) := by
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 8) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 8) hL
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 8) hL
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 8) hL
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hind6 : L - 1 - 6 = L - 7 := Nat.sub_sub L 1 6
  have hind7 : L - 1 - 7 = L - 8 := Nat.sub_sub L 1 7
  obtain ⟨hback6, hback7⟩ := back_indices L hL
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQ : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  have hUlow4b := carry_bounded U L hU.2.2.1 4 (Nat.le_of_lt hi4)
  have hUlow5 : carry U 5 = 0 := by
    change (U 4 + carry U 4) / 10 = 0
    rw [hUfour]
    exact small_bit_quotient 5 _ (by decide) hUlow4b
  have hUlow6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hUfive, hUlow5]
  have hTlow5b := carry_bounded (T U L) L hT.2.2.1 5 (Nat.le_of_lt hi5)
  have hRlow5b := carry_bounded (R U L) L hR.2.2.1 5 (Nat.le_of_lt hi5)
  have hTlow6 : carry (T U L) 6 = 1 := by
    change (T U L 5 + carry (T U L) 5) / 10 = 1
    rw [hTfive]
    exact eighteen_bit_quotient _ hTlow5b
  have hRlow6 : carry (R U L) 6 = 1 := by
    change (R U L 5 + carry (R U L) 5) / 10 = 1
    rw [hRfive]
    exact eighteen_bit_quotient _ hRlow5b
  have ha6 := carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hb6 := carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hc6 := carry_bounded (R U L) L hR.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hTemit6 := folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
  change T U L 6 = _ at hTemit6
  rw [hind6, hUsix, hUlow6, Nat.add_zero] at hTemit6
  have hTtrans6 := (folded_carry_transition (T U L) L 6 hi6 hT.2.2.2.1).2
  rw [hind6, hThigh6] at hTtrans6
  have hRemit6 := folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
  change R U L 6 = _ at hRemit6
  rw [hind6, hTlow6] at hRemit6
  have hQemit6 := folded_emission_no_overflow (R U L) L 6 hi6 hR.2.2.2.1 hcR
  change Q U L 6 = _ at hQemit6
  rw [hind6, hRlow6, hQsix] at hQemit6
  obtain ⟨hUhigh7, hThigh7, hRhigh7, hTsix, hRsix⟩ :=
    sixth_ports (carry U (L - 7)) (carry (T U L) (L - 7))
      (carry (R U L) (L - 7)) (T U L 6) (R U L 6)
      ha6 hb6 hc6 hTemit6 hTtrans6 hRemit6 hQemit6
  have hUlow7 : carry U 7 = 0 := by
    change (U 6 + carry U 6) / 10 = 0
    rw [hUsix, hUlow6]
  have hTlow7 : carry (T U L) 7 = 1 := by
    change (T U L 6 + carry (T U L) 6) / 10 = 1
    rw [hTsix, hTlow6]
  have hRlow7 : carry (R U L) 7 = 0 := by
    change (R U L 6 + carry (R U L) 6) / 10 = 0
    rw [hRsix, hRlow6]
  have hQlow4b := carry_bounded (Q U L) L hQ.2.2.1 4 (Nat.le_of_lt hi4)
  have hQlow5 : carry (Q U L) 5 = 0 := by
    change (Q U L 4 + carry (Q U L) 4) / 10 = 0
    rw [hQfour]
    exact small_bit_quotient 7 _ (by decide) hQlow4b
  have hQlow6 : carry (Q U L) 6 = 1 := by
    change (Q U L 5 + carry (Q U L) 5) / 10 = 1
    rw [hQfive, hQlow5]
  have hQlow7 : carry (Q U L) 7 = 0 := by
    change (Q U L 6 + carry (Q U L) 6) / 10 = 0
    rw [hQsix, hQlow6]
  have hQlow8 : carry (Q U L) 8 = Q U L 7 / 10 := by
    change (Q U L 7 + carry (Q U L) 7) / 10 = Q U L 7 / 10
    rw [hQlow7, Nat.add_zero]
  have hQhigh7b := carry_bounded (Q U L) L hQ.2.2.1
    (L - 7) (Nat.sub_le L 7)
  have hQtrans6 := (folded_carry_transition (Q U L) L 6 hi6 hQ.2.2.2.1).2
  rw [hind6, hQsix] at hQtrans6
  have hQhigh6 : carry (Q U L) (L - 6) = 0 :=
    hQtrans6.trans (small_bit_quotient 2 _ (by decide) hQhigh7b)
  have hQtrans5 := (folded_carry_transition (Q U L) L 5 hi5 hQ.2.2.2.1).2
  rw [hind5, hQfive, hQhigh6] at hQtrans5
  have hQhigh5 : carry (Q U L) (L - 5) = 1 := hQtrans5
  have hBemit6 := next_column_overflow_interior (Q U L) L 6
    (by decide) hi6 hQ.2.2.2.1 hg
  change nextColumns (Q U L) L 6 +
      10 * (carry (Q U L) 7 + carry (Q U L) (L - 6 + 1)) =
    Q U L 6 + Q U L 5 + carry (Q U L) 6 + carry (Q U L) (L - 6) at hBemit6
  rw [hback6, hQlow7, hQhigh5, hQsix, hQfive, hQlow6, hQhigh6] at hBemit6
  have hBsix : nextColumns (Q U L) L 6 = 9 :=
    growth_six_value _ hBemit6
  have hQtrans7 := (folded_carry_transition (Q U L) L 7 hi7 hQ.2.2.2.1).2
  rw [hind7] at hQtrans7
  have hBemit7 := next_column_overflow_interior (Q U L) L 7
    (by decide) hi7 hQ.2.2.2.1 hg
  change nextColumns (Q U L) L 7 +
      10 * (carry (Q U L) 8 + carry (Q U L) (L - 7 + 1)) =
    Q U L 7 + Q U L 6 + carry (Q U L) 7 + carry (Q U L) (L - 7) at hBemit7
  rw [hback7, hQlow8, hQhigh6, hQsix, hQlow7, hQtrans7, Nat.add_zero] at hBemit7
  rw [hBsix] at hCompatible
  have ha := carry_bounded U L hU.2.2.1 (L - 8) (Nat.sub_le L 8)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L - 8) (Nat.sub_le L 8)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L - 8) (Nat.sub_le L 8)
  have he := carry_bounded (Q U L) L hQ.2.2.1 (L - 8) (Nat.sub_le L 8)
  have hUtrans7 := (folded_carry_transition U L 7 hi7 hU.2.2.2.1).2
  rw [hind7, hUhigh7] at hUtrans7
  have hTemit7 := folded_emission_no_overflow U L 7 hi7 hU.2.2.2.1 hcU
  change T U L 7 = _ at hTemit7
  rw [hind7, hUlow7, Nat.add_zero] at hTemit7
  have hTtrans7 := (folded_carry_transition (T U L) L 7 hi7 hT.2.2.2.1).2
  rw [hind7, hThigh7] at hTtrans7
  have hRemit7 := folded_emission_no_overflow (T U L) L 7 hi7 hT.2.2.2.1 hcT
  change R U L 7 = _ at hRemit7
  rw [hind7, hTlow7] at hRemit7
  have hRtrans7 := (folded_carry_transition (R U L) L 7 hi7 hR.2.2.2.1).2
  rw [hind7, hRhigh7] at hRtrans7
  have hQemit7 := folded_emission_no_overflow (R U L) L 7 hi7 hR.2.2.2.1 hcR
  change Q U L 7 = _ at hQemit7
  rw [hind7, hRlow7, Nat.add_zero] at hQemit7
  have hpair := scalar_first_eighth (U 7)
    (carry U (L - 8)) (carry (T U L) (L - 8)) (carry (R U L) (L - 8))
    (carry (Q U L) (L - 8)) (T U L 7) (R U L 7) (Q U L 7)
    (nextColumns (Q U L) L 7) (hU.2.2.1 7 hi7)
    ha hb hc he hUtrans7 hTemit7 hTtrans7 hRemit7 hRtrans7 hQemit7
    hBemit7 hCompatible
  exact ⟨hTsix, hRsix, hUhigh7, hThigh7, hRhigh7, hBsix, hpair⟩

theorem actual196_0001000_eleven_five_nine_eighth_first_support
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
    (hUthree : columnSum d L 3 = 11)
    (hFifth : columnSum d L 4 = 5)
    (hSixth : columnSum d L 5 = 9) :
    8 ≤ L ∧
    (columnSum d L 6 = 4 →
      Q (columnSum d L) L 5 = 16 ∧ Q (columnSum d L) L 6 = 2 ∧
      T (columnSum d L) L 6 = 9 ∧ R (columnSum d L) L 6 = 0 ∧
      carry (columnSum d L) (L - 7) = 1 ∧
      carry (T (columnSum d L) L) (L - 7) = 1 ∧
      carry (R (columnSum d L) L) (L - 7) = 1 ∧
      nextColumns (Q (columnSum d L) L) L 6 = 9 ∧
      FirstEighthPairs (columnSum d L 7) (Q (columnSum d L) L 7)) := by
  obtain ⟨hLseven, _hQthree, hQfour, hTfive, hRfive, _hUhigh6, hThigh6, hcases⟩ :=
    actual196_0001000_eleven_five_nine_future
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hUzero : columnSum d L 0 = 1 :=
    (outer_chain (columnSum d L) L hU hL hcU hcT hcR hQ).1
  have hx0 : 4 ≤ columnSum d L 6 := by
    rcases hcases with hcase | hcase
    · exact hcase.2.2.1
    · exact Nat.le_trans (by decide : 4 ≤ 7) hcase.2.2.1
  have hLeight : 8 ≤ L := by
    rcases seven_or_eight L hLseven with hwidth | height
    · have hsym := hU.2.2.2.1 0 hU.1
      have heq : columnSum d L 0 = columnSum d L 6 := by
        simpa only [hwidth] using hsym
      exact False.elim (four_not_one (columnSum d L 6) hx0 (heq.symm.trans hUzero))
    · exact height
  refine ⟨hLeight, ?_⟩
  intro hUsix
  have hseventh := actual196_0001000_eleven_five_nine_seventh_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth
  rw [hUsix] at hseventh
  obtain ⟨hQfive, hQsix⟩ := first_branch_of_seventh
    (Q (columnSum d L) L 5) (Q (columnSum d L) L 6) hseventh
  have hCompatible := actual_growing_sixth_adjacent
    t d L hcan hLeight hcU hcT hcR hg h0 h1 h2 hpal
  exact ⟨hQfive, hQsix, physical_first_eighth (columnSum d L) L hU hLeight
    hcU hcT hcR hg hFifth hSixth hUsix hTfive hRfive hQfour hQfive hQsix
    hThigh6 hCompatible⟩

#print axioms actual196_0001000_eleven_five_nine_eighth_first_support

end P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport
