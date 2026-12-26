import P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture

/-!
SOURCE_ONLY_UNCOMPILED.
A necessary correlated seventh-column restriction for the SAME accepted
actual196 history with U3=11, U4=5 and U5=9.  The accepted FiveNine theorem
is consumed unchanged.  Its two Q5 branches remain coupled to the actual
reflected carry of R and to U6.  The new restriction uses the accepted
adjacent-column API on the SAME growing successor B of Q.
No existence, contradiction, or global P196 conclusion is claimed.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenFiveNineFuture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def FiveNineSeventhSupport (p x q : Nat) : Prop :=
  (p = 16 ∧
    ((x = 4 ∧ q = 2) ∨
     (x = 5 ∧ (q = 3 ∨ q = 4 ∨ q = 7 ∨ q = 8 ∨ q = 9)) ∨
     (x = 6 ∧ (q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 16 ∨ q = 17 ∨ q = 18)) ∨
     (x = 7 ∧ q = 9))) ∨
  (p = 17 ∧
    ((x = 7 ∧ (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 6)) ∨
     (x = 8 ∧ (q = 7 ∨ q = 8 ∨ q = 10 ∨ q = 11 ∨ q = 12)) ∨
     (x = 9 ∧ (q = 15 ∨ q = 16 ∨ q = 17))))

private theorem bit_cases (a : Nat) (ha : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  omega

private theorem four_to_nine_cases (x : Nat) (hlo : 4 ≤ x) (hhi : x ≤ 9) :
    x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by
  omega

private theorem five_bit_quotient (a : Nat) (ha : a ≤ 1) :
    (5 + a) / 10 = 0 := by
  omega

private theorem seven_bit_quotient (a : Nat) (ha : a ≤ 1) :
    (7 + a) / 10 = 0 := by
  omega

private theorem eighteen_bit_quotient (a : Nat) (ha : a ≤ 1) :
    (18 + a) / 10 = 1 := by
  omega

private theorem sixteen_two_bit_quotient (w a : Nat)
    (hw : w ≤ 1) (ha : a ≤ 1) :
    (16 + w + a) / 10 = 1 := by
  omega

private theorem fifth_growth_value (w v : Nat)
    (he : v + 10 * (1 + 0) = (16 + w) + 7 + 0 + 1) :
    v = 14 + w := by
  omega

private theorem back_indices (L : Nat) (hL : 7 ≤ L) :
    (L - 5 + 1 = L - 4) ∧ (L - 6 + 1 = L - 5) := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

/-- Keep the subtraction consequence in a context containing only the one
additive equality.  The row and compatibility hypotheses are not needed. -/
private theorem scalar_subtract_from_add_equality (u s r : Nat)
    (h : u + s = r) : u = r - s := by
  omega

/-- Only six values of x and four carry bits are split.  Dependent row
values are substituted before the arithmetic simplification. -/
private theorem scalar_future_support
    (x a b c e w y z q v : Nat)
    (hx0 : 4 ≤ x) (hx1 : x ≤ 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hU : 0 = (x + a) / 10)
    (hT : y = x % 10 + (x + a) % 10)
    (hThigh : 1 = (y + b) / 10)
    (hR : z = (y + 1) % 10 + (y + b) % 10)
    (hRhigh : w = (z + c) / 10)
    (hQ : q = (z + 1) % 10 + (z + c) % 10)
    (hGrowth : v + 10 * ((q + 1) / 10 + 1) =
      q + (16 + w) + 1 + (q + e) / 10)
    (hCompatible : Compatible (14 + w) v) :
    FiveNineSeventhSupport (16 + w) x q := by
  have _ := hU
  have _ := hThigh
  have _ := hGrowth
  have _ := hCompatible
  have hv : v = q + (16 + w) + 1 + (q + e) / 10 -
      10 * ((q + 1) / 10 + 1) := by
    exact scalar_subtract_from_add_equality v
      (10 * ((q + 1) / 10 + 1))
      (q + (16 + w) + 1 + (q + e) / 10) hGrowth
  subst v
  subst y
  subst z
  subst q
  subst w
  rcases four_to_nine_cases x hx0 hx1 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals rcases bit_cases e he with rfl | rfl
  all_goals simp [FiveNineSeventhSupport, Compatible, labelClass] at *
  all_goals omega

/-- The growing successor is canonically the fourth actual future word.
The terminal palindrome therefore supplies the original three-nongrowth
adjacency condition at its actual columns 5 and 6. -/
private theorem actual_growing_fifth_adjacent
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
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
    Compatible (nextColumns (Q (columnSum d L) L) L 5)
      (nextColumns (Q (columnSum d L) L) L 6) := by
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
  have hi : 5 + 1 < L + 1 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL) (Nat.lt_succ_self L)
  have hcompat := canonical_three_nongrowth_adjacent
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7 5 hi
  simpa only [← hBrow] using hcompat

private theorem physical_five_nine_seventh
    (U : Nat → Nat) (L w : Nat)
    (hU : Admissible L U) (hL : 7 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (hUfour : U 4 = 5) (hUfive : U 5 = 9)
    (hTfive : T U L 5 = 18) (hRfive : R U L 5 = 18)
    (hQfour : Q U L 4 = 7) (hQfive : Q U L 5 = 16 + w)
    (hUhigh6 : carry U (L - 6) = 0)
    (hThigh6 : carry (T U L) (L - 6) = 1)
    (hRhigh6 : carry (R U L) (L - 6) = w)
    (hw : w ≤ 1) (hx0 : 4 ≤ U 6) (hx1 : U 6 ≤ 9)
    (hCompatible : Compatible (nextColumns (Q U L) L 5)
      (nextColumns (Q U L) L 6)) :
    FiveNineSeventhSupport (Q U L 5) (U 6) (Q U L 6) := by
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 7) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 7) hL
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hind4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hind6 : L - 1 - 6 = L - 7 := Nat.sub_sub L 1 6
  obtain ⟨hback5, hback6⟩ := back_indices L hL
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
    exact five_bit_quotient _ hUlow4b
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
  have hQlow4b := carry_bounded (Q U L) L hQ.2.2.1 4 (Nat.le_of_lt hi4)
  have hQlow5 : carry (Q U L) 5 = 0 := by
    change (Q U L 4 + carry (Q U L) 4) / 10 = 0
    rw [hQfour]
    exact seven_bit_quotient _ hQlow4b
  have hQlow6 : carry (Q U L) 6 = 1 := by
    change (Q U L 5 + carry (Q U L) 5) / 10 = 1
    rw [hQfive, hQlow5]
    exact sixteen_two_bit_quotient w 0 hw (by decide)
  have hQlow7 : carry (Q U L) 7 = (Q U L 6 + 1) / 10 := by
    change (Q U L 6 + carry (Q U L) 6) / 10 = (Q U L 6 + 1) / 10
    rw [hQlow6]
  have hQhigh5b := carry_bounded (Q U L) L hQ.2.2.1
    (L - 5) (Nat.sub_le L 5)
  have hQhigh6b := carry_bounded (Q U L) L hQ.2.2.1
    (L - 6) (Nat.sub_le L 6)
  have hQtrans4 := (folded_carry_transition (Q U L) L 4 hi4 hQ.2.2.2.1).2
  rw [hind4, hQfour] at hQtrans4
  have hQhigh4 : carry (Q U L) (L - 4) = 0 :=
    hQtrans4.trans (seven_bit_quotient _ hQhigh5b)
  have hQtrans5 := (folded_carry_transition (Q U L) L 5 hi5 hQ.2.2.2.1).2
  rw [hind5, hQfive] at hQtrans5
  have hQhigh5 : carry (Q U L) (L - 5) = 1 :=
    hQtrans5.trans (sixteen_two_bit_quotient _ _ hw hQhigh6b)
  have hQtrans6 := (folded_carry_transition (Q U L) L 6 hi6 hQ.2.2.2.1).2
  rw [hind6] at hQtrans6
  have hBemit5 := next_column_overflow_interior (Q U L) L 5
    (by decide) hi5 hQ.2.2.2.1 hg
  change nextColumns (Q U L) L 5 +
      10 * (carry (Q U L) 6 + carry (Q U L) (L - 5 + 1)) =
    Q U L 5 + Q U L 4 + carry (Q U L) 5 + carry (Q U L) (L - 5) at hBemit5
  rw [hback5, hQlow6, hQhigh4, hQfive, hQfour, hQlow5, hQhigh5] at hBemit5
  have hBfive : nextColumns (Q U L) L 5 = 14 + w :=
    fifth_growth_value w _ hBemit5
  have hBemit6 := next_column_overflow_interior (Q U L) L 6
    (by decide) hi6 hQ.2.2.2.1 hg
  change nextColumns (Q U L) L 6 +
      10 * (carry (Q U L) 7 + carry (Q U L) (L - 6 + 1)) =
    Q U L 6 + Q U L 5 + carry (Q U L) 6 + carry (Q U L) (L - 6) at hBemit6
  rw [hback6, hQlow7, hQhigh5, hQfive, hQlow6, hQtrans6] at hBemit6
  have hCompatible' : Compatible (14 + w) (nextColumns (Q U L) L 6) := by
    simpa only [hBfive] using hCompatible
  have ha := carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L - 7) (Nat.sub_le L 7)
  have he := carry_bounded (Q U L) L hQ.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hUtrans6 := (folded_carry_transition U L 6 hi6 hU.2.2.2.1).2
  rw [hind6, hUhigh6] at hUtrans6
  have hTemit6 := folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
  change T U L 6 = _ at hTemit6
  rw [hind6, hUlow6, Nat.add_zero] at hTemit6
  have hTtrans6 := (folded_carry_transition (T U L) L 6 hi6 hT.2.2.2.1).2
  rw [hind6, hThigh6] at hTtrans6
  have hRemit6 := folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
  change R U L 6 = _ at hRemit6
  rw [hind6, hTlow6] at hRemit6
  have hRtrans6 := (folded_carry_transition (R U L) L 6 hi6 hR.2.2.2.1).2
  rw [hind6, hRhigh6] at hRtrans6
  have hQemit6 := folded_emission_no_overflow (R U L) L 6 hi6 hR.2.2.2.1 hcR
  change Q U L 6 = _ at hQemit6
  rw [hind6, hRlow6] at hQemit6
  have hsupport := scalar_future_support (U 6)
    (carry U (L - 7)) (carry (T U L) (L - 7))
    (carry (R U L) (L - 7)) (carry (Q U L) (L - 7)) w
    (T U L 6) (R U L 6) (Q U L 6) (nextColumns (Q U L) L 6)
    hx0 hx1 ha hb hc he hUtrans6 hTemit6 hTtrans6 hRemit6 hRtrans6
    hQemit6 hBemit6 hCompatible'
  simpa only [hQfive] using hsupport

theorem actual196_0001000_eleven_five_nine_seventh_support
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
    FiveNineSeventhSupport
      (Q (columnSum d L) L 5) (columnSum d L 6) (Q (columnSum d L) L 6) := by
  obtain ⟨hLseven, _hQthree, hQfour, hTfive, hRfive, hUhigh6, hThigh6, hcases⟩ :=
    actual196_0001000_eleven_five_nine_future
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hCompatible := actual_growing_fifth_adjacent
    t d L hcan hLseven hcU hcT hcR hg h0 h1 h2 hpal
  have hw : carry (R (columnSum d L) L) (L - 6) ≤ 1 := by
    rcases hcases with hcase | hcase
    · simpa only [hcase.2.1] using (show (0 : Nat) ≤ 1 by decide)
    · simpa only [hcase.2.1] using (show (1 : Nat) ≤ 1 by decide)
  have hQfive : Q (columnSum d L) L 5 =
      16 + carry (R (columnSum d L) L) (L - 6) := by
    rcases hcases with hcase | hcase
    · simpa only [hcase.2.1] using hcase.1
    · simpa only [hcase.2.1] using hcase.1
  have hx0 : 4 ≤ columnSum d L 6 := by
    rcases hcases with hcase | hcase
    · exact hcase.2.2.1
    · exact Nat.le_trans (by decide : 4 ≤ 7) hcase.2.2.1
  have hx1 : columnSum d L 6 ≤ 9 := by
    rcases hcases with hcase | hcase
    · exact Nat.le_trans hcase.2.2.2 (by decide : 7 ≤ 9)
    · exact hcase.2.2.2
  exact physical_five_nine_seventh (columnSum d L) L
    (carry (R (columnSum d L) L) (L - 6)) hU hLseven hcU hcT hcR hg
    hFifth hSixth hTfive hRfive hQfour hQfive hUhigh6 hThigh6 rfl
    hw hx0 hx1 hCompatible

#print axioms actual196_0001000_eleven_five_nine_seventh_support

end P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport
