import Std

/-!
Finite decimal carry arithmetic for the four-digit middle of a wide B shell.
The hypotheses state both actual carry recurrences, decimal digit bounds,
and the two palindrome constraints supplied by the surrounding shell.
No bound on a carry is assumed: all required carry bounds follow from the
equations. This module does not identify a global orbit or a shell word.
-/

namespace X07WideBMiddleFour

/- SOURCE_ONLY_NOT_COMPILED_NOT_AUTHORIZED_FOR_NATIVE.
   Proof-localization draft for author57's unchanged public specification. -/

private theorem carry_le_one_of_upper
    (n x c : Nat) (hn : n ≤ 19) (h : n = x + 10*c) : c ≤ 1 := by
  omega

private theorem pair_le_eighteen
    (A u v : Nat) (hu : u ≤ 9) (hv : v ≤ 9)
    (hA : A = u+v) : A ≤ 18 := by
  omega

private theorem first_carry_zero
    (a x0 x3 r1 r3 : Nat)
    (h0 : a = x0 + 10*r1) (h3 : a+r3 = x3)
    (hx3 : x3 ≤ 9) : r1 = 0 := by
  omega

private theorem first_carries_equal
    (b x1 x2 r1 r2 r3 : Nat)
    (h1 : b+r1 = x1 + 10*r2) (h2 : b+r2 = x2 + 10*r3)
    (hr10 : r1 = 0) (hx1 : x1 ≤ 9) (hx2 : x2 ≤ 9)
    (hr3 : r3 ≤ 1) : r2 = r3 := by
  omega

private theorem outer_sum_formula
    (a x0 x3 r1 r3 A : Nat)
    (h0 : a = x0 + 10*r1) (h3 : a+r3 = x3)
    (hA : A = x0+x3) (hr10 : r1 = 0) : A = 2*a+r3 := by
  omega

private theorem inner_sum_formula
    (b x1 x2 r1 r2 r3 B : Nat)
    (h1 : b+r1 = x1 + 10*r2) (h2 : b+r2 = x2 + 10*r3)
    (hB : B = x1+x2) (hr10 : r1 = 0) (hr23 : r2 = r3) :
    B+19*r3 = 2*b := by
  omega

private theorem outer_carries_equal
    (A y0 y3 c1 c3 c4 : Nat)
    (g0 : A+1 = y0 + 10*c1) (pal0 : y0 = 1+c4)
    (g3 : A+c3 = y3 + 10*c4) (hy3 : y3 ≤ 9)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) : c1 = c4 := by
  omega

private theorem outer_sum_eleven
    (A y0 c1 c4 : Nat)
    (g0 : A+1 = y0 + 10*c1) (pal0 : y0 = 1+c4)
    (hc14 : c1 = c4) : A = 11*c4 := by
  omega

private theorem outer_bit_matches
    (a r c : Nat) (hr : r ≤ 1) (hc : c ≤ 1)
    (h : 2*a+r = 11*c) : r = c := by
  omega

private theorem outer_parameter
    (a r c : Nat) (h : 2*a+r = 11*c) (hr : r = c) : a = 5*c := by
  omega

private theorem inner_balance
    (A B y1 y3 c1 c2 c3 c4 : Nat)
    (g1 : B+c1 = y1 + 10*c2) (g3 : A+c3 = y3 + 10*c4)
    (pal1 : y1 = y3) (hA11 : A = 11*c4) (hc14 : c1 = c4) :
    B = c3+10*c2 := by
  omega

private theorem inner_carries_equal
    (B y2 c2 c3 : Nat) (hB23 : B = c3+10*c2)
    (g2 : B+c2 = y2 + 10*c3) (hy2 : y2 ≤ 9)
    (hc2 : c2 ≤ 1) : c2 = c3 := by
  omega

private theorem inner_sum_eleven
    (B c2 c3 : Nat) (hB23 : B = c3+10*c2)
    (hc23 : c2 = c3) : B = 11*c3 := by
  omega

private theorem second_bit_matches
    (b c3 c4 : Nat) (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1)
    (h : 11*c3+19*c4 = 2*b) : c3 = c4 := by
  omega

private theorem inner_parameter
    (b c3 c4 : Nat) (h : 11*c3+19*c4 = 2*b)
    (hc34 : c3 = c4) : b = 15*c4 := by
  omega

private theorem bit_cases (c : Nat) (hc : c ≤ 1) : c = 0 ∨ c = 1 := by
  omega

private theorem first_outer_digit
    (a x r c : Nat) (ha : a = 5*c) (hr : r = 0)
    (h : a = x + 10*r) : x = 5*c := by
  omega

private theorem first_inner_digit
    (b x r s c : Nat) (hb : b = 15*c) (hr : r = 0) (hs : s = c)
    (h : b+r = x + 10*s) : x = 5*c := by
  omega

private theorem second_inner_digit
    (b x r s c : Nat) (hb : b = 15*c) (hr : r = c) (hs : s = c)
    (h : b+r = x + 10*s) : x = 6*c := by
  omega

private theorem last_outer_digit
    (a x r c : Nat) (ha : a = 5*c) (hr : r = c)
    (h : a+r = x) : x = 6*c := by
  omega

private theorem second_pass_digit
    (T x r s c : Nat) (hT : T = 11*c) (hr : r = c) (hs : s = c)
    (h : T+r = x + 10*s) : x = 2*c := by
  omega


/-- The complete four-digit middle has exactly two possible local solutions. -/
theorem four_digit_middle_cases
    (a b x0 x1 x2 x3 r1 r2 r3 A B y0 y1 y2 y3 c1 c2 c3 c4 : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18)
    (hx0 : x0 ≤ 9) (hx1 : x1 ≤ 9) (hx2 : x2 ≤ 9) (hx3 : x3 ≤ 9)
    (hy0 : y0 ≤ 9) (hy1 : y1 ≤ 9) (hy2 : y2 ≤ 9) (hy3 : y3 ≤ 9)
    (h0 : a = x0 + 10*r1)
    (h1 : b+r1 = x1 + 10*r2)
    (h2 : b+r2 = x2 + 10*r3)
    (h3 : a+r3 = x3)
    (hA : A = x0+x3) (hB : B = x1+x2)
    (g0 : A+1 = y0 + 10*c1)
    (g1 : B+c1 = y1 + 10*c2)
    (g2 : B+c2 = y2 + 10*c3)
    (g3 : A+c3 = y3 + 10*c4)
    (pal0 : y0 = 1+c4) (pal1 : y1 = y3) :
    (a = 0 ∧ b = 0 ∧
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
      r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ A = 0 ∧ B = 0 ∧
      y0 = 1 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
    (a = 5 ∧ b = 15 ∧
      x0 = 5 ∧ x1 = 5 ∧ x2 = 6 ∧ x3 = 6 ∧
      r1 = 0 ∧ r2 = 1 ∧ r3 = 1 ∧ A = 11 ∧ B = 11 ∧
      y0 = 2 ∧ y1 = 2 ∧ y2 = 2 ∧ y3 = 2 ∧
      c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1) := by
  have _ : y0 ≤ 9 ∧ y1 ≤ 9 := ⟨hy0, hy1⟩
  have hA_bound : A ≤ 18 :=
    pair_le_eighteen A x0 x3 hx0 hx3 hA
  have hB_bound : B ≤ 18 :=
    pair_le_eighteen B x1 x2 hx1 hx2 hB
  have hr1 : r1 ≤ 1 :=
    carry_le_one_of_upper a x0 r1
      (Nat.le_trans ha (show (18 : Nat) ≤ 19 by decide)) h0
  have hr2 : r2 ≤ 1 :=
    carry_le_one_of_upper (b+r1) x1 r2 (Nat.add_le_add hb hr1) h1
  have hr3 : r3 ≤ 1 :=
    carry_le_one_of_upper (b+r2) x2 r3 (Nat.add_le_add hb hr2) h2
  have hc1 : c1 ≤ 1 :=
    carry_le_one_of_upper (A+1) y0 c1
      (Nat.add_le_add hA_bound (show (1 : Nat) ≤ 1 by decide)) g0
  have hc2 : c2 ≤ 1 :=
    carry_le_one_of_upper (B+c1) y1 c2 (Nat.add_le_add hB_bound hc1) g1
  have hc3 : c3 ≤ 1 :=
    carry_le_one_of_upper (B+c2) y2 c3 (Nat.add_le_add hB_bound hc2) g2
  have hc4 : c4 ≤ 1 :=
    carry_le_one_of_upper (A+c3) y3 c4 (Nat.add_le_add hA_bound hc3) g3
  have hr10 : r1 = 0 := first_carry_zero a x0 x3 r1 r3 h0 h3 hx3
  have hr23 : r2 = r3 :=
    first_carries_equal b x1 x2 r1 r2 r3 h1 h2 hr10 hx1 hx2 hr3
  have houter : A = 2*a+r3 := outer_sum_formula a x0 x3 r1 r3 A h0 h3 hA hr10
  have hinner : B+19*r3 = 2*b :=
    inner_sum_formula b x1 x2 r1 r2 r3 B h1 h2 hB hr10 hr23
  have hc14 : c1 = c4 :=
    outer_carries_equal A y0 y3 c1 c3 c4 g0 pal0 g3 hy3 hc3 hc4
  have hA11 : A = 11*c4 := outer_sum_eleven A y0 c1 c4 g0 pal0 hc14
  have houter_balance : 2*a+r3 = 11*c4 := houter.symm.trans hA11
  have hr34 : r3 = c4 := outer_bit_matches a r3 c4 hr3 hc4 houter_balance
  have ha5 : a = 5*c4 := outer_parameter a r3 c4 houter_balance hr34
  have hB23 : B = c3+10*c2 :=
    inner_balance A B y1 y3 c1 c2 c3 c4 g1 g3 pal1 hA11 hc14
  have hc23 : c2 = c3 := inner_carries_equal B y2 c2 c3 hB23 g2 hy2 hc2
  have hB11 : B = 11*c3 := inner_sum_eleven B c2 c3 hB23 hc23
  have hinner_balance : 11*c3+19*c4 = 2*b := by
    simpa only [hB11, hr34] using hinner
  have hc34 : c3 = c4 := second_bit_matches b c3 c4 hc3 hc4 hinner_balance
  have hb15 : b = 15*c4 := inner_parameter b c3 c4 hinner_balance hc34
  have hc4cases : c4 = 0 ∨ c4 = 1 := bit_cases c4 hc4
  have hr24 : r2 = c4 := hr23.trans hr34
  have hc24 : c2 = c4 := hc23.trans hc34
  have hB4 : B = 11*c4 := hB11.trans (congrArg (fun n : Nat => 11*n) hc34)
  have hx05 : x0 = 5*c4 := first_outer_digit a x0 r1 c4 ha5 hr10 h0
  have hx15 : x1 = 5*c4 := first_inner_digit b x1 r1 r2 c4 hb15 hr10 hr24 h1
  have hx26 : x2 = 6*c4 := second_inner_digit b x2 r2 r3 c4 hb15 hr24 hr34 h2
  have hx36 : x3 = 6*c4 := last_outer_digit a x3 r3 c4 ha5 hr34 h3
  have hy12 : y1 = 2*c4 := second_pass_digit B y1 c1 c2 c4 hB4 hc14 hc24 g1
  have hy22 : y2 = 2*c4 := second_pass_digit B y2 c2 c3 c4 hB4 hc24 hc34 g2
  have hy32 : y3 = 2*c4 := second_pass_digit A y3 c3 c4 c4 hA11 hc34 rfl g3
  have normalized :
      a = 5*c4 ∧ b = 15*c4 ∧
      x0 = 5*c4 ∧ x1 = 5*c4 ∧ x2 = 6*c4 ∧ x3 = 6*c4 ∧
      r1 = 0 ∧ r2 = c4 ∧ r3 = c4 ∧ A = 11*c4 ∧ B = 11*c4 ∧
      y0 = 1+c4 ∧ y1 = 2*c4 ∧ y2 = 2*c4 ∧ y3 = 2*c4 ∧
      c1 = c4 ∧ c2 = c4 ∧ c3 = c4 ∧ c4 = c4 :=
    ⟨ha5, hb15, hx05, hx15, hx26, hx36, hr10, hr24, hr34, hA11, hB4,
      pal0, hy12, hy22, hy32, hc14, hc24, hc34, rfl⟩
  rcases hc4cases with hz | ho
  · left
    simpa only [hz, Nat.mul_zero, Nat.add_zero] using normalized
  · right
    simpa only [ho, Nat.mul_one] using normalized


end X07WideBMiddleFour

#print axioms X07WideBMiddleFour.four_digit_middle_cases
