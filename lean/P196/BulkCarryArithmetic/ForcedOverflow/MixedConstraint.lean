import P196.BulkCarryArithmetic.ForcedOverflow.Basic

/-! REPORT_214 Section 6.4: exact period-three no-overflow differences.
The inputs may contain zero or eighteen, but not the carry-transmitting nine. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperMixedCarries PaperBulkExamples

theorem nonnine_nooverflow {q v c h : Row} (s : Step false q v c h)
    (hn : ∀ i, q i ≠ 9) (i : Int) :
    (v i : Int) = 2 * (q i : Int) - 20 * ((q i / 10 : Nat) : Int) +
      ((q (i - 1) / 10 : Nat) : Int) + ((q (i + 1) / 10 : Nat) : Int) := by
  have hc := s.low (i - 1)
  rw [Int.sub_add_cancel, carry_reset _ _ (s.coefficients _) (hn _) (s.lowBit _)] at hc
  have hc' := s.low i
  rw [carry_reset _ _ (s.coefficients _) (hn _) (s.lowBit _)] at hc'
  have hh := s.high i
  rw [carry_reset _ _ (s.coefficients _) (hn _) (s.highBit _)] at hh
  have hh' := s.high (i + 1)
  rw [carry_reset _ _ (s.coefficients _) (hn _) (s.highBit _)] at hh'
  have hl := Nat.mod_add_div (q i + c i) 10
  rw [← s.low i, hc'] at hl
  have hr := Nat.mod_add_div (q i + h (i + 1)) 10
  rw [← s.high i, hh] at hr
  have ho := s.output i
  simp only [Bool.false_eq_true, if_false, lowerDigit, upperDigit] at ho
  omega

theorem period3_neighbor_sum (f : Row) (hp : ∀ i, f (i + 3) = f i) (i : Int) :
    f (i - 1) + f i + f (i + 1) = f 0 + f 1 + f 2 := by
  have h0 := periodic_index f 3 (by decide) hp i
  have hm := periodic_index f 3 (by decide) hp (i - 1)
  have h1 := periodic_index f 3 (by decide) hp (i + 1)
  rw [index_prev 3 (by decide)] at hm
  rw [index_next 3 (by decide)] at h1
  have hi := index_lt 3 (by decide) i
  have hc : index 3 i = 0 ∨ index 3 i = 1 ∨ index 3 i = 2 := by omega
  rcases hc with hc | hc | hc <;> rw [hc] at h0 hm h1 <;>
    simp at h0 hm h1 <;> omega

def carryCount3 (q : Row) : Nat := q 0 / 10 + q 1 / 10 + q 2 / 10

theorem cyclic3_nooverflow_formula {q v c h : Row} (s : CyclicStep 3 false q v c h)
    (hn : ∀ i, q i ≠ 9) (i : Int) :
    (v i : Int) = 2 * (q i : Int) - 21 * ((q i / 10 : Nat) : Int) + (carryCount3 q : Int) := by
  have hf := nonnine_nooverflow s.toStep hn i
  have hp : ∀ i, (q (i + 3) / 10) = q i / 10 := by
    intro i
    exact congrArg (fun n => n / 10) (s.coefficients_periodic i)
  have hsum := period3_neighbor_sum (fun i => q i / 10) hp i
  unfold carryCount3
  omega

theorem cyclic3_difference_mod21 {q v c h : Row} (s : CyclicStep 3 false q v c h)
    (hn : ∀ i, q i ≠ 9) (i j : Int) :
    ((v i : Int) - v j) % 21 = (2 * ((q i : Int) - q j)) % 21 := by
  have hi := cyclic3_nooverflow_formula s hn i
  have hj := cyclic3_nooverflow_formula s hn j
  omega

theorem cyclic3_sum_balance {q v c h : Row} (s : CyclicStep 3 false q v c h)
    (hn : ∀ i, q i ≠ 9) :
    v 0 + v 1 + v 2 + 18 * carryCount3 q = 2 * (q 0 + q 1 + q 2) := by
  have h0 := cyclic3_nooverflow_formula s hn 0
  have h1 := cyclic3_nooverflow_formula s hn 1
  have h2 := cyclic3_nooverflow_formula s hn 2
  unfold carryCount3 at *
  omega

theorem doubled_residue_iteration (d : Nat → Int) (n : Nat)
    (h : ∀ t, t < n → d (t + 1) % 21 = (2 * d t) % 21) :
    d n % 21 = ((2 : Int) ^ n * d 0) % 21 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n (by omega), Int.mul_emod, ih (by intro t ht; apply h t; omega), ← Int.mul_emod]
    have he : (2 : Int) * (2 ^ n * d 0) = 2 ^ (n + 1) * d 0 := by
      rw [Int.pow_succ]
      ac_rfl
    rw [he]

/-- Exactly six successive actual F0 phases suffice for the necessary
pairwise-difference congruence; no actual return equality is asserted. -/
theorem six_nooverflow_difference (q c h : Nat → Row)
    (hs : ∀ t, t < 6 → CyclicStep 3 false (q t) (q (t + 1)) (c t) (h t))
    (hn : ∀ t, t < 6 → ∀ i, q t i ≠ 9) (i j : Int) :
    ((q 6 i : Int) - q 6 j) % 21 = ((q 0 i : Int) - q 0 j) % 21 := by
  have he := doubled_residue_iteration (fun t => (q t i : Int) - q t j) 6
    (fun t ht => cyclic3_difference_mod21 (hs t ht) (hn t ht) i j)
  change ((q 6 i : Int) - q 6 j) % 21 = ((2 : Int) ^ 6 * ((q 0 i : Int) - q 0 j)) % 21 at he
  rw [Int.mul_emod, show (2 : Int) ^ 6 % 21 = 1 by decide +kernel] at he
  simpa using he

#print axioms cyclic3_nooverflow_formula
#print axioms cyclic3_difference_mod21
#print axioms cyclic3_sum_balance
#print axioms six_nooverflow_difference

end PaperForcedOverflow
