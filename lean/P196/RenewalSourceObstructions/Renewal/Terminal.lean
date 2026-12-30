import P196.RenewalSourceObstructions.Renewal.Table
import P196.Drafts.D20261015SafeHighReturnSafeHighFamily.SafeHighFamily

/-!
# Exact terminal repunit value of every X07 block word

The terminal word has a fixed five-symbol exterior and an arbitrary run of 18 coefficients.
Normalization gives the actual decimal digits, from which both the repunit expression and
terminal non-palindromicity follow. All digit words here are least significant first.
-/

namespace PaperX07Renewal

open Agent120.Neutral MultiCounterJunction LatticeBand

def blockWidth : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 8 else 6) + blockWidth bs

theorem row_zero_length (bs : List Bool) : (word (row 0) bs).length = 28 + 2 * blockWidth bs := by
  have hb : (blocks (row 0) bs).length = blockWidth bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        simp only [blocks, blockWidth, List.length_append, ih]
        cases b <;> rfl
  simp only [word, half, List.length_append, List.length_reverse, hb]
  change 8 + (blockWidth bs + 6) + (0 + (8 + (blockWidth bs + 6))) = _
  omega

theorem terminal_blocks (bs : List Bool) :
    blocks (row 10) bs = List.replicate (blockWidth bs) 18 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [blocks, blockWidth, ih]
      cases b
      · change List.replicate 6 18 ++ List.replicate (blockWidth bs) 18 = _
        exact List.replicate_append_replicate
      · change List.replicate 8 18 ++ List.replicate (blockWidth bs) 18 = _
        exact List.replicate_append_replicate

def exterior : List Nat := [1, 6, 9, 12, 17]

def terminalCoeffs (m : Nat) : List Nat :=
  exterior ++ (List.replicate m 18 ++ exterior.reverse)

def terminalDigits (m : Nat) : List Nat :=
  [1, 6, 9, 2, 8] ++ (List.replicate m 9 ++ [8, 3, 0, 7, 1])

theorem terminal_shape (bs : List Bool) :
    word (row 10) bs = terminalCoeffs (23 + 2 * blockWidth bs) := by
  have hh : half (row 10) bs = exterior ++ List.replicate (11 + blockWidth bs) 18 := by
    unfold half
    rw [terminal_blocks]
    change (exterior ++ List.replicate 3 18) ++
      (List.replicate (blockWidth bs) 18 ++ List.replicate 8 18) = _
    rw [List.append_assoc, List.replicate_append_replicate, List.replicate_append_replicate]
    congr 2
    omega
  unfold word
  rw [hh]
  simp only [List.reverse_append, List.reverse_replicate]
  change (exterior ++ List.replicate (11 + blockWidth bs) 18) ++
    ([18] ++ (List.replicate (11 + blockWidth bs) 18 ++ exterior.reverse)) = _
  calc
    _ = exterior ++ ((List.replicate (11 + blockWidth bs) 18 ++ List.replicate 1 18 ++
        List.replicate (11 + blockWidth bs) 18) ++ exterior.reverse) := by
      simp only [List.append_assoc]
      rfl
    _ = terminalCoeffs (23 + 2 * blockWidth bs) := by
      rw [List.replicate_append_replicate, List.replicate_append_replicate]
      unfold terminalCoeffs
      congr 3
      omega

theorem norm_eighteens (m : Nat) :
    norm 10 (List.replicate m 18) 1 = (List.replicate m 9, 1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, norm, ih]

theorem terminal_normalization (m : Nat) :
    norm 10 (terminalCoeffs m) 0 = (terminalDigits m, 0) := by
  have hl : norm 10 exterior 0 = ([1, 6, 9, 2, 8], 1) := by decide +kernel
  have hr : norm 10 exterior.reverse 1 = ([8, 3, 0, 7, 1], 0) := by decide +kernel
  simp only [terminalCoeffs, norm_append, hl, norm_eighteens, hr, terminalDigits]

theorem terminal_actual_digits (m : Nat) :
    digits 10 (val 10 (terminalCoeffs m)) = terminalDigits m := by
  have h := digits_of_norm 10 (by omega) (terminalCoeffs m) (terminalDigits m) 0
    (terminal_normalization m) (by omega)
    (by
      intro _
      unfold terminalDigits
      rw [List.getLast?_append, List.getLast?_append]
      simp)
  simpa using h

private theorem value_bridge (w : List Nat) : val 10 w = SafeHighFamily.value w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [val, SafeHighFamily.value, ih]

theorem nines_value (m : Nat) : val 10 (List.replicate m 9) + 1 = 10 ^ m := by
  rw [value_bridge]
  exact SafeHighFamily.value_nines_add_one m

theorem terminal_digits_value (m : Nat) :
    val 10 (terminalDigits m) + 17039 = 1703900000 * 10 ^ m := by
  have hn := nines_value m
  simp only [terminalDigits, val_append, List.length_replicate]
  simp only [val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul,
    Nat.reducePow, Nat.mul_add, Nat.mul_zero, Nat.add_zero]
  omega

theorem terminal_value (m : Nat) :
    val 10 (terminalCoeffs m) = 17039 * (10 ^ (m + 5) - 1) := by
  have hv := norm_val 10 (terminalCoeffs m) 0
  rw [terminal_normalization] at hv
  simp only [Nat.mul_zero, Nat.add_zero] at hv
  have hd := terminal_digits_value m
  have hp : 1 ≤ 10 ^ (m + 5) := Nat.pow_pos (by omega)
  rw [Nat.pow_add, show 10 ^ 5 = 100000 by decide] at hp ⊢
  have hm : 17039 * (10 ^ m * 100000 - 1) = 17039 * (10 ^ m * 100000) - 17039 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hm]
  rw [Nat.mul_comm (10 ^ m) 100000, ← Nat.mul_assoc]
  omega

theorem terminal_nonpal (m : Nat) : ¬ IsPal 10 (val 10 (terminalCoeffs m)) := by
  intro h
  unfold IsPal at h
  rw [terminal_actual_digits] at h
  have h₂ := congrArg (fun ds : List Nat => ds[1]?) h
  simp [terminalDigits, List.reverse_append, List.reverse_replicate] at h₂

/-- The paper's terminal quotient and doubled exponent, for every finite X/Y block string. -/
theorem row_ten_value (bs : List Bool) :
    val 10 (word (row 10) bs) = 17039 * (10 ^ (word (row 0) bs).length - 1) := by
  rw [terminal_shape, terminal_value, row_zero_length]
  congr 3
  omega

theorem ten_addition_renewal (bs : List Bool) :
    orbit 10 (val 10 (word (row 0) bs)) 10 =
      17039 * (10 ^ (word (row 0) bs).length - 1) := by
  rw [row_orbit 10 (by omega), row_ten_value]

/-- Every actual integer in this ten-step segment, including the endpoint, avoids palindromes. -/
theorem renewal_nonpal (bs : List Bool) (t : Nat) (ht : t ≤ 10) :
    ¬ IsPal 10 (orbit 10 (val 10 (word (row 0) bs)) t) := by
  by_cases h : t < 10
  · exact intermediate_nonpal t h bs
  · have he : t = 10 := by omega
    rw [he, row_orbit 10 (by omega), terminal_shape]
    exact terminal_nonpal _

#print axioms row_ten_value
#print axioms ten_addition_renewal
#print axioms renewal_nonpal

end PaperX07Renewal
