import P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge
import P196.LatticeBand.Band

/-!
Exact word algebra for the R33 parity correction and the S42 mod-11 gates.
The existing alternatingSum and paritySign definitions are reused unchanged.
-/

namespace PaperMod11

open Agent2Exterior

/-- Alias of the repository's existing repeated-band constructor. -/
abbrev copies := LatticeBand.rp

@[simp] theorem copies_zero (W : List Nat) : copies W 0 = [] := rfl

@[simp] theorem copies_succ (W : List Nat) (k : Nat) :
    copies W (k + 1) = W ++ copies W k := rfl

theorem paritySign_add (n m : Nat) :
    paritySign (n + m) = paritySign n * paritySign m := by
  induction n with
  | zero => simp [paritySign]
  | succ n ih => simp [Nat.succ_add, paritySign, ih, Int.neg_mul]

theorem paritySign_mod (n : Nat) :
    paritySign n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paritySign, ih]
    have hbound := Nat.mod_lt n (by decide : 0 < 2)
    by_cases h : n % 2 = 0
    · have hn : (n + 1) % 2 ≠ 0 := by omega
      simp [h, hn]
    · have hn : (n + 1) % 2 = 0 := by omega
      simp [h, hn]

theorem sign_copies_even (U : List Nat) (hU : U.length % 2 = 0) (k : Nat) :
    paritySign (copies U k).length = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ, List.length_append, paritySign_add, ih,
      paritySign_mod, if_pos hU]
    rfl

theorem sign_copies_odd (U : List Nat) (hU : U.length % 2 = 1) (k : Nat) :
    paritySign (copies U k).length = paritySign k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ, List.length_append, paritySign_add, ih,
      paritySign_mod U.length, if_neg (by omega), paritySign]
    simp

theorem alternating_copies_even (U : List Nat) (hU : U.length % 2 = 0) (k : Nat) :
    alternatingSum (copies U k) = (k : Int) * alternatingSum U := by
  induction k with
  | zero => simp [alternatingSum]
  | succ k ih =>
    rw [copies_succ, alternatingSum_append, ih, paritySign_mod, if_pos hU]
    simp only [Int.one_mul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem alternating_copies_odd (U : List Nat) (hU : U.length % 2 = 1) (k : Nat) :
    alternatingSum (copies U k) = if k % 2 = 0 then 0 else alternatingSum U := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ, alternatingSum_append, ih, paritySign_mod, if_neg (by omega)]
    have hbound := Nat.mod_lt k (by decide : 0 < 2)
    by_cases h : k % 2 = 0
    · have hn : (k + 1) % 2 ≠ 0 := by omega
      simp [h, hn]
    · have hn : (k + 1) % 2 = 0 := by omega
      simp [h, hn]
      omega

def folded (H C : List Nat) : List Nat := H ++ C ++ H.reverse

/-- R33: the odd-centre identity is exact over the integers. -/
theorem folded_odd (H C : List Nat) (hC : C.length % 2 = 1) :
    alternatingSum (folded H C) =
      2 * alternatingSum H + paritySign H.length * alternatingSum C := by
  unfold folded
  rw [alternatingSum_append, alternatingSum_append, List.length_append,
    paritySign_add, alternatingSum_reverse, paritySign_mod C.length,
    if_neg (by omega)]
  rcases paritySign_cases H.length with h | h <;> simp [h] <;> omega

/-- Every even-length palindrome has exactly zero alternating sum. -/
theorem palindrome_even_zero (C : List Nat) (hC : C.reverse = C)
    (heven : C.length % 2 = 0) : alternatingSum C = 0 := by
  have h := alternatingSum_reverse C
  rw [hC, paritySign_mod, if_pos heven] at h
  simp only [Int.neg_mul, Int.one_mul] at h
  omega

/-- R33: even centres cannot be subjected to the odd-centre mod-11 gate. -/
theorem folded_even (H C : List Nat) (hC : C.reverse = C)
    (heven : C.length % 2 = 0) : alternatingSum (folded H C) = 0 := by
  have hc := palindrome_even_zero C hC heven
  unfold folded
  rw [alternatingSum_append, alternatingSum_append, List.length_append,
    paritySign_add, alternatingSum_reverse, paritySign_mod C.length,
    if_pos heven, hc]
  rcases paritySign_cases H.length with h | h <;> simp [h] <;> omega

theorem copies_zero_mod11 (W : List Nat) (hW : alternatingSum W % 11 = 0)
    (q : Nat) : alternatingSum (copies W q) % 11 = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [copies_succ, alternatingSum_append]
    rcases paritySign_cases W.length with h | h <;> simp only [h,
      Int.one_mul, Int.neg_mul, Int.one_mul] <;> omega

theorem root_prefix_zero_mod11 (B W : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (q : Nat) : alternatingSum (B ++ copies W q) % 11 = 0 := by
  have hc := copies_zero_mod11 W hW q
  rw [alternatingSum_append]
  rcases paritySign_cases B.length with h | h <;> simp only [h,
    Int.one_mul, Int.neg_mul, Int.one_mul] <;> omega

/-- Removing any zero-charge exterior preserves the zero-residue test. -/
theorem strip_root_gate (E J R C : List Nat)
    (hE : alternatingSum E % 11 = 0) (hC : C.length % 2 = 1) :
    alternatingSum (folded (E ++ J ++ R) C) % 11 = 0 ↔
      (2 * alternatingSum J + paritySign J.length *
        (2 * alternatingSum R + paritySign R.length * alternatingSum C)) % 11 = 0 := by
  rw [folded_odd _ _ hC]
  simp only [alternatingSum_append, List.length_append, paritySign_add]
  rcases paritySign_cases E.length with he | he <;>
    rcases paritySign_cases J.length with hj | hj <;>
    rcases paritySign_cases R.length with hr | hr <;>
    simp only [he, hj, hr, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_add, Int.mul_sub] <;> omega

end PaperMod11
