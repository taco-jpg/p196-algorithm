import P196.Core.ReverseAdd

/-! UNCHECKED Lean 4.19 source. Intended kernel replay from lean/ with
LEAN_PATH including the repository's compiled modules. No existence theorem.
Signed raw tape uniqueness, exact pulse evaluations, local signed carry
transition, and charge ledger. The paper proof in README gives the full
center/parity and physical realization arguments. -/

namespace UnitPulseSignedPlateau
open SignedDigitUniqueness BaseReflection ReverseAdd

theorem eval_zeros (k : Nat) : eval 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, eval, ih]

theorem eval_pad (z : Nat) (core : List Int) :
    eval 10 (List.replicate z 0 ++ core ++ List.replicate z 0) =
      (10 : Int)^z * eval 10 core := by
  simp only [eval_append, eval_zeros, List.length_replicate,
    Int.mul_zero, Int.add_zero, Int.zero_add]

theorem eval_neg_nine_one (k : Nat) :
    eval 10 (List.replicate k (-9) ++ [1]) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, eval, ih]
    decide

theorem eval_nine_ten (k : Nat) :
    eval 10 (List.replicate k 9 ++ [10]) = 11 * (10 : Int)^k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, eval, ih, Int.pow_succ,
      Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

def lowTape (z k : Nat) : List Int :=
  List.replicate z 0 ++ (1 :: (List.replicate k (-9) ++ [1])) ++ List.replicate z 0

def highTape (z k : Nat) : List Int :=
  List.replicate z 0 ++ (10 :: (List.replicate k 9 ++ [10])) ++ List.replicate z 0

def adjacentHighTape (z : Nat) : List Int :=
  List.replicate z 0 ++ [11] ++ List.replicate z 0

theorem low_tape_value (z k : Nat) :
    eval 10 (lowTape z k) = 11 * (10 : Int)^z := by
  unfold lowTape
  rw [eval_pad]
  simp only [eval, eval_neg_nine_one]
  omega

theorem high_tape_value (z k : Nat) :
    eval 10 (highTape z k) = 11 * (10 : Int)^(z+k+1) := by
  unfold highTape
  rw [eval_pad]
  simp only [eval, eval_nine_ten, Int.pow_add, Int.pow_one,
    Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem adjacent_high_value (z : Nat) :
    eval 10 (adjacentHighTape z) = 11 * (10 : Int)^z := by
  unfold adjacentHighTape
  rw [eval_pad]
  simp [eval, Int.mul_comm]

/-- Geometric lower/upper bound for signed digits with absolute value <=90. -/
theorem eval_bound90 (xs : List Int)
    (hb : ∀ a ∈ xs, -90 ≤ a ∧ a ≤ 90) :
    -10 * ((10 : Int)^xs.length - 1) ≤ eval 10 xs ∧
      eval 10 xs ≤ 10 * ((10 : Int)^xs.length - 1) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := hb a (by simp)
    have ht := ih (by intro d hd; exact hb d (by simp [hd]))
    simp only [List.length_cons, Int.pow_succ, eval]
    omega

/-- A bounded symmetric zero tape is zero coefficientwise.
The recursion strips the two equal endpoints, not decimal carry digits. -/
theorem symmetric_zero90 (xs : List Int) (hs : xs.reverse = xs)
    (hb : ∀ a ∈ xs, -90 ≤ a ∧ a ≤ 90)
    (hz : eval 10 xs = 0) : AllZero xs := by
  cases xs with
  | nil => simp [AllZero]
  | cons a tail =>
    cases hr : tail.reverse with
    | nil =>
      have ht : tail = [] := by
        have h := congrArg List.reverse hr
        simpa using h
      subst tail
      have ha : a = 0 := by simpa [eval] using hz
      simp [AllZero, ha]
    | cons b mid =>
      have hwrap : b :: (mid ++ [a]) = a :: tail := by
        simpa only [List.reverse_cons, hr, List.cons_append] using hs
      have hab : b = a := (List.cons.inj hwrap).1
      have ht : tail = mid ++ [a] := (List.cons.inj hwrap).2.symm
      have hmid : mid.reverse = mid := by
        have h1 : (a :: (mid ++ [a])).reverse = a :: (mid ++ [a]) := by
          simpa only [ht] using hs
        have h2 : a :: (mid.reverse ++ [a]) = a :: (mid ++ [a]) := by
          simpa [List.reverse_cons, List.reverse_append] using h1
        exact List.append_cancel_right (List.cons.inj h2).2
      have hbm : ∀ d ∈ mid, -90 ≤ d ∧ d ≤ 90 := by
        intro d hd
        exact hb d (by simp [ht, hd])
      have hB := eval_bound90 mid hbm
      have hpos : 0 < (10 : Int)^mid.length := Int.pow_pos (by omega)
      have he : a + 10 * (eval 10 mid + (10 : Int)^mid.length * a) = 0 := by
        simpa only [ht, eval, eval_append, Int.mul_zero, Int.add_zero] using hz
      have ha0 : a = 0 := by
        by_contra hne
        have hh : a ≤ -10 ∨ 10 ≤ a := by omega
        rcases hh with hh | hh
        · have hm := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ (10 : Int)^mid.length by omega)
          omega
        · have hm := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ (10 : Int)^mid.length by omega)
          omega
      have hem : eval 10 mid = 0 := by
        simp only [ha0, Int.mul_zero, Int.add_zero, Int.zero_add] at he
        omega
      have hshort : mid.length < (a :: tail).length := by simp [ht]
      have hzmid := symmetric_zero90 mid hmid hbm hem
      intro d hd
      simp only [ht, List.mem_cons, List.mem_append, List.mem_singleton] at hd
      rcases hd with h | h | h
      · exact h.trans ha0
      · exact hzmid d h
      · exact h.trans ha0
termination_by xs.length
decreasing_by omega

theorem eval_zip_sub (xs ys : List Int) (h : xs.length = ys.length) :
    eval 10 (List.zipWith (· - ·) xs ys) = eval 10 xs - eval 10 ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst ys
    simp [eval]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have ht : xs.length = ys.length := by simpa using h
      simp only [List.zipWith_cons_cons, eval, ih ys ht, Int.mul_sub]
      omega

theorem zip_sub_bounds (lo hi : Int) (xs ys : List Int)
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (hy : ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi) :
    ∀ d ∈ List.zipWith (· - ·) xs ys, lo-hi ≤ d ∧ d ≤ hi-lo := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have hxt : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi := by
        intro x h; exact hx x (by simp [h])
      have hyt : ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi := by
        intro y h; exact hy y (by simp [h])
      intro d hd
      simp only [List.zipWith_cons_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · omega
      · exact ih ys hxt hyt d hd

theorem zip_zero_eq (xs ys : List Int) (hlen : xs.length = ys.length)
    (hz : AllZero (List.zipWith (· - ·) xs ys)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    exact hy.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      have he : a - b = 0 := hz (a-b) (by simp)
      have hab : a = b := by omega
      have hrest : AllZero (List.zipWith (· - ·) xs ys) := by
        intro d hd
        exact hz d (by simp [hd])
      rw [hab, ih ys ht hrest]

theorem symmetric_eval_injective18 (xs ys : List Int)
    (hlen : xs.length = ys.length)
    (hx : xs.reverse = xs) (hy : ys.reverse = ys)
    (bx : ∀ d ∈ xs, -18 ≤ d ∧ d ≤ 18)
    (by' : ∀ d ∈ ys, -18 ≤ d ∧ d ≤ 18)
    (he : eval 10 xs = eval 10 ys) : xs = ys := by
  apply zip_zero_eq xs ys hlen
  apply symmetric_zero90
  · rw [List.reverse_zipWith hlen, hx, hy]
  · intro d hd
    have h := zip_sub_bounds (-18) 18 xs ys bx by' d hd
    omega
  · rw [eval_zip_sub xs ys hlen, he, Int.sub_self]

/-- Direct connection to the original repository's reverse-add evaluation.
Any proposed symmetric signed plateau with the right integer value is forced. -/
theorem original_raw_difference_unique (C N r : List Int)
    (hlen : C.length = N.length)
    (hc : DigitBounds 10 C) (hn : DigitBounds 10 N)
    (hrlen : r.length = C.length)
    (hrsym : r.reverse = r)
    (hrbounds : ∀ d ∈ r, -18 ≤ d ∧ d ≤ 18)
    (hvalue : eval 10 r =
      (eval 10 C + reversedValue 10 C) -
      (eval 10 N + reversedValue 10 N)) :
    List.zipWith (· - ·) (pairs C) (pairs N) = r := by
  have hpair : (pairs C).length = (pairs N).length := by
    rw [pairs_length, pairs_length, hlen]
  apply symmetric_eval_injective18
  · simp [List.length_zipWith, pairs_length, hlen, hrlen]
  · rw [List.reverse_zipWith hpair, pairs_symmetric, pairs_symmetric]
  · intro d hd
    have h := zip_sub_bounds 0 18 (pairs C) (pairs N)
      (by intro x hx; have h := pairs_bounds 10 C hc x hx; omega)
      (by intro x hx; have h := pairs_bounds 10 N hn x hx; omega) d hd
    omega
  · exact hrbounds
  · rw [eval_zip_sub _ _ hpair, pairs_value, pairs_value, hvalue]

/-- In an odd true source width, both raw center coefficients are even. -/
theorem odd_center_obstruction (a b d : Int)
    (he : 2*a - 2*b = d) (hd : d = -9 ∨ d = 9 ∨ d = 11) : False := by
  omega

def pulse (p i : Int) : Int := if p ≤ i ∧ i ≤ p+1 then 1 else 0
def debt (lo hi i : Int) : Int := if lo+2 ≤ i ∧ i ≤ hi+1 then 1 else 0
def rawHigh (lo hi i : Int) : Int :=
  if i = lo+1 ∨ i = hi then 10 else if lo+2 ≤ i ∧ i < hi then 9 else 0
def rawLow (lo hi i : Int) : Int :=
  if i = lo ∨ i = hi+1 then 1 else if lo+1 ≤ i ∧ i ≤ hi then -9 else 0

theorem high_local_normalization (lo hi i : Int) (h : lo+2 ≤ hi) :
    rawHigh lo hi i + debt lo hi i - 10 * debt lo hi (i+1) = pulse hi i := by
  by_cases a : i = lo+1 ∨ i = hi <;>
  by_cases b : lo+2 ≤ i ∧ i < hi <;>
  by_cases c : lo+2 ≤ i ∧ i ≤ hi+1 <;>
  by_cases d : lo+2 ≤ i+1 ∧ i+1 ≤ hi+1 <;>
  by_cases e : hi ≤ i ∧ i ≤ hi+1 <;>
  simp [rawHigh, debt, pulse, a,b,c,d,e] <;> omega

theorem low_local_normalization (lo hi i : Int) (h : lo+2 ≤ hi) :
    rawLow lo hi i - debt lo hi i + 10 * debt lo hi (i+1) = pulse lo i := by
  by_cases a : i = lo ∨ i = hi+1 <;>
  by_cases b : lo+1 ≤ i ∧ i ≤ hi <;>
  by_cases c : lo+2 ≤ i ∧ i ≤ hi+1 <;>
  by_cases d : lo+2 ≤ i+1 ∧ i+1 ≤ hi+1 <;>
  by_cases e : lo ≤ i ∧ i ≤ lo+1 <;>
  simp [rawLow, debt, pulse, a,b,c,d,e] <;> omega

theorem unit_charge (D H p q : Int)
    (hsource : 2*D = 2+9*(p-q)) (hout : 2 = 2*D-9*H) : H=p-q := by
  omega

/-- Variable-time no-return after mass exceeds the allowed carry charge.
The recurrence is the exact digit-sum ledger, not an assumed calendar. -/
theorem bounded_charge_tail (D H : Nat → Int) (B : Int)
    (hstep : ∀ t, D (t+1) = 2*D t-9*H t)
    (hbound : ∀ t, H t ≤ B) (hinit : 9*B < D 0) :
    ∀ t, 9*B < D t := by
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    have h := hstep t
    have hb := hbound t
    omega

theorem four_clock_charge_barrier (D H : Nat → Int)
    (hstep : ∀ t, D (t+1) = 2*D t-9*H t)
    (hinit : D 0 = 2)
    (h0 : H 0 = 0) (h1 : H 1 = 0) (h2 : H 2 = 0) (h3 : H 3 = 0) :
    D 4 = 32 := by
  have a := hstep 0
  have b := hstep 1
  have c := hstep 2
  have d := hstep 3
  omega

#print axioms original_raw_difference_unique
#print axioms bounded_charge_tail
#print axioms high_local_normalization
#print axioms low_local_normalization

/-! Variable-height companion: the exceptional height-nine and height-eight
tapes, uniqueness against candidates with absolute coefficients <=72,
and true-center antisymmetric reembedding. -/

theorem zip_sub_mixed_bounds (xs ys : List Int)
    (hx : ∀ x ∈ xs, -18 ≤ x ∧ x ≤ 18)
    (hy : ∀ y ∈ ys, -72 ≤ y ∧ y ≤ 72) :
    ∀ d ∈ List.zipWith (· - ·) xs ys, -90 ≤ d ∧ d ≤ 90 := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have hxt : ∀ x ∈ xs, -18 ≤ x ∧ x ≤ 18 := by
        intro x h; exact hx x (by simp [h])
      have hyt : ∀ y ∈ ys, -72 ≤ y ∧ y ≤ 72 := by
        intro y h; exact hy y (by simp [h])
      intro d hd
      simp only [List.zipWith_cons_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · omega
      · exact ih ys hxt hyt d hd

theorem symmetric_eval_candidate72 (xs ys : List Int)
    (hlen : xs.length = ys.length)
    (hx : xs.reverse = xs) (hy : ys.reverse = ys)
    (bx : ∀ d ∈ xs, -18 ≤ d ∧ d ≤ 18)
    (by' : ∀ d ∈ ys, -72 ≤ d ∧ d ≤ 72)
    (he : eval 10 xs = eval 10 ys) : xs = ys := by
  apply zip_zero_eq xs ys hlen
  apply symmetric_zero90
  · rw [List.reverse_zipWith hlen, hx, hy]
  · exact zip_sub_mixed_bounds xs ys bx by'
  · rw [eval_zip_sub xs ys hlen, he, Int.sub_self]

theorem original_raw_difference_candidate72 (C N r : List Int)
    (hlen : C.length = N.length)
    (hc : DigitBounds 10 C) (hn : DigitBounds 10 N)
    (hrlen : r.length = C.length)
    (hrsym : r.reverse = r)
    (hrbounds : ∀ d ∈ r, -72 ≤ d ∧ d ≤ 72)
    (hvalue : eval 10 r =
      (eval 10 C + reversedValue 10 C) -
      (eval 10 N + reversedValue 10 N)) :
    List.zipWith (· - ·) (pairs C) (pairs N) = r := by
  have hpair : (pairs C).length = (pairs N).length := by
    rw [pairs_length, pairs_length, hlen]
  apply symmetric_eval_candidate72
  · simp [List.length_zipWith, pairs_length, hlen, hrlen]
  · rw [List.reverse_zipWith hpair, pairs_symmetric, pairs_symmetric]
  · intro d hd
    have h := zip_sub_bounds 0 18 (pairs C) (pairs N)
      (by intro x hx; have h := pairs_bounds 10 C hc x hx; omega)
      (by intro x hx; have h := pairs_bounds 10 N hn x hx; omega) d hd
    omega
  · exact hrbounds
  · rw [eval_zip_sub _ _ hpair, pairs_value, pairs_value, hvalue]

theorem eval_zero_prefix (k : Nat) (xs : List Int) :
    eval 10 (List.replicate k 0 ++ xs) = (10 : Int)^k * eval 10 xs := by
  rw [eval_append, eval_zeros, List.length_replicate, Int.zero_add]

theorem eval_neg_nines_tail (k : Nat) (xs : List Int) :
    eval 10 (List.replicate k (-9) ++ xs) =
      1 + (10 : Int)^k * (eval 10 xs - 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, eval, ih, Int.pow_succ,
      Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

def lowNineTape (z k : Nat) : List Int :=
  List.replicate z 0 ++
    (-1 :: 10 :: (List.replicate k 0 ++ [10,-1])) ++ List.replicate z 0

def highNineTape (z k : Nat) : List Int :=
  List.replicate z 0 ++
    (10 :: -1 :: (List.replicate k 0 ++ [-1,10])) ++ List.replicate z 0

def highEightTape (z k : Nat) : List Int :=
  List.replicate z 0 ++
    (10 :: -11 :: (List.replicate k (-9) ++ [-11,10])) ++ List.replicate z 0

theorem low_nine_value (z k : Nat) :
    eval 10 (lowNineTape z k) = 99 * (10 : Int)^z := by
  unfold lowNineTape
  rw [eval_pad]
  have h : eval 10 ([10,-1] : List Int) = 0 := by decide
  simp only [eval, eval_zero_prefix, h, Int.mul_zero, Int.add_zero]
  omega

theorem high_nine_value (z k : Nat) :
    eval 10 (highNineTape z k) = 99 * (10 : Int)^(z+k+2) := by
  unfold highNineTape
  rw [eval_pad]
  have h : eval 10 ([-1,10] : List Int) = 99 := by decide
  simp only [eval, eval_zero_prefix, h, Int.pow_add,
    Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem high_eight_value (z k : Nat) :
    eval 10 (highEightTape z k) = 88 * (10 : Int)^(z+k+2) := by
  unfold highEightTape
  rw [eval_pad]
  have h : eval 10 ([-11,10] : List Int) = 89 := by decide
  simp only [eval, eval_neg_nines_tail, h, Int.pow_add,
    Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem adjacent_height_values :
    eval 10 ([-1,20,-1] : List Int) = 99 ∧
    eval 10 ([10,-13,10] : List Int) = 880 ∧
    eval 10 ([10,-2,10] : List Int) = 990 ∧
    eval 10 ([10,-24,10] : List Int) = 770 := by
  decide

theorem negative18_no_positive_output (e f d : Int)
    (he : -1 ≤ e ∧ e ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1)
    (hd : 0 ≤ d) (h : d = -18 + e - 10*f) : False := by
  omega

theorem height8_exit_impossible (f : Int)
    (hf : -1 ≤ f ∧ f ≤ 1) (h : 8 = -11 - 1 - 10*f) : False := by
  omega

/-- Raw difference ten forces different outgoing carries, independent of
the actual common or differing incoming carry bits. -/
theorem raw10_forces_carry (QC QN ciC ciN coC coN dC dN : Int)
    (hq : QC-QN=10) (hC : 0 ≤ QC ∧ QC ≤ 18) (hN : 0 ≤ QN ∧ QN ≤ 18)
    (hiC : 0 ≤ ciC ∧ ciC ≤ 1) (hiN : 0 ≤ ciN ∧ ciN ≤ 1)
    (hoC : 0 ≤ coC ∧ coC ≤ 1) (hoN : 0 ≤ coN ∧ coN ≤ 1)
    (hdC : 0 ≤ dC ∧ dC ≤ 9) (hdN : 0 ≤ dN ∧ dN ≤ 9)
    (hcolC : QC+ciC=dC+10*coC) (hcolN : QN+ciN=dN+10*coN) :
    coC=1 ∧ coN=0 := by
  omega

theorem height9_exit_impossible (f : Int)
    (hf : f = 1) (h : 9 = 10 - 1 - 10*f) : False := by
  omega

/-- Local neutral and positive signed normalizations. The debt choices
are the actual carry differences specified in the paper constructor. -/
theorem height9_local_branches :
    (-1 : Int)+0-10*0 = -1 ∧
    (10 : Int)+0-10*1 = 0 ∧
    (0 : Int)+1-10*0 = 1 ∧
    (-1 : Int)+0-10*(-1) = 9 ∧
    (10 : Int)-1-10*1 = -1 := by
  decide

theorem centered_g_local :
    (9 : Int)+0-10*1 = -1 ∧
    (9 : Int)+1-10*1 = 0 ∧
    (0 : Int)+1-10*0 = 1 := by
  decide

def antiTriple (z : Nat) : List Int :=
  List.replicate z 0 ++ [-1,0,1] ++ List.replicate z 0

theorem anti_triple_value (z : Nat) :
    eval 10 (antiTriple z) = 99 * (10 : Int)^z := by
  unfold antiTriple
  rw [eval_pad]
  simp [eval, Int.mul_comm]

theorem anti_triple_reverse_value (z : Nat) :
    eval 10 (antiTriple z).reverse = -99 * (10 : Int)^z := by
  have hr : (antiTriple z).reverse =
      List.replicate z 0 ++ [1,0,-1] ++ List.replicate z 0 := by
    simp [antiTriple, List.reverse_append, List.append_assoc]
  rw [hr, eval_pad]
  simp [eval, Int.mul_comm]

/-- True-width digitwise antisymmetric triple implies exact same-next
integer coalescence under the repository's original reversal. -/
theorem anti_triple_same_next (C N : List Int) (z : Nat)
    (hlen : C.length = N.length)
    (hd : List.zipWith (· - ·) C N = antiTriple z) :
    eval 10 C + reversedValue 10 C =
      eval 10 N + reversedValue 10 N := by
  have h1 := eval_zip_sub C N hlen
  rw [hd, anti_triple_value] at h1
  have hlenr : C.reverse.length = N.reverse.length := by simpa using hlen
  have hdr : List.zipWith (· - ·) C.reverse N.reverse = (antiTriple z).reverse := by
    rw [← List.reverse_zipWith hlen, hd]
  have h2 := eval_zip_sub C.reverse N.reverse hlenr
  rw [hdr, anti_triple_reverse_value] at h2
  unfold reversedValue
  omega

#print axioms original_raw_difference_candidate72
#print axioms low_nine_value
#print axioms high_nine_value
#print axioms high_eight_value
#print axioms anti_triple_same_next

end UnitPulseSignedPlateau
