import P196.BulkCarryArithmetic.LinearCharges.Classification

/-! Literal cyclic column formulas and formal independence of the two
carry streams. The two multiplier laws are proved for arbitrary rows. -/

namespace PaperBulkLinearCharges

open MovingCorridorFlux PaperAffineRuns

def bulk0 (b : Int) (m : Nat) (P a d : Nat → Int) (i : Nat) : Int :=
  2 * P i + a i + d i - b * (a (next m i) + d (prev m i))

def bulk1 (b : Int) (m : Nat) (P a d : Nat → Int) (i : Nat) : Int :=
  P i + P (prev m i) + a i + d (prev m i) -
    b * (a (next m i) + d (prev m (prev m i)))

def bulk (b : Int) (m : Nat) (g : Bool) (P a d : Nat → Int) : Nat → Int :=
  if g then bulk1 b m P a d else bulk0 b m P a d

def ascendingCoefficient (b : Int) (m : Nat) (q : Nat → Int) (i : Nat) : Int :=
  q i - b * q (prev m i)

def descendingCoefficient (b : Int) (m : Nat) (q : Nat → Int) (i : Nat) : Int :=
  q i - b * q (next m i)

theorem dot_add_right (m : Nat) (q a d : Nat → Int) :
    dot m q (fun i => a i + d i) = dot m q a + dot m q d := by
  simp only [dot, Int.mul_add, sum_add]

theorem dot_sub_right (m : Nat) (q a d : Nat → Int) :
    dot m q (fun i => a i - d i) = dot m q a - dot m q d := by
  simp only [dot, Int.mul_sub, sum_sub]

theorem dot_smul_right (m : Nat) (q a : Nat → Int) (b : Int) :
    dot m q (fun i => b * a i) = b * dot m q a := by
  unfold dot
  rw [← sum_mul_left]
  apply sum_congr
  intro i _
  dsimp only
  ac_rfl

theorem dot_sub_left (m : Nat) (q r a : Nat → Int) :
    dot m (fun i => q i - r i) a = dot m q a - dot m r a := by
  simp only [dot, Int.sub_mul, sum_sub]

theorem dot_smul_left (m : Nat) (q a : Nat → Int) (b : Int) :
    dot m (fun i => b * q i) a = b * dot m q a := by
  simp only [dot, Int.mul_assoc, sum_mul_left]

theorem dot_zero_right (m : Nat) (q : Nat → Int) : dot m q (fun _ => 0) = 0 := by
  simp only [dot, Int.mul_zero, sum_const, Int.mul_zero]

theorem weighted_bulk0 (b : Int) (m : Nat) (hm : 0 < m) (q P a d : Nat → Int) :
    dot m q (bulk0 b m P a d) = 2 * dot m q P +
      dot m (ascendingCoefficient b m q) a + dot m (descendingCoefficient b m q) d := by
  unfold bulk0 ascendingCoefficient descendingCoefficient
  rw [dot_sub_right, dot_add_right, dot_add_right, dot_smul_right,
    dot_smul_right, dot_add_right, dot_next m hm, dot_prev m hm,
    dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left]
  rw [Int.mul_add]
  omega

theorem weighted_bulk1 (b : Int) (m : Nat) (hm : 0 < m) (q P a d : Nat → Int) :
    dot m q (bulk1 b m P a d) = dot m q P + dot m (fun i => q (next m i)) P +
      dot m (ascendingCoefficient b m q) a +
      dot m (fun i => descendingCoefficient b m q (next m i)) d := by
  have hdd : dot m q (fun i => d (prev m (prev m i))) =
      dot m (fun i => q (next m (next m i))) d := by
    calc
      _ = dot m (fun i => q (next m i)) (fun i => d (prev m i)) :=
        dot_prev m hm q (fun i => d (prev m i))
      _ = _ := dot_prev m hm (fun i => q (next m i)) d
  unfold bulk1 ascendingCoefficient descendingCoefficient
  rw [dot_sub_right, dot_add_right, dot_add_right, dot_add_right,
    dot_smul_right, dot_add_right, dot_next m hm,
    dot_prev m hm q P, dot_prev m hm q d, hdd,
    dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left]
  rw [Int.mul_add]
  omega

theorem dot_congr_left (M : Int) (m : Nat) (q r P : Nat → Int)
    (h : ∀ i, i < m → Cong M (q i) (r i)) : Cong M (dot m q P) (dot m r P) :=
  Cong.sum m _ _ (fun i hi => (h i hi).mul_right (P i))

theorem dot_divisible (M : Int) (m : Nat) (q a : Nat → Int)
    (h : ∀ i, i < m → M ∣ q i) : Cong M (dot m q a) 0 := by
  have hh := dot_congr_left M m q (fun _ => 0) a
    (fun i hi => (cong_zero_iff M (q i)).mpr (h i hi))
  simpa only [dot, Int.zero_mul, sum_const, Int.mul_zero] using hh

theorem ascending_vanishes {b M : Int} {m : Nat} {q : Nat → Int}
    (hq : Cancellation b M m q) (a : Nat → Int) :
    Cong M (dot m (ascendingCoefficient b m q) a) 0 :=
  dot_divisible M m _ a (fun i hi => (hq i hi).1)

theorem descending_vanishes {b M : Int} {m : Nat} {q : Nat → Int}
    (hq : Cancellation b M m q) (d : Nat → Int) :
    Cong M (dot m (descendingCoefficient b m q) d) 0 :=
  dot_divisible M m _ d (fun i hi => (hq i hi).2)

theorem overflow_descending_vanishes {b M : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (hq : Cancellation b M m q) (d : Nat → Int) :
    Cong M (dot m (fun i => descendingCoefficient b m q (next m i)) d) 0 :=
  dot_divisible M m _ d (fun i _ => (hq (next m i) (next_lt m i hm)).2)

theorem multiplier_zero {b M : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (hq : Cancellation b M m q) (P a d : Nat → Int) :
    Cong M (dot m q (bulk0 b m P a d)) (2 * dot m q P) := by
  rw [weighted_bulk0 b m hm]
  have hh := ((Cong.refl M (2 * dot m q P)).add (ascending_vanishes hq a)).add
    (descending_vanishes hq d)
  simpa only [Int.add_zero] using hh

theorem multiplier_one {b M : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (hq : Cancellation b M m q) (P a d : Nat → Int) :
    Cong M (dot m q (bulk1 b m P a d)) ((b + 1) * dot m q P) := by
  rw [weighted_bulk1 b m hm]
  have hshift := dot_congr_left M m (fun i => q (next m i)) (fun i => b * q i) P
    (forward_weights hm hq)
  rw [dot_smul_left] at hshift
  have hh := (((Cong.refl M (dot m q P)).add hshift).add (ascending_vanishes hq a)).add
    (overflow_descending_vanishes hm hq d)
  have he : dot m q P + b * dot m q P + 0 + 0 = (b + 1) * dot m q P := by
    simp only [Int.add_mul, Int.one_mul]
    omega
  rwa [he] at hh

def FormallyCarryFree (b M : Int) (m : Nat) (q : Nat → Int) : Prop :=
  ∀ (g : Bool) (P a d : Nat → Int),
    Cong M (dot m q (bulk b m g P a d))
      (dot m q (bulk b m g P (fun _ => 0) (fun _ => 0)))

def unit (j i : Nat) : Int := if i = j then 1 else 0

theorem dot_unit (m j : Nat) (hj : j < m) (q : Nat → Int) : dot m q (unit j) = q j := by
  unfold dot unit
  rw [sum_congr _ (fun i => if i = j then q j else 0) m
    (by intro i _; split <;> simp_all), sum_single, if_pos hj]

theorem formally_free_iff (b M : Int) (m : Nat) (q : Nat → Int) (hm : 0 < m) :
    FormallyCarryFree b M m q ↔ Cancellation b M m q := by
  constructor
  · intro h i hi
    have ha := h false (fun _ => 0) (unit i) (fun _ => 0)
    have hd := h false (fun _ => 0) (fun _ => 0) (unit i)
    simp only [bulk, Bool.false_eq_true, if_false, weighted_bulk0 b m hm,
      dot_zero_right, dot_unit m i hi, Int.mul_zero, Int.zero_add, Int.add_zero] at ha hd
    exact ⟨by simpa only [Cong, ascendingCoefficient, Int.sub_zero] using ha,
      by simpa only [Cong, descendingCoefficient, Int.sub_zero] using hd⟩
  · intro h g P a d
    cases g with
    | false =>
      exact (multiplier_zero hm h P a d).trans
        (multiplier_zero hm h P (fun _ => 0) (fun _ => 0)).symm
    | true =>
      exact (multiplier_one hm h P a d).trans
        (multiplier_one hm h P (fun _ => 0) (fun _ => 0)).symm

theorem formal_classification (b M : Int) (m : Nat) (q : Nat → Int) (hm : 0 < m) :
    FormallyCarryFree b M m q ↔ ∃ z, Geometric b M m q z := by
  rw [formally_free_iff b M m q hm, cancellation_iff_exists_seed b M m q hm]

#print axioms weighted_bulk0
#print axioms weighted_bulk1
#print axioms multiplier_zero
#print axioms multiplier_one
#print axioms formally_free_iff
#print axioms formal_classification

end PaperBulkLinearCharges
