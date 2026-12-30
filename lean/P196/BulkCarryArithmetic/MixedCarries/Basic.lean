import P196.BulkCarryArithmetic.FixedPoints.Main

/-!
# Exact cyclic bulk steps and spatially uniform carries

The ordinary aligned/one-place-shifted digit formulas are those already
used in PaperBulkFixedPoints. A cyclic step includes the actual schoolbook
carry equations and periodic carry streams; it does not assume its output
is an abstract linear map. This file derives that map whenever a phase
does not contain both a low and a high coefficient.
-/

namespace PaperMixedCarries

open PaperBulkFixedPoints

structure Step (g : Bool) (q v c h : Row) : Prop where
  coefficients : ∀ i, q i ≤ 18
  lowBit : ∀ i, c i ≤ 1
  highBit : ∀ i, h i ≤ 1
  low : ∀ i, c (i + 1) = (q i + c i) / 10
  high : ∀ i, h i = (q i + h (i + 1)) / 10
  output : ∀ i, v i = lowerDigit 10 q c i +
    (if g then upperDigit 10 q h (i - 1) else upperDigit 10 q h i)

structure CyclicStep (p : Nat) (g : Bool) (q v c h : Row) : Prop
    extends Step g q v c h where
  period_pos : 0 < p
  coefficients_periodic : ∀ i, q (i + (p : Int)) = q i
  low_periodic : ∀ i, c (i + (p : Int)) = c i
  high_periodic : ∀ i, h (i + (p : Int)) = h i

def Mixed (q : Row) : Prop := ∃ i j, q i < 9 ∧ 9 < q j

def UniformCarries (c h : Row) : Prop :=
  (∀ i, c i = c 0) ∧ (∀ i, h i = h 0)

theorem not_mixed_iff (q : Row) :
    ¬ Mixed q ↔ (∀ i, q i ≤ 9) ∨ (∀ i, 9 ≤ q i) := by
  classical
  constructor
  · intro hn
    by_cases hl : ∃ i, q i < 9
    · obtain ⟨i,hi⟩ := hl
      left
      intro j
      by_cases hj : q j ≤ 9
      · exact hj
      · exact False.elim (hn ⟨i,j,hi,by omega⟩)
    · right
      intro i
      by_cases hi : 9 ≤ q i
      · exact hi
      · exact False.elim (hl ⟨i,by omega⟩)
  · rintro (hl | hh) ⟨i,j,hi,hj⟩
    · have := hl j; omega
    · have := hh i; omega

theorem constant_of_next (f : Int → Nat) (hf : ∀ i, f (i + 1) = f i) :
    ∀ i, f i = f 0 := by
  intro i
  cases i with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih => exact (hf (Int.ofNat n)).trans ih
  | negSucc n =>
    induction n with
    | zero => exact (hf (-1)).symm
    | succ n ih =>
      have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      have h := hf (Int.negSucc (n + 1))
      rw [he] at h
      exact h.symm.trans ih

theorem periodic_nonincreasing_constant (p : Nat) (hp : 0 < p)
    (f : Int → Nat) (hperiod : ∀ i, f (i + (p : Int)) = f i)
    (hle : ∀ i, f (i + 1) ≤ f i) : ∀ i, f i = f 0 := by
  have advance (i : Int) (n : Nat) : f (i + (n : Int)) ≤ f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hle (i + (n : Int))
      have he : i + ((n + 1 : Nat) : Int) = i + (n : Int) + 1 := by omega
      rw [he]
      exact Nat.le_trans h ih
  apply constant_of_next
  intro i
  have hback := advance (i + 1) (p - 1)
  have he : i + 1 + ((p - 1 : Nat) : Int) = i + (p : Int) := by omega
  rw [he,hperiod i] at hback
  exact Nat.le_antisymm (hle i) hback

theorem periodic_nondecreasing_constant (p : Nat) (hp : 0 < p)
    (f : Int → Nat) (hperiod : ∀ i, f (i + (p : Int)) = f i)
    (hle : ∀ i, f i ≤ f (i + 1)) : ∀ i, f i = f 0 := by
  have advance (i : Int) (n : Nat) : f i ≤ f (i + (n : Int)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hle (i + (n : Int))
      have he : i + ((n + 1 : Nat) : Int) = i + (n : Int) + 1 := by omega
      rw [he]
      exact Nat.le_trans ih h
  apply constant_of_next
  intro i
  have hback := advance (i + 1) (p - 1)
  have he : i + 1 + ((p - 1 : Nat) : Int) = i + (p : Int) := by omega
  rw [he,hperiod i] at hback
  exact Nat.le_antisymm hback (hle i)

/-- Absence of low/high mixing forces both actual cyclic carry streams
to be spatially constant, including the all-nine exceptional word. -/
theorem CyclicStep.uniform_of_not_mixed {p : Nat} {g : Bool} {q v c h : Row}
    (s : CyclicStep p g q v c h) (hn : ¬ Mixed q) : UniformCarries c h := by
  rcases (not_mixed_iff q).mp hn with hlo | hhi
  · constructor
    · apply periodic_nonincreasing_constant p s.period_pos c s.low_periodic
      intro i
      have hq := hlo i
      have hc := s.lowBit i
      have hc' := s.lowBit (i + 1)
      have he := s.low i
      omega
    · apply periodic_nondecreasing_constant p s.period_pos h s.high_periodic
      intro i
      have hq := hlo i
      have hc := s.highBit i
      have hc' := s.highBit (i + 1)
      have he := s.high i
      omega
  · constructor
    · apply periodic_nondecreasing_constant p s.period_pos c s.low_periodic
      intro i
      have hq := hhi i
      have hc := s.lowBit i
      have hc' := s.lowBit (i + 1)
      have he := s.low i
      omega
    · apply periodic_nonincreasing_constant p s.period_pos h s.high_periodic
      intro i
      have hq := hhi i
      have hc := s.highBit i
      have hc' := s.highBit (i + 1)
      have he := s.high i
      omega

private theorem normalized_constant_digit (q c : Nat)
    (he : c = (q + c) / 10) :
    (((q + c) % 10 : Nat) : Int) = (q : Int) - 9 * (c : Int) := by
  have hm := Nat.mod_add_div (q + c) 10
  rw [← he] at hm
  omega

/-- Exact integer form of the two ordinary bulk maps under constant carries. -/
theorem Step.uniform_output {g : Bool} {q v c h : Row}
    (s : Step g q v c h) (hu : UniformCarries c h) (i : Int) :
    (v i : Int) = if g then (q i : Int) + (q (i - 1) : Int) -
      9 * ((c 0 : Int) + (h 0 : Int))
      else 2 * (q i : Int) - 9 * ((c 0 : Int) + (h 0 : Int)) := by
  have hl (j : Int) : ((lowerDigit 10 q c j : Nat) : Int) =
      (q j : Int) - 9 * (c 0 : Int) := by
    have he : c 0 = (q j + c 0) / 10 := by
      simpa only [hu.1 j,hu.1 (j + 1)] using s.low j
    simpa only [lowerDigit,hu.1 j] using normalized_constant_digit (q j) (c 0) he
  have hh (j : Int) : ((upperDigit 10 q h j : Nat) : Int) =
      (q j : Int) - 9 * (h 0 : Int) := by
    have he : h 0 = (q j + h 0) / 10 := by
      simpa only [hu.2 j,hu.2 (j + 1)] using s.high j
    simpa only [upperDigit,hu.2 (j + 1)] using normalized_constant_digit (q j) (h 0) he
  have he := s.output i
  have hl0 := hl i
  have hh0 := hh i
  have hh1 := hh (i - 1)
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at he ⊢ <;> omega

theorem Step.output_bounded {g : Bool} {q v c h : Row}
    (s : Step g q v c h) (i : Int) : v i ≤ 18 := by
  have hl : lowerDigit 10 q c i < 10 := Nat.mod_lt _ (by decide)
  have hh0 : upperDigit 10 q h i < 10 := Nat.mod_lt _ (by decide)
  have hh1 : upperDigit 10 q h (i - 1) < 10 := Nat.mod_lt _ (by decide)
  have he := s.output i
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega

end PaperMixedCarries
