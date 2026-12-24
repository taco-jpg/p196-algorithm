import P196.Periodic.AffineReturns.AffineRuns.Permutation

/-! Finite-coordinate combinatorics for the conserved-matrix graph. -/

namespace PaperAffineDynamics

def iter {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (iter f x n)

theorem iter_add {α : Type} (f : α → α) (x : α) (a b : Nat) :
    iter f x (a+b) = iter f (iter f x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [iter, ih]

theorem iter_commute {α : Type} (f : α → α) (x : α) (n : Nat) :
    iter f (f x) n = f (iter f x n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih]

theorem iter_period_mul {α : Type} (f : α → α) (x : α) (p k : Nat)
    (hp : iter f x p = x) : iter f x (p*k) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, iter_add, ih, hp]

private theorem no_bounded_injection (r : Nat) (f : Nat → Nat)
    (hb : ∀ i, i ≤ r → f i < r)
    (hi : ∀ i j, i ≤ r → j ≤ r → f i = f j → i = j) : False := by
  induction r generalizing f with
  | zero => have h := hb 0 (by omega); omega
  | succ r ih =>
    let a := f 0
    let g : Nat → Nat := fun i => if f (i+1) < a then f (i+1) else f (i+1)-1
    have hne (i : Nat) (h : i ≤ r) : f (i+1) ≠ a := by
      intro he
      have hh := hi (i+1) 0 (by omega) (by omega) he
      omega
    apply ih g
    · intro i h
      have hfa := hb 0 (by omega)
      have hf := hb (i+1) (by omega)
      have hneq := hne i h
      dsimp [g,a] at *
      split <;> omega
    · intro i j hi' hj' he
      have hn1 := hne i hi'
      have hn2 := hne j hj'
      have hf : f (i+1) = f (j+1) := by
        dsimp [g] at he
        split at he <;> split at he <;> omega
      have hh := hi (i+1) (j+1) (by omega) (by omega) hf
      omega

/-- Any list of r+1 vertices in Fin r repeats, with the indices ordered. -/
theorem finite_repeat (r : Nat) (x : Nat → Fin r) :
    ∃ a b, a < b ∧ b ≤ r ∧ x a = x b := by
  apply Classical.byContradiction
  intro hn
  apply no_bounded_injection r (fun i => (x i).val) (fun i _ => (x i).isLt)
  intro i j hi hj he
  have hx : x i = x j := Fin.ext he
  by_cases hij : i = j
  · exact hij
  · by_cases hlt : i < j
    · exact False.elim (hn ⟨i,j,hlt,hj,hx⟩)
    · exact False.elim (hn ⟨j,i,by omega,hi,hx.symm⟩)

def prefixProduct (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prefixProduct f n * f n

theorem product_positive (f : Nat → Nat) (r : Nat)
    (h : ∀ i, i < r → 0 < f i) : 0 < prefixProduct f r := by
  induction r with
  | zero => change 0 < (1 : Nat); decide
  | succ r ih => exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h r (by omega))

theorem term_dvd_product (f : Nat → Nat) (r i : Nat) (hi : i < r) :
    f i ∣ prefixProduct f r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : i = r
    · subst i
      exact ⟨prefixProduct f r, Nat.mul_comm _ _⟩
    · obtain ⟨k,hk⟩ := ih (by omega)
      refine ⟨k*f r,?_⟩
      simp only [prefixProduct,hk,Nat.mul_assoc]

end PaperAffineDynamics
