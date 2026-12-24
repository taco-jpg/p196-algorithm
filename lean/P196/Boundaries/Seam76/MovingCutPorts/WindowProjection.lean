import P196.Boundaries.Seam76.MovingCutPorts.N76MovingCutPorts

namespace N76MovingCutPorts

/-- Standalone decimal normalization, least-significant coefficient first.
The last component is the actual carry out, not an independent variable. -/
def norm : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | a :: A, c =>
      let r := norm A (carry a c)
      (digit a c :: r.1, r.2)

theorem norm_append (A B : List Nat) (c : Nat) :
    norm (A ++ B) c = ((norm A c).1 ++ (norm B (norm A c).2).1,
      (norm B (norm A c).2).2) := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => simp [norm, ih]

theorem norm_length (A : List Nat) (c : Nat) : (norm A c).1.length = A.length := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => simp [norm, ih]

theorem norm_exit_bound (A : List Nat) (c : Nat)
    (hA : ∀ x ∈ A, x ≤ 18) (hc : c ≤ 1) : (norm A c).2 ≤ 1 := by
  induction A generalizing c with
  | nil => exact hc
  | cons a A ih =>
      have ha := hA a (by simp)
      exact ih (carry a c) (fun x hx => hA x (by simp [hx])) (by unfold carry; omega)

def LeftCut.highPrefix (f : LeftCut) (e : Nat) : List Nat :=
  if f.shifted then [if e = 0 then f.fixed0 else f.fixed1] else []

def LeftCut.exitOK (f : LeftCut) (e : Nat) : Bool :=
  if e = 0 then f.accept0 else f.accept1

/-- Any bounded nonempty seam satisfying the projected first-column and
prefix guards at a moving cut has an exact listed head and high port.
The inward high port is computed from the *entire reversed remainder*.
The suffix lists may be arbitrary since the left projection never reads them. -/
theorem left_window_projection (i : Fin 10) (a : Nat) (A : List Nat)
    (hiIn : Nat) (L R : List Nat) (ha : a ≤ 18) (hA : ∀ x ∈ A, x ≤ 18)
    (hhi : hiIn ≤ 1)
    (hp : (leftCuts i).exitOK (norm (a :: A).reverse hiIn).2 = true)
    (hw : (List.zipWith (·+·)
      ((norm (a :: A) (leftCuts i).inlet).1 ++ L)
      ((leftCuts i).highPrefix (norm (a :: A).reverse hiIn).2 ++
        (norm (a :: A).reverse hiIn).1.reverse ++ R)).take 1 = [(leftCuts i).target]) :
    (a,(norm A.reverse hiIn).2,(norm (a :: A).reverse hiIn).2) ∈ (leftCuts i).allowed := by
  let h := (norm A.reverse hiIn).2
  have hh : h ≤ 1 := norm_exit_bound _ _ (fun x hx => hA x (List.mem_reverse.mp hx)) hhi
  have hnorm : norm (a :: A).reverse hiIn =
      ((norm A.reverse hiIn).1 ++ [digit a h], carry a h) := by
    rw [List.reverse_cons, norm_append]
    simp [norm, h]
  rw [hnorm] at hp hw ⊢
  have hval : (leftCuts i).firstOK a h = true := by
    unfold LeftCut.firstOK
    simp only [Prod.snd] at hp hw
    unfold LeftCut.exitOK at hp
    simp only [Bool.and_eq_true]
    constructor
    · simpa [beq_iff_eq] using hp
    · have hw' : digit a (leftCuts i).inlet +
          (if (leftCuts i).shifted then if carry a h = 0 then (leftCuts i).fixed0 else (leftCuts i).fixed1
            else digit a h) = (leftCuts i).target := by
        simp only [norm, List.cons_append, List.reverse_append,
          LeftCut.highPrefix] at hw
        cases hs : (leftCuts i).shifted <;> simp [hs] at hw ⊢ <;> exact hw
      simpa [beq_iff_eq] using hw'
  exact (left_cut_exact i ⟨a, by omega⟩ ⟨h, by omega⟩).mp hval

#print axioms norm_append
#print axioms norm_length
#print axioms norm_exit_bound
#print axioms left_window_projection
end N76MovingCutPorts
