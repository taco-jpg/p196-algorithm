import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-!
Finite predecessor coverage on an injectively indexed family.
The hypotheses concern an exact finite family and one deterministic map.
No assertion about an original orbit, profile rank, or a missing physical
predecessor map is supplied by this module.
-/

namespace P196.OriginalArithmeticGuard.FinitePredecessorCoverage

universe u

/-- Iteration of the given deterministic map, with the number of steps explicit. -/
def iterate {α : Type u} (F : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => F (iterate F k x)

theorem iterate_add {α : Type u} (F : α → α) (a b : Nat) (x : α) :
    iterate F (a + b) x = iterate F b (iterate F a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change F (iterate F (a + b) x) = F (iterate F b (iterate F a x))
      exact congrArg F ih

theorem iterate_injective {α : Type u} (F : α → α)
    (hF : ∀ x y, F x = F y → x = y) (k : Nat) (x y : α)
    (he : iterate F k x = iterate F k y) : x = y := by
  induction k with
  | zero => exact he
  | succ k ih =>
      apply ih
      exact hF _ _ he

/-- The existing qualified finite injection bound gives a return within n steps.
Only its corollary for the first n+1 iterates is used here. -/
theorem bounded_finite_return {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ i j, f i = f j → i = j) (i : Fin n) :
    ∃ p, 0 < p ∧ p ≤ n ∧ iterate f p i = i := by
  classical
  have hrepeat :
      ∃ a b : Fin (n + 1), a.val < b.val ∧
        iterate f a.val i = iterate f b.val i := by
    apply Classical.byContradiction
    intro h
    have hinj : ∀ a b : Fin (n + 1),
        iterate f a.val i = iterate f b.val i → a = b := by
      intro a b he
      by_cases hab : a.val < b.val
      · exact False.elim (h ⟨a, b, hab, he⟩)
      · by_cases hba : b.val < a.val
        · exact False.elim (h ⟨b, a, hba, he.symm⟩)
        · apply Fin.ext
          omega
    have hbound :=
      Agent104.DFASafety.FinitePrefixCertificate.fin_injective_le
        (n + 1) n (fun j : Fin (n + 1) => iterate f j.val i) hinj
    omega
  obtain ⟨a, b, hab, he⟩ := hrepeat
  have hbn : b.val ≤ n := by
    have hb := b.isLt
    omega
  have hsum : (b.val - a.val) + a.val = b.val := by omega
  have hcancel :
      iterate f a.val (iterate f (b.val - a.val) i) =
        iterate f a.val i := by
    rw [← iterate_add f (b.val - a.val) a.val i, hsum]
    exact he.symm
  exact ⟨b.val - a.val, by omega, by omega,
    iterate_injective f hf a.val _ _ hcancel⟩

/-- Predecessor coverage alone supplies mutually inverse forward and backward
indices. In particular, outgoing closure is a conclusion, not a hypothesis. -/
theorem predecessor_coverage_permutation {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∃ forward back : Fin n → Fin n,
      (∀ i, F (points i) = points (forward i)) ∧
      (∀ j, F (points (back j)) = points j) ∧
      (∀ i, back (forward i) = i) ∧
      (∀ j, forward (back j) = j) := by
  classical
  let back : Fin n → Fin n := fun j => Classical.choose (hcover j)
  have hback (j : Fin n) : F (points (back j)) = points j :=
    Classical.choose_spec (hcover j)
  have hb : ∀ i j, back i = back j → i = j := by
    intro i j he
    apply hpoints
    calc
      points i = F (points (back i)) := (hback i).symm
      _ = F (points (back j)) := congrArg (fun t => F (points t)) he
      _ = points j := hback j
  have honto (i : Fin n) : ∃ j, back j = i := by
    obtain ⟨p, hp, hpn, hreturn⟩ := bounded_finite_return back hb i
    refine ⟨iterate back (p - 1) i, ?_⟩
    have hsucc : p - 1 + 1 = p := by omega
    change iterate back (p - 1 + 1) i = i
    rw [hsucc]
    exact hreturn
  let forward : Fin n → Fin n := fun i => Classical.choose (honto i)
  have hleft (i : Fin n) : back (forward i) = i :=
    Classical.choose_spec (honto i)
  have hright (j : Fin n) : forward (back j) = j :=
    hb _ _ (hleft (back j))
  refine ⟨forward, back, ?_, hback, hleft, hright⟩
  intro i
  calc
    F (points i) = F (points (back (forward i))) :=
      congrArg (fun t => F (points t)) (hleft i).symm
    _ = points (forward i) := hback (forward i)

theorem outgoing_closed {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∀ i, ∃ j, F (points i) = points j := by
  obtain ⟨forward, back, hstep, hback, hleft, hright⟩ :=
    predecessor_coverage_permutation points F hpoints hcover
  intro i
  exact ⟨forward i, hstep i⟩

theorem restriction_injective {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∀ i j, F (points i) = F (points j) → i = j := by
  obtain ⟨forward, back, hstep, hback, hleft, hright⟩ :=
    predecessor_coverage_permutation points F hpoints hcover
  intro i j he
  have hforward : forward i = forward j :=
    hpoints _ _ ((hstep i).symm.trans (he.trans (hstep j)))
  exact (hleft i).symm.trans ((congrArg back hforward).trans (hleft j))

/-- Literal transport of every iterate along the indexed restriction. -/
theorem iterate_points {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α) (forward : Fin n → Fin n)
    (hstep : ∀ i, F (points i) = points (forward i))
    (k : Nat) (i : Fin n) :
    iterate F k (points i) = points (iterate forward k i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change F (iterate F k (points i)) =
        points (forward (iterate forward k i))
      rw [ih]
      exact hstep _

theorem bounded_period {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∀ i, ∃ p, 0 < p ∧ p ≤ n ∧ iterate F p (points i) = points i := by
  obtain ⟨forward, back, hstep, hback, hleft, hright⟩ :=
    predecessor_coverage_permutation points F hpoints hcover
  have hf : ∀ i j, forward i = forward j → i = j := by
    intro i j he
    exact (hleft i).symm.trans ((congrArg back he).trans (hleft j))
  intro i
  obtain ⟨p, hp, hpn, hreturn⟩ := bounded_finite_return forward hf i
  refine ⟨p, hp, hpn, ?_⟩
  calc
    iterate F p (points i) = points (iterate forward p i) :=
      iterate_points points F forward hstep p i
    _ = points i := congrArg points hreturn

/-- The complete abstract conclusion, including the positive n-bounded period.
For n=0 every point-indexed conclusion is vacuous. -/
theorem finite_predecessor_coverage {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    (∀ i, ∃ j, F (points i) = points j) ∧
    (∀ i j, F (points i) = F (points j) → i = j) ∧
    (∀ i, ∃ p, 0 < p ∧ p ≤ n ∧ iterate F p (points i) = points i) := by
  exact ⟨outgoing_closed points F hpoints hcover,
    restriction_injective points F hpoints hcover,
    bounded_period points F hpoints hcover⟩

end P196.OriginalArithmeticGuard.FinitePredecessorCoverage

#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_add
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_injective
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.bounded_finite_return
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.predecessor_coverage_permutation
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.outgoing_closed
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.restriction_injective
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_points
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.bounded_period
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.finite_predecessor_coverage
