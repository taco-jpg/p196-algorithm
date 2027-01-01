import P196.OriginalArithmeticGuard.FinitePredecessorCoverage

noncomputable section
universe u
namespace P196.OriginalArithmeticGuard.FinitePredecessorCoverage.ImportedTypeAudit

example {α : Type u} (F : α → α) :
    Nat → α → α :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate F

example {α : Type u} (F : α → α) (a b : Nat) (x : α) :
    iterate F (a + b) x = iterate F b (iterate F a x) :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_add F a b x

example {α : Type u} (F : α → α)
    (hF : ∀ x y, F x = F y → x = y) (k : Nat) (x y : α)
    (he : iterate F k x = iterate F k y) :
    x = y :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_injective F hF k x y he

example {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ i j, f i = f j → i = j) (i : Fin n) :
    ∃ p, 0 < p ∧ p ≤ n ∧ iterate f p i = i :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.bounded_finite_return f hf i

example {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∃ forward back : Fin n → Fin n,
      (∀ i, F (points i) = points (forward i)) ∧
      (∀ j, F (points (back j)) = points j) ∧
      (∀ i, back (forward i) = i) ∧
      (∀ j, forward (back j) = j) :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.predecessor_coverage_permutation points F hpoints hcover

example {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∀ i, ∃ j, F (points i) = points j :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.outgoing_closed points F hpoints hcover

example {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∀ i j, F (points i) = F (points j) → i = j :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.restriction_injective points F hpoints hcover

example {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α) (forward : Fin n → Fin n)
    (hstep : ∀ i, F (points i) = points (forward i))
    (k : Nat) (i : Fin n) :
    iterate F k (points i) = points (iterate forward k i) :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_points points F forward hstep k i

example {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    ∀ i, ∃ p, 0 < p ∧ p ≤ n ∧ iterate F p (points i) = points i :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.bounded_period points F hpoints hcover

example {α : Type u} {n : Nat}
    (points : Fin n → α) (F : α → α)
    (hpoints : ∀ i j, points i = points j → i = j)
    (hcover : ∀ j, ∃ i, F (points i) = points j) :
    (∀ i, ∃ j, F (points i) = points j) ∧
    (∀ i j, F (points i) = F (points j) → i = j) ∧
    (∀ i, ∃ p, 0 < p ∧ p ≤ n ∧ iterate F p (points i) = points i) :=
  P196.OriginalArithmeticGuard.FinitePredecessorCoverage.finite_predecessor_coverage points F hpoints hcover

end P196.OriginalArithmeticGuard.FinitePredecessorCoverage.ImportedTypeAudit
end

#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_add
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_injective
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.bounded_finite_return
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.predecessor_coverage_permutation
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.outgoing_closed
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.restriction_injective
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate_points
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.bounded_period
#print axioms P196.OriginalArithmeticGuard.FinitePredecessorCoverage.finite_predecessor_coverage
