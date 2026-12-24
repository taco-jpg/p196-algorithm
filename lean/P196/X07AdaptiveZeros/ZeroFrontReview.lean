import P196.Foundations.LychrelDigitSums

/-!
Independent regression for the span-at-least-two hypothesis in zero-front
transport. The singleton zero of the actual decimal number 19010 has two
incoming carries equal to one. Its next central pair coefficient is two,
so the proposed exterior value one cannot be extended to singleton runs.
-/

namespace X07AdaptiveZeros.ZeroFrontReview

def singletonDigits (i : Nat) : Nat :=
  ([0, 1, 0, 9, 1][i]?).getD 0

def singletonProfile : Nat → Nat :=
  DecimalDigits.columnSum singletonDigits 5

theorem singleton_canonical :
    DecimalDigits.Canonical 19010 singletonDigits 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem singleton_actual_step : Lychrel196.step 19010 = 20101 := by
  decide

theorem singleton_front_counterexample :
    singletonProfile 2 = 0 ∧
    singletonProfile 1 = 10 ∧
    DecimalDigits.carry singletonProfile 1 = 0 ∧
    DecimalDigits.carry singletonProfile 2 = 1 ∧
    DecimalDigits.carry singletonProfile 5 = 0 ∧
    FoldedDecimal.nextColumns singletonProfile 5 2 = 2 ∧
    FoldedDecimal.nextColumns singletonProfile 5 2 ≠ 1 := by
  decide

theorem initial_outer_potential : CarryHistory.outerPotential 8 = 1 := by
  decide

#print axioms singleton_canonical
#print axioms singleton_actual_step
#print axioms singleton_front_counterexample
#print axioms initial_outer_potential

end X07AdaptiveZeros.ZeroFrontReview
