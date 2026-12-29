import P196.UniformCapGluing.RightPrefixThreeArithmetic
namespace N76RightPrefixThree
set_option Elab.async false
/-- Every retained coefficient is the sum of two decimal digits. -/
theorem arithmeticStep3_bounds (H m : Bool) (u a b q e beta x y z : Nat)
    (h : arithmeticStep3 H m u a b q e beta = some (x,y,z)) :
    x < 19 ∧ y < 19 ∧ z < 19 := by
  cases H <;> cases m <;>
    simp only [arithmeticStep3, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] at h
  all_goals
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · cases h
#print axioms arithmeticStep3_bounds
end N76RightPrefixThree

