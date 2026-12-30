import P196.Direct196Nongrowth.Earlier100ThirdColumn

/-! Every previously retained source coefficient has a scalar witness even
after the new terminal exclusions. This theorem asserts no physical row,
canonical digit witness, actual196 occurrence, or extension to a full word.
It rules out pruning a source value from these scalar premises alone. -/
namespace P196.Direct196Nongrowth.Earlier100ThirdScalarObstruction
open P196.Direct196Nongrowth.Earlier100ThirdColumn

set_option autoImplicit false
set_option Elab.async false

theorem every_source_case_survives_scalar_terminal_cuts
    (x : Nat) (hx : SourceThirdCases x) :
    ∃ y z w a b c d : Nat,
      ThirdRelations x y z w a b c d ∧
      y ≤ 17 ∧ z ≤ 15 ∧ w ≤ 11 ∧ w ≠ 3 ∧ w ≠ 8 := by
  rcases hx with h | h | h | h | h | h | h | h
  · subst x
    exact ⟨9, 9, 9, 0, 1, 1, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨14, 9, 9, 0, 1, 1, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨15, 10, 0, 0, 0, 0, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨16, 12, 4, 0, 0, 0, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨9, 9, 9, 1, 1, 1, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨14, 9, 9, 1, 1, 1, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨15, 10, 0, 1, 0, 0, 0, by unfold ThirdRelations; decide +kernel⟩
  · subst x
    exact ⟨16, 12, 4, 1, 0, 0, 0, by unfold ThirdRelations; decide +kernel⟩

#print axioms every_source_case_survives_scalar_terminal_cuts
end P196.Direct196Nongrowth.Earlier100ThirdScalarObstruction
