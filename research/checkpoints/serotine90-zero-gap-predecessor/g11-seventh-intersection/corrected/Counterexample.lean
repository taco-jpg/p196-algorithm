import Std
/-! SOURCE_ONLY_UNCOMPILED. Closed witness for the rejected scalar
candidate's missing b<=18 hypothesis; no orbit or physical witness. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhBoundCounterexample
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

theorem omitted_output_bound_counterexample :
    (1 : Nat) ≤ 1 ∧ (0 : Nat) ≤ 1 ∧ (0 : Nat) ≤ 1 ∧
    ((9 : Nat) = 7 ∨ 9 = 8 ∨ 9 = 9) ∧
    ((18 : Nat) = 2 ∨ 18 = 7 ∨ 18 = 8 ∨ 18 = 11 ∨
      18 = 16 ∨ 18 = 17 ∨ 18 = 18) ∧
    (19 : Nat) = 2 * 9 + 1 ∧
    (19 : Nat) + 20 = 2 * 19 + 1 + 0 ∧
    (18 : Nat) + 20 = 2 * 19 + 0 ∧
    ¬ ((fun (a b c d x y z : Nat) =>
(a = 7 ∧ b = 15 ∧ c = 11 ∧ d = 2 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
    (a = 8 ∧ b = 16 ∧ c = 13 ∧ d = 7 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 8 ∧ b = 16 ∧ c = 14 ∧ d = 8 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (a = 8 ∧ b = 17 ∧ c = 15 ∧ d = 11 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 9 ∧ b = 18 ∧ c = 18 ∧ d = 16 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (a = 9 ∧ b = 18 ∧ c = 18 ∧ d = 17 ∧ x = 0 ∧ y = 1 ∧ z = 1)) 9 19 19 18 1 0 0) ∧
    ¬ (19 : Nat) ≤ 18 := by decide

#print axioms omitted_output_bound_counterexample
end P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhBoundCounterexample
