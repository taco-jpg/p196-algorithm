import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY. Exact counterexample to the rejected private R0 contract.
It is excluded by the unchanged public Admissible coefficient bound. -/
namespace P196.Direct196Nongrowth.TenNineElevenZeroHighParentsR0Counterexample
set_option autoImplicit false
theorem rejected_private_contract_counterexample :
    let x : Nat := 19
    let a : Nat := 2
    let b : Nat := 0
    b ≤ 1 ∧ a = (x + 1) / 10 ∧ 1 = (x + b) / 10 ∧
      9 + 10 * (a + 1) = 2 * x + 1 + b ∧
      ¬ (x = 14 ∧ a = 1 ∧ b = 0) := by decide
end P196.Direct196Nongrowth.TenNineElevenZeroHighParentsR0Counterexample
