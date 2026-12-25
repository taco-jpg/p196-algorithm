import P196.Direct196Nongrowth.FutureSixLowSeventh

/-! An arbitrary-start counterexample to a prefix-only future obstruction.
No occurrence on the orbit of196 is asserted. -/
namespace P196.Direct196Nongrowth.Q11279999ExplicitCompletion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def witnessDigits (i : Nat) : Nat := ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!

private theorem canonical_witness : Canonical 614555554444315 witnessDigits 15 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem no_earlier_palindrome :
    ∀ i : Nat, i < 4 → ¬ Palindrome (orbit 614555554444315 i) := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem orbit_four : orbit 614555554444315 4 = 9998999339998999 := by decide

theorem explicit_completion :
    Canonical 614555554444315 witnessDigits 15 ∧
    [columnSum witnessDigits 15 0,columnSum witnessDigits 15 1,columnSum witnessDigits 15 2,columnSum witnessDigits 15 3,columnSum witnessDigits 15 4,columnSum witnessDigits 15 5,columnSum witnessDigits 15 6] = [11,2,7,9,9,9,9] ∧
    614555554444315 % 11 = 0 ∧
    (∀ i : Nat, i < 4 → ¬ Palindrome (orbit 614555554444315 i)) ∧
    (carry (columnSum witnessDigits 15) 15 = 1 ∧
     carry (nextColumns (columnSum witnessDigits 15) 15) 16 = 0 ∧
     carry (nextColumns (nextColumns (columnSum witnessDigits 15) 15) 16) 16 = 0 ∧
     carry (nextColumns (nextColumns (nextColumns (columnSum witnessDigits 15) 15) 16) 16) 16 = 0) ∧
    orbit 614555554444315 4 = 9998999339998999 ∧
    Palindrome (orbit 614555554444315 4) := by
  refine ⟨canonical_witness,by decide,by decide,no_earlier_palindrome,by decide,orbit_four,?_⟩
  rw [orbit_four]
  decide

#print axioms explicit_completion
end P196.Direct196Nongrowth.Q11279999ExplicitCompletion
