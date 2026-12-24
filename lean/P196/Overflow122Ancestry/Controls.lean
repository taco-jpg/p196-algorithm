import P196.Foundations.LychrelDigitSums

/-! A sharpness control for a proposed overflow-palindrome ancestry bound.
This is an exact four-step ordinary orbit, not a new source trajectory search.
The initial value is divisible by11 and is not divisible by3. -/
namespace Overflow122Ancestry.Controls
open Lychrel196 DecimalDigits DecimalQuantitativeMass
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def seed : Nat := 18973900
def lastDigits (i : Nat) : Nat := (66556655 / 10^i) % 10

theorem four_step_chain :
    step seed=19911881 ∧
    step 19911881=38723872 ∧
    step 38723872=66556655 ∧
    step 66556655=122222221 := by
  decide +kernel

theorem last_profile :
    Canonical 66556655 lastDigits 8 ∧
    ∀ i : Fin 8, columnSum lastDigits 8 i.val=11 := by
  constructor
  · refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
    intro i hi
    unfold lastDigits
    omega
  · decide +kernel

/-- The first palindrome occurs at four; its final step gains one digit.
The usual eventual divisibility-by11 and nondivisibility-by3 restrictions
therefore do not imply a three-step bound for this target subtype. -/
theorem four_step_first_overflow_palindrome :
    orbit seed 4=122222221 ∧
    (∀ t : Nat,t<4 → ¬Palindrome (orbit seed t)) ∧
    Palindrome (orbit seed 4) ∧
    decimalLength (orbit seed 3)=8 ∧
    decimalLength (orbit seed 4)=9 ∧
    11 ∣ seed ∧ seed%3=1 := by
  have hfinite : ∀ t : Fin 4, ¬Palindrome (orbit seed t.val) := by
    decide +kernel
  have h3 : orbit seed 3=66556655 := by decide +kernel
  have h4 : orbit seed 4=step 66556655 := by decide +kernel
  have hnext := FoldedDecimal.canonical_next_overflow
    66556655 lastDigits 8 last_profile.1 (by decide +kernel)
  refine ⟨by decide +kernel,?_,by decide +kernel,?_,?_,
    by decide +kernel,by decide +kernel⟩
  · intro t ht
    exact hfinite ⟨t,ht⟩
  · rw [h3]
    exact decimalLength_of_canonical 66556655 lastDigits 8 last_profile.1
  · rw [h4]
    exact decimalLength_of_canonical _ _ _ hnext

#print axioms four_step_chain
#print axioms last_profile
#print axioms four_step_first_overflow_palindrome
end Overflow122Ancestry.Controls
