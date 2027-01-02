import P196.Foundations.LychrelDigitSums

namespace P196.Research.Root95HundredFirstHitControls

open Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem trace_174 :
    (List.range 5).map (orbit 174) = [174,645,1191,3102,5115] := by
  decide

theorem trace_175 :
    (List.range 5).map (orbit 175) = [175,746,1393,5324,9559] := by
  decide

/-- An ordinary first-hit control. It does not assert literal196 ancestry. -/
theorem unit_eleven_first_hit_hundred_control :
    (List.range 6).map (orbit 1793) =
      [1793,5764,10439,103840,152141,293392] ∧
    (∀ j : Nat, j < 5 → ¬ Palindrome (orbit 1793 j)) ∧
    Palindrome (orbit 1793 5) ∧
    1793 % 3 = 2 ∧ 1793 % 11 = 0 ∧
    orbit 1793 2 % 9 = orbit 196 5 % 9 ∧
    orbit 1793 2 % 11 = 0 ∧
    (10^4 ≤ orbit 1793 2 ∧ orbit 1793 2 < 10^5) ∧
    (10^5 ≤ orbit 1793 3 ∧ orbit 1793 3 < 10^6) ∧
    (10^5 ≤ orbit 1793 4 ∧ orbit 1793 4 < 10^6) ∧
    (10^5 ≤ orbit 1793 5 ∧ orbit 1793 5 < 10^6) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  intro j hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms trace_174
#print axioms trace_175
#print axioms unit_eleven_first_hit_hundred_control

end P196.Research.Root95HundredFirstHitControls
