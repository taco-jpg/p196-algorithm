import P196.Foundations.LychrelDigitSums

/-!
Complete numeric controls testing the third nongrowth incoming premise
for the same two fixed width32 marker4/7 targets. This file concerns
literal ordinary seeds; it does not assert original196 reachability.
The first four states have width32, and the first palindrome occurs at9.
The zero units digit is explicit and necessary for the chosen outer
paired coefficient1; no nonzero-unit claim is made for these new seeds.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsThreeInverses
open Lychrel196
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def thirdControlSeed (a : Fin 2) : Nat :=
  if a.val = 0 then 12899799492992923406604038066000 else 12899100000000000000000000808000

def targetNumber (a : Fin 2) : Nat :=
  if a.val = 0 then 50545522143344334433443132445594
  else 50599930000000000000000004000594

set_option synthInstance.maxSize 4096 in
/-- Each literal seed has three initial nongrowth steps to the fixed
numeric target, is positive and11-divisible, and first hits a palindrome at9. -/
theorem exact_three_nongrowth_controls :
    ∀ a : Fin 2,
      0 < thirdControlSeed a ∧ thirdControlSeed a % 11 = 0 ∧
      thirdControlSeed a % 10 = 0 ∧
      orbit (thirdControlSeed a) 3 = targetNumber a ∧
      (∀ t : Fin 4,
        10^31 ≤ orbit (thirdControlSeed a) t.val ∧
        orbit (thirdControlSeed a) t.val < 10^32) ∧
      (∀ t : Fin 9, ¬ Palindrome (orbit (thirdControlSeed a) t.val)) ∧
      Palindrome (orbit (thirdControlSeed a) 9) := by
  decide

#print axioms exact_three_nongrowth_controls
end P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsThreeInverses
