import P196.Foundations.LychrelDigitSums

/- Uncompiled checkpoint: finite literal controls only; no all-time result. -/
namespace MultiSpeciesCrossFamilyDraft
open Lychrel196

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def seed : Nat := 9999597499992299999970000000770000505951

theorem literal_value14 : orbit seed 14 = 18656982300484061599668570061593840033887667 := by decide

theorem literal_safe14 :
    (¬ Palindrome (orbit seed 0)) ∧
    (¬ Palindrome (orbit seed 1)) ∧
    (¬ Palindrome (orbit seed 2)) ∧
    (¬ Palindrome (orbit seed 3)) ∧
    (¬ Palindrome (orbit seed 4)) ∧
    (¬ Palindrome (orbit seed 5)) ∧
    (¬ Palindrome (orbit seed 6)) ∧
    (¬ Palindrome (orbit seed 7)) ∧
    (¬ Palindrome (orbit seed 8)) ∧
    (¬ Palindrome (orbit seed 9)) ∧
    (¬ Palindrome (orbit seed 10)) ∧
    (¬ Palindrome (orbit seed 11)) ∧
    (¬ Palindrome (orbit seed 12)) ∧
    (¬ Palindrome (orbit seed 13)) ∧
    (¬ Palindrome (orbit seed 14)) := by decide

#print axioms literal_value14
#print axioms literal_safe14
end MultiSpeciesCrossFamilyDraft
