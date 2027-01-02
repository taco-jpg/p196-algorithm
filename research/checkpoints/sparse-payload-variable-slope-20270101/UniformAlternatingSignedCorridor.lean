import P196.Foundations.LychrelDigitSums

/- Uncompiled Lean 4.19 draft, concrete sanity checks only.
   The arbitrary-rank fiber and all-time closure are NOT formalized here. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace UniformAlternatingSignedCorridor
open Lychrel196

theorem concrete_corridor :
    step 1010909008989 = 10908918099090 ∧
    step 10908918099090 = 20008000079991 ∧
    step 20008000079991 = 40005000159993 ∧
    step 40005000159993 = 80000100209997 ∧
    step 80000100209997 = 159990300310005 := by decide

theorem concrete_aliases :
    18006000099912 % 9999 = 0 ∧
    13001100099966 % 9999 = 0 ∧
    67000300009929 % 9999 = 0 ∧
    step 18006000099912 = 40005000159993 ∧
    step 13001100099966 = 80000100209997 ∧
    step 67000300009929 = 159990300310005 := by decide

theorem concrete_safety :
    ¬ Palindrome 1010909008989 ∧
    ¬ Palindrome 10908918099090 ∧
    ¬ Palindrome 20008000079991 ∧
    ¬ Palindrome 40005000159993 ∧
    ¬ Palindrome 80000100209997 ∧
    ¬ Palindrome 159990300310005 := by decide

end UniformAlternatingSignedCorridor
