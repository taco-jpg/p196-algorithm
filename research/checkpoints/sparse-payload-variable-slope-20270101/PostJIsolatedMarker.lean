import P196.Foundations.LychrelDigitSums

/- Lean 4.19 SOURCE_ONLY_UNCOMPILED. Arithmetic gate and concrete checks,
   not a formalization of the arbitrary-rank alias theorem. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace PostJIsolatedMarker
open Lychrel196

theorem isolated_nineteen (u v : Nat) (hv : 2 ≤ v) (hv' : v ≤ 8) :
    10*u ≠ 19+v := by omega

theorem positive_mirror_stride (c0 c2 c3 : Nat)
    (h2 : 1 ≤ c2) (h3 : 1 ≤ c3)
    (mirror : c0+c3=4) (stride : c2+7=c0+4) : False := by omega

theorem concrete_physical :
    step 159999999990300000000310000000005 = 660000000003300000003409999999956 ∧
    step 660000000003300000003409999999956 = 1319999999907600000006710000000022 ∧
    step 1319999999907600000006710000000022 = 3520000000083600000073809999999153 ∧
    step 3520000000083600000073809999999153 = 7039999999167300000137609999999406 ∧
    step 7039999999167300000137609999999406 = 13089999998234610000175229999998713 := by decide

theorem concrete_safety :
    ¬ Palindrome 159999999990300000000310000000005 ∧
    ¬ Palindrome 660000000003300000003409999999956 ∧
    ¬ Palindrome 1319999999907600000006710000000022 ∧
    ¬ Palindrome 3520000000083600000073809999999153 ∧
    ¬ Palindrome 7039999999167300000137609999999406 ∧
    ¬ Palindrome 13089999998234610000175229999998713 := by decide

end PostJIsolatedMarker
