import Mathlib

/- Lean 4.19.0 draft: finite normalized middle arithmetic only.
   Not a claim of compilation or linkage to the physical reverse-add theorem. -/
namespace P196.NormalizedMiddleRenewal

def reversePadded : Nat → Nat → Nat
  | 0, _ => 0
  | p+1, n => (n % 10) * 10^p + reversePadded p (n / 10)

def middle (p : Nat) (b : Int) : Int :=
  let y := b.natAbs - 1
  let v : Int := Int.ofNat y + Int.ofNat (reversePadded p y) -
    (Int.ofNat (10^p) - 1)
  if b < 0 then -v else v

set_option maxRecDepth 10000 in
theorem eightClockMiddle :
    middle 3 495 = -11 ∧
    middle 4 (-11) = 9889 ∧
    middle 4 9889 = 8778 ∧
    middle 4 8778 = 6556 ∧
    middle 5 6556 = -37884 ∧
    middle 5 (-37884) = 23243 ∧
    middle 5 23243 = -52525 ∧
    middle 5 (-52525) = 4950 := by
  decide

set_option maxRecDepth 10000 in
theorem physicalMiddleTrace :
    middle 5 4950 = -110 ∧
    middle 6 (-110) = 98890 ∧
    middle 6 98890 = 87780 ∧
    middle 6 87780 = 65560 ∧
    middle 7 65560 = -378840 ∧
    middle 7 (-378840) = 232430 ∧
    middle 7 232430 = -525250 ∧
    middle 7 (-525250) = 49500 ∧
    middle 7 49500 = -1100 ∧
    middle 8 (-1100) = 988900 := by
  decide

end P196.NormalizedMiddleRenewal
