import P196.Direct196Overflow.AZeroSevenRetainedTwoTrap
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighIResetSevenContinuation
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, 1 ≤ r → r < 10 →
      emit (u r) (c r) (v r).high = c (r+1))
    (_hp : SevenRetained s)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11)
    (_hbm : c 10 = 0 ∨ c 10 = 11) (_hg2 : b 7 = 2),
    HighTrapped (v 8) (v 9) :=
  @Direct196Overflow.AZeroSevenRetainedTwoTrap.seven_retained_two_forces_F_trap

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hwidthFE : W 8 ≤ W 9)
    (_hroomF : 2*(j+3) ≤ W 8)
    (_hp : SevenRetained (fun r => actualState (W r) (q r) j))
    (_hb : ∀ k, k < 3 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11)
    (_hg2 : q 7 (j+1) = 2), False :=
  @Direct196Overflow.AZeroSevenRetainedTwoTrap.physical_seven_retained_two_impossible

#print axioms Direct196Overflow.AZeroSevenRetainedTwoTrap.seven_retained_two_forces_F_trap
#print axioms Direct196Overflow.AZeroSevenRetainedTwoTrap.physical_seven_retained_two_impossible
