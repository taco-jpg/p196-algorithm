import P196.Direct196Overflow.AZeroBinaryThirteen
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryThirteen
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hR : (s 0).overflow = 1) (_hdelay : 5 ≤ (s 0).delay.toNat)
    (_hP : (s 1).overflow = 1 ∧ (s 1).low = 0 ∧
      (s 1).high = 0 ∧ (s 1).delay.toNat = 9)
    (_hL : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (_hK : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (_hJ : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1)
    (_hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).delay.toNat = 8+(s 6).high)
    (_hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (_hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (_hbinary : a 10 = 0 ∨ a 10 = 11), False :=
  @Direct196Overflow.AZeroBinaryThirteen.root_delay_binary_thirteen_impossible

#print axioms Direct196Overflow.AZeroBinaryThirteen.root_delay_binary_thirteen_impossible
