import P196.Direct196Overflow.AZeroInitialRootFourth
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroInitialRootFourth
set_option autoImplicit false
set_option Elab.async false

example : ∀ (r s : State) (x y : Nat)
    (_ht : Transition r x s) (_he : emit r x s.high = y)
    (_hg : r.overflow = 1) (_hl : r.low = 1)
    (_hd : r.delay.toNat = 1+r.high) (_hy : y = 2 ∨ y = 11),
    r.high ≤ 1 ∧ s.low = r.high ∧
    ((y = 2 ∧ x = 9*r.high) ∨ (y = 11 ∧ x = 18 ∧ r.high = 1)) :=
  Direct196Overflow.AZeroInitialRootFourth.initial_root_fourth_from_emission
#print axioms Direct196Overflow.AZeroInitialRootFourth.initial_root_fourth_from_emission

example : ∀ (W : Nat) (r p : Nat → Nat)
    (_ha : Admissible W r) (_hfit : 3 < W)
    (_hmap : ∀ k, k < W+1 → p k = nextColumns r W k)
    (_h0 : r 0 = 9) (_h1 : r 1 = 9) (_h2 : r 2 = 11)
    (_hg : carry r W = 1)
    (_hd : extended r W (W-3) = 1+carry r (W-3))
    (_hp : p 3 = 2 ∨ p 3 = 11),
    carry r (W-3) ≤ 1 ∧ carry r 4 = carry r (W-3) ∧
    ((p 3 = 2 ∧ r 3 = 9*carry r (W-3)) ∨
      (p 3 = 11 ∧ r 3 = 18 ∧ carry r (W-3) = 1)) :=
  Direct196Overflow.AZeroInitialRootFourth.actual_initial_root_fourth
#print axioms Direct196Overflow.AZeroInitialRootFourth.actual_initial_root_fourth

