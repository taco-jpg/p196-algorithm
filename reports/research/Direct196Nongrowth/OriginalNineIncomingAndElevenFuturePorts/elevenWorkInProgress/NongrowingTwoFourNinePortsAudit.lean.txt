import P196.Direct196Nongrowth.NongrowingTwoFourNinePorts
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
example (e : Nat → Nat) (L : Nat)
    (he : Admissible L e) (hRoom : 4 ≤ L)
    (hcE : carry e L = 0)
    (hPrefix : e 0 = 2 ∧ e 1 = 4 ∧ e 2 = 9)
    (hGuard : DoubleLowGuard 9
      (carry e 2 + carry e (L - 3))
      (carry (nextColumns e L) 2 + carry (nextColumns e L) (L - 3))) :
    carry e 3 = 0 ∧
    carry (nextColumns e L) 3 = 0 ∧
    nextColumns e L 1 = 9 ∧ nextColumns e L 2 = 9 ∧
    carry e (L - 3) = 1 ∧
    carry (nextColumns e L) (L - 3) = 1 ∧
    (e 3 = 9 ∨ 14 ≤ e 3) :=
  P196.Direct196Nongrowth.NongrowingTwoFourNinePorts.nongrowing_two_four_nine_ports
    e L he hRoom hcE hPrefix hGuard
#print axioms P196.Direct196Nongrowth.NongrowingTwoFourNinePorts.nongrowing_two_four_nine_ports
