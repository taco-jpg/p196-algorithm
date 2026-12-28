import P196.Direct196Nongrowth.NongrowingFourteenNextHigh
open DecimalDigits FoldedDecimal Direct196Nongrowth
open P196.Direct196Nongrowth.NongrowingFourteenNextHigh
set_option autoImplicit false
set_option Elab.async false

example (e : Nat → Nat) (L i : Nat)
    (he : Admissible L e) (hRoom : i + 1 < L)
    (hcE : carry e L = 0)
    (hLow : carry e i = 0 ∧ carry (nextColumns e L) i = 0)
    (hAt : e i = 14)
    (hGuard : DoubleLowGuard 14
      (carry e i + carry e (L - (i + 1)))
      (carry (nextColumns e L) i + carry (nextColumns e L) (L - (i + 1)))) :
    carry e (i + 1) = 1 ∧ carry (nextColumns e L) (i + 1) = 0 ∧
    nextColumns e L i = 9 ∧
    carry e (L - (i + 1)) = 1 ∧
    carry (nextColumns e L) (L - (i + 1)) = 1 ∧ 14 ≤ e (i + 1) := by
  exact nongrowing_fourteen_next_high e L i he hRoom hcE hLow hAt hGuard

#print axioms P196.Direct196Nongrowth.NongrowingFourteenNextHigh.nongrowing_fourteen_next_high
