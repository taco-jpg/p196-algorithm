import P196.Direct196Nongrowth.TerminalTenBadFifth

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalTenBadFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (x y a b : Nat) (hb : b ≤ 1)
    (ha : a = (x + b) / 10)
    (he : y + 10 * ((x + 1) / 10 + 1) = x + 11 + a)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 16) : 
    y = 3 ∨ y = 8 := by
  exact ten_bad_fourth_values x y a b hb ha he hx

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0) : 
    (let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) := by
  exact physical_ten_ordinary_fourth g N hg hN hG2 hG3 hcG hcE

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) : 
    (let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) ∧
    g 4 ≠ 2 ∧ g 4 ≠ 7 ∧ g 4 ≠ 11 ∧ g 4 ≠ 16 := by
  exact physical_ten_bad_fifth_restrictions g N hg hN hG2 hG3 hcG hcE hcB hD4

#print axioms P196.Direct196Nongrowth.TerminalTenBadFifth.ten_bad_fourth_values
#print axioms P196.Direct196Nongrowth.TerminalTenBadFifth.physical_ten_ordinary_fourth
#print axioms P196.Direct196Nongrowth.TerminalTenBadFifth.physical_ten_bad_fifth_restrictions
