import P196.Direct196Nongrowth.Earlier000TwelveFourthExcluded

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.Earlier000TwelveFourthExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

/-- Complete expanded 10-input imported contract. -/
example (a b c g x y z : Nat) (hP : (fun (a b c d x y z : Nat) =>
  a ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
  1 = (a + x) / 10 ∧
  0 = (b + y) / 10 ∧
  1 = (c + z) / 10 ∧
  b + 10 * (a / 10 + 1) = 2 * a + x ∧
  c + 10 * ((b + 1) / 10) = 2 * b + 1 + y ∧
  d + 10 * (c / 10 + 1) = 2 * c + z) a b c g x y z)
    (hA : a = 12) (hX : x = 1) :
    b = 5 ∧ c = 11 + y ∧ g = 2 + 2 * y + z ∧
    (g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) := by
  exact twelve_reverse_one_output_small a b c g x y z hP hA hX

/-- Complete expanded 8-input imported contract. -/
example (g x y z : Nat) (hSmall : g = 2 ∨ g = 3)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    ((fun (g x y z : Nat) =>
  let h := (g + x) / 10
  let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
  let p := (e + y) / 10
  let e2 := 9 - 9 * h
  let p2 := (e2 + p) / 10
  let b2 := 2 * e2 + p - 10 * p2
  let b := 2 * e + y - 10 * (e / 10 + p)
  let q := (b + z) / 10
  let q2 := (b2 + q) / 10
  let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
  let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
  (d2, d)) g x y z).1 = 18 := by
  exact two_three_terminal_first_eighteen g x y z hSmall hx hy hz

/-- Complete expanded 12-input imported contract. -/
example (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 4 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hSmall : g 3 = 2 ∨ g 3 = 3)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    False := by
  exact physical_two_three_low_third_impossible g N hg hN hg0 hg1 hg2 hcG hcE hcB hSmall hD2

#print axioms twelve_reverse_one_output_small
#print axioms two_three_terminal_first_eighteen
#print axioms physical_two_three_low_third_impossible
