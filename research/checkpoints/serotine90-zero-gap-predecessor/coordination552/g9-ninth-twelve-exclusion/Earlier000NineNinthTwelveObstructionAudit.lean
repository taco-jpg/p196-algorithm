import P196.Direct196Nongrowth.Earlier000NineNinthTwelveObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
open P196.Direct196Nongrowth.Earlier000NineUpperNinthScalar
open P196.Direct196Nongrowth.Earlier000NineNinthTwelveObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hUpper : NineUpperNinthPorts u L)
    (hQ9 : q 9 = 4 ∨ q 9 = 13) (hU9 : u 9 = 12) :
    False := by
  exact physical_ninth_twelve_impossible q u K L hq hu hLK hL hQU hcQ hcU hcV hUpper hQ9 hU9

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hUpper : ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ (fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9 ∧
  (fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10))) u L))
    (hQ9 : q 9 = 4 ∨ q 9 = 13) (hU9 : u 9 = 12) :
    False := by
  exact physical_ninth_twelve_impossible q u K L hq hu hLK hL hQU hcQ hcU hcV hUpper hQ9 hU9

#print axioms physical_ninth_twelve_impossible
