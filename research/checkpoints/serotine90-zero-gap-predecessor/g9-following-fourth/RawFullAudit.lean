import P196.Direct196Nongrowth.Earlier000NineFollowingFourth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example (y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hLow : (terminalFourthValues 9 0 y z).1 ≤ 9) :
    y = 1 ∧ z = 1 :=
  terminal_nine_zero_reverse_ports y z hy hz hLow

example (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    TerminalFourthMap g N ∧ 4 ≤ g 4 :=
  physical_terminal_nine_next_ge_four g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2

example (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU : 0 = (a + x) / 10)
    (hV : 1 = (b + y) / 10)
    (hR : 1 = (c + z) / 10)
    (hUV : b = (a + 1) % 10 + (a + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : g = (c + 1) % 10 + (c + z) % 10)
    (hG : 4 ≤ g) :
    a = 7 ∨ a = 8 :=
  thirteen_nine_next_range a b c g x y z hx hy hz hU hV hR hUV hVR hRG hG

example (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L 3) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : 4 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4) :
    u 4 = 7 ∨ u 4 = 8 :=
  physical_thirteen_nine_next_range u L hu hL hcU hcV hcR hState hU3 hG3 hG4

/-- Entire retained terminal map. -/
example (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    (let e := nextColumns g N
     let b := nextColumns e (N + 1)
     let d := nextColumns b (N + 1)
     carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
     terminalFourthValues (g 3) (carry g (N - 4))
       (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) ∧ 4 ≤ g 4 :=
  physical_terminal_nine_next_ge_four g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2

/-- Every original neutral-state port remains an explicit assumption. -/
example (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns u L
       let r := nextColumns v L
       carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
       carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1)) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : 4 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4) :
    u 4 = 7 ∨ u 4 = 8 :=
  physical_thirteen_nine_next_range u L hu hL hcU hcV hcR hState hU3 hG3 hG4

#print axioms P196.Direct196Nongrowth.Earlier000NineFollowingFourth.terminal_nine_zero_reverse_ports
#print axioms P196.Direct196Nongrowth.Earlier000NineFollowingFourth.physical_terminal_nine_next_ge_four
#print axioms P196.Direct196Nongrowth.Earlier000NineFollowingFourth.thirteen_nine_next_range
#print axioms P196.Direct196Nongrowth.Earlier000NineFollowingFourth.physical_thirteen_nine_next_range
