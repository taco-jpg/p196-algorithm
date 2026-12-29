import P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar
open P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (b c d x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hVBack : 1 = (b + y) / 10) (hRBack : 0 = (c + z) / 10)
    (hUV : b = 4 % 10 + (4 + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : d = (c + 1) % 10 + (c + z) % 10) :
    b = 9 ∧ c = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  exact four_sixth_seed_ports b c d x y z hx hy hz hVBack hRBack hUV hVR hRG

example
    (a w x b u : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hb : b ≤ 1)
    (hBack : b = (a + x) / 10)
    (hInput : 4 = a % 10 + b % 10)
    (hNext : u = (w + a / 10) % 10 + (a + x) % 10) :
    (a = 4 ∨ a = 13) ∧ u ≤ 14 := by
  exact growing_four_next_upper a w x b u ha hx hb hBack hInput hNext

example
    (a x y e b d : Nat) (ha : a ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 1 + a)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hD : d = (b + 1) % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    a = 0 ∧ e = 1 ∧ b = 3 + x ∧ 2 * x + y ≤ 2 := by
  exact terminal_nine_seed_low a x y e b d ha hx hy hE hB hD hLow

example
    (a b c d x y z : Nat) (ha : a ≤ 14)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUBack : 1 = (a + x) / 10)
    (hVBack : 1 = (b + y) / 10)
    (hRBack : 0 = (c + z) / 10)
    (hUV : b = a % 10 + (a + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : d = (c + 1) % 10 + (c + z) % 10) :
    b = 9 ∧ c = 9 ∧ d = 9 := by
  exact bounded_next_triple_nine a b c d x y z ha hx hy hz hUBack hVBack hRBack hUV hVR hRG

example
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 9) (hEBack : 1 = (e + x) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hBBack : 0 = (b + y) / 10)
    (hD : d = b % 10 + (b + y) % 10) : d = 18 := by
  exact terminal_nine_pair_high e b d x y hx hy hE hEBack hB hBBack hD

#print axioms four_sixth_seed_ports
#print axioms growing_four_next_upper
#print axioms terminal_nine_seed_low
#print axioms bounded_next_triple_nine
#print axioms terminal_nine_pair_high
