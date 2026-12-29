import P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar

open P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (b c g e x y z a t p : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : a ≤ 1) (ht : t ≤ 1)
    (hRBack : 0 = (c + z) / 10)
    (hGBack : a = (g + t) / 10)
    (hEBack : 0 = (e + p) / 10)
    (hUV : b = 7 % 10 + (7 + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : g = (c + 1) % 10 + (c + z) % 10)
    (hGE : e = (g + 1) % 10 + (11 + a) % 10)  :
    b = 14 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ e = 1 + a := by
  exact seven_sixth_seed_ports b c g e x y z a t p hx hy hz ha ht hRBack hGBack hEBack hUV hVR hRG hGE

example
    (a w x b u : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hb : b ≤ 1)
    (hBack : b = (a + x) / 10)
    (hInput : 7 = a % 10 + b % 10)
    (hNext : u = (w + a / 10) % 10 + (a + x) % 10)  :
    (a = 7 ∨ a = 16) ∧ 6 ≤ u := by
  exact growing_seven_next_lower a w x b u ha hx hb hBack hInput hNext

example
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hEBack : 1 = (e + x) / 10)
    (hBBack : 0 = (b + y) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9)  :
    10 ≤ e ∧ e ≤ 12 := by
  exact terminal_reverse_one_next_low e b d x y hx hy hEBack hBBack hB hD hLow

example
    (a b c g e x y z : Nat)
    (hLower : 6 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUBack : 0 = (a + x) / 10)
    (hVBack : 1 = (b + y) / 10)
    (hRBack : 0 = (c + z) / 10)
    (hUV : b = a % 10 + (a + x) % 10)
    (hVR : c = (b + 1) % 10 + (b + y) % 10)
    (hRG : g = (c + 1) % 10 + (c + z) % 10)
    (hGE : e = (g + 1) % 10 + 9)
    (hELower : 10 ≤ e) (hEUpper : e ≤ 12)  :
    a = 6 ∧ b = 12 ∧ c = 5 ∧ x = 0 ∧ y = 0 ∧ (g = 11 ∨ g = 12) := by
  exact seven_next_middle_ports a b c g e x y z hLower hx hy hz hUBack hVBack hRBack hUV hVR hRG hGE hELower hEUpper

example
    (a w x y : Nat) (hA : a = 7 ∨ a = 16) (hx : x ≤ 1)
    (hReverse : x = (w + y) / 10)
    (hNext : 6 = (w + a / 10) % 10 + (a + x) % 10)  :
    a = 16 ∧ w = 9 ∧ x = 0 ∧ y = 0 := by
  exact seven_then_six_ports a w x y hA hx hReverse hNext

example
    (a b x y : Nat) (hLower : 9 ≤ a)
    (hUBack : 0 = (a + x) / 10) (hVBack : 0 = (b + y) / 10)
    (hUV : b = a % 10 + (a + x) % 10)  : False := by
  exact zero_reverse_high_double_impossible a b x y hLower hUBack hVBack hUV

#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar.seven_sixth_seed_ports
#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar.growing_seven_next_lower
#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar.terminal_reverse_one_next_low
#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar.seven_next_middle_ports
#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar.seven_then_six_ports
#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar.zero_reverse_high_double_impossible
