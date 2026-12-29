import P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar

open P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (a p x y : Nat) (ha : a ≤ 18)
    (hp : p ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hReverse : x = (a + y) / 10)
    (hOutput : 7 = (a + p) % 10 + (7 + 9 * p + x) % 10) :
    (a + y) % 10 ≤ 1 := by
  exact seven_same_base_delay_le_one a p x y ha hp hx hy hReverse hOutput

example
    (u v r g x y z : Nat) (hv : v ≤ 18) (hr : r ≤ 18)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUB : 0 = (u + x) / 10)
    (hVB : 1 = (v + y) / 10)
    (hRB : 1 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : g = r % 10 + (r + z) % 10)
    (hCase : g = 6 ∨ g = 7) :
    u = 7 ∧ v = 16 ∧ r = 13 ∧ x = 1 ∧ y = 1 ∧ g = 6 + z := by
  exact zero_one_one_six_seven_ports u v r g x y z hv hr hx hy hz
    hUB hVB hRB hUV hVR hRG hCase

example
    (u v r x y : Nat) (hu : u ≤ 10)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hUB : 1 = (u + x) / 10)
    (hVB : 1 = (v + y) / 10)
    (hUV : v = u % 10 + (u + x) % 10)
    (hVR : r = (v + 1) % 10 + (v + y) % 10) :
    u = 9 ∧ v = 9 ∧ r = 0 ∧ x = 1 ∧ y = 1 := by
  exact two_reverse_one_small_input u v r x y hu hx hy hUB hVB hUV hVR

#print axioms P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar.seven_same_base_delay_le_one
#print axioms P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar.zero_one_one_six_seven_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar.two_reverse_one_small_input
