import P196.Direct196Nongrowth.Earlier000TenEightEightScalar

open P196.Direct196Nongrowth.Earlier000TenEightEightScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u v r x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU : 0 = (u + x) / 10)
    (hV : 1 = (v + y) / 10)
    (hR : 1 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : 8 = r % 10 + (r + z) % 10) :
    u = 8 ∧ v = 17 ∧ r = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  exact zero_one_one_eight_ports u v r x y z hx hy hz hU hV hR hUV hVR hRG

example
    (u v r g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU2 : 2 ≤ u)
    (hUReverse : 0 = (u + x) / 10)
    (hVReverse : 0 = (v + y) / 10)
    (hRReverse : 0 = (r + z) / 10)
    (hUV : v = u % 10 + (u + x) % 10)
    (hVR : r = (v + 1) % 10 + (v + y) % 10)
    (hRG : g = (r + 1) % 10 + (r + z) % 10) :
    r = 9 ∧ z = 0 ∧ g = 9 := by
  exact zero_reverse_two_emits_nine u v r g x y z hx hy hz hU2 hUReverse hVReverse hRReverse hUV hVR hRG

example
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 17 ∨ e = 18)
    (hEB : b = (e + 1) % 10 + (e + x) % 10)
    (hBD : d = (b + 1) % 10 + (b + y) % 10) :
    11 ≤ d := by
  exact two_flat_one_high_values e b d x y hx hy hE hEB hBD

#print axioms P196.Direct196Nongrowth.Earlier000TenEightEightScalar.zero_one_one_eight_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenEightEightScalar.zero_reverse_two_emits_nine
#print axioms P196.Direct196Nongrowth.Earlier000TenEightEightScalar.two_flat_one_high_values
