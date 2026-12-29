import P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar

open P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (u v r x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU : 0 = (u + x) / 10)
    (hV : 1 = (v + y) / 10)
    (hR : 1 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : 15 = r % 10 + (r + z) % 10) :
    u = 8 ∧ v = 18 ∧ r = 17 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  exact zero_one_one_fifteen_ports u v r x y z hx hy hz hU hV hR hUV hVR hRG

example
    (u v r x y z : Nat) (hu : u ≤ 11)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUB : 1 = (u + x) / 10)
    (hVB : 1 = (v + y) / 10)
    (hRB : 1 = (r + z) / 10)
    (hUV : v = u % 10 + (u + x) % 10)
    (hVR : r = (v + 1) % 10 + (v + y) % 10) : False := by
  exact three_reverse_one_small_input_impossible u v r x y z hu hx hy hz hUB hVB hRB hUV hVR

#print axioms P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar.zero_one_one_fifteen_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar.three_reverse_one_small_input_impossible
