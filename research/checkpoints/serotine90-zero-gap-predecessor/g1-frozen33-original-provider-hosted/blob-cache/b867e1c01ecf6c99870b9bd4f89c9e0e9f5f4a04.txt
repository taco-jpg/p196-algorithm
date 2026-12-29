import P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar

open P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (p b z t : Nat) (hp : p ≤ 1) (hb : b ≤ 18) (hz : z ≤ 1)
    (hOutput : 12 = (b + p) % 10 + (3 + 9 * p + (b + z) / 10) % 10)
    (hLower : (b + z) % 10 ≤ t) :
    ((b = 9 ∧ p = 0 ∧ z = 0) ∨ b = 18) ∧ 8 ≤ t := by
  exact twelve_from_three_or_twelve p b z t hp hb hz hOutput hLower

example
    (s q u x y : Nat) (hs8 : 8 ≤ s) (hu9 : u ≤ 9) (hx : x ≤ 1)
    (hSBack : 0 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQU : u = q % 10 + 5 + y) :
    False := by
  exact twelve_source_sixth_impossible s q u x y hs8 hu9 hx hSBack hSQ hQU

#print axioms P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar.twelve_from_three_or_twelve
#print axioms P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar.twelve_source_sixth_impossible
