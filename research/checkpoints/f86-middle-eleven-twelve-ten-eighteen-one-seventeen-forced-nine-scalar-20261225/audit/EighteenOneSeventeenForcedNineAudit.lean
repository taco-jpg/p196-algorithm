import EighteenOneSeventeenForcedNine

set_option autoImplicit false
set_option Elab.async false

example
    (z e f p k n u v w a b c : Nat)
    (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 1) (hn : n ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hP : p = (z + e) % 10 + (2 + 9 * e + f) % 10)
    (hHigh : k = (p + n) / 10)
    (hEmit : u = p % 10 + 8 + k)
    (hUHigh : 1 = (u + a) / 10)
    (hT : v = u % 10 + (u + a) % 10)
    (hTHigh : 1 = (v + b) / 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hRHigh : 1 = (w + c) / 10) :
    p = 9 ∧ k = n ∧ u = 17 + k ∧ (u = 17 ∨ u = 18) := by
  exact P196.Research.EighteenOneSeventeenForcedNine.same_one_seventeen_two_forces_nine
    z e f p k n u v w a b c he hf hk hn ha hb hc hP hHigh hEmit hUHigh hT hTHigh hR hRHigh

#print axioms P196.Research.EighteenOneSeventeenForcedNine.same_one_seventeen_two_forces_nine
