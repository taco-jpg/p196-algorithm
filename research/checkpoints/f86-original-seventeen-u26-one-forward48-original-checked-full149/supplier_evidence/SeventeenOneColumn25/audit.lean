import SeventeenOneColumn25

namespace P196.Research.SeventeenOneColumn25
set_option autoImplicit false
set_option Elab.async false

example
    (p v k n u t r q ai bi ci a b c lowR : Nat)
    (hRows :
      (p = 7 ∧ bi = 0 ∧ ci = 1 ∧ lowR = 0) ∨
      (p = 8 ∧ bi = 1 ∧ ci = 0 ∧ lowR = 1) ∨
      (p = 8 ∧ bi = 1 ∧ ci = 1 ∧ lowR = 1))
    (hvLo : p ≤ v + 7) (hvHi : v ≤ p + 4)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hAi : ai = 0)
    (hHighP : k = (v + n) / 10)
    (hu : u = v % 10 + p + k)
    (hHighU : ai = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hHighT : bi = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hHighR : ci = (r + c) / 10)
    (hq : q = (r + lowR) % 10 + (r + c) % 10) :
    (p = 7 ∧ (v = 2 ∨ v = 11) ∧
      u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 8 ∧ (v = 1 ∨ v = 10) ∧
      u = 9 ∧ t = 9 ∧ r = 0 ∧ q = 1 + c ∧ a = 0 ∧ b = 1 ∧ ci = 0) :=
  one_correlated25_rows p v k n u t r q ai bi ci a b c lowR hRows hvLo hvHi hk hn ha hb hc hAi hHighP hu hHighU ht hHighT hr hHighR hq

#print axioms one_correlated25_rows
end P196.Research.SeventeenOneColumn25
