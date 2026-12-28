import SeventeenOneColumn24Scalar

namespace P196.Research.SeventeenOneColumn24
set_option autoImplicit false
set_option Elab.async false

example
    (q e b : Nat) (hq : q ≤ 13) (he : e ≤ 1)
    (hb : b = q % 10 + 1 + (q + e) / 10) (hLower : 9 ≤ b) :
    q = 8 ∨ q = 9 :=
  one_future24_filter q e b hq he hb hLower

example
    (p u t r q a b c e z : Nat)
    (hpLo : 5 ≤ p) (hpHi : p ≤ 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hu : u = (p + 1) % 10 + 9)
    (hU : 1 = (u + a) / 10)
    (ht : t = u % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hz : z = q % 10 + 1 + (q + e) / 10)
    (hzLo : 9 ≤ z) :
    (p = 7 ∧ u = 17 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ t = 16 ∧ r = 14 ∧ q = 8 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (p = 8 ∧ u = 18 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) :=
  one_correlated24_rows p u t r q a b c e z hpLo hpHi ha hb hc he hu hU ht hT hr hR hq hz hzLo

example
    (p v k n u : Nat) (hp : p = 7 ∨ p = 8)
    (hvLo : p ≤ v + 7) (hvHi : v ≤ p + 4)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + p + k) (hUpper : u ≤ 9) :
    (p = 7 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 10 ∨ v = 11) ∧
    (p = 8 → v = 1 ∨ v = 10) :=
  one_low25_ports p v k n u hp hvLo hvHi hk hn hHigh hu hUpper

#print axioms one_future24_filter
#print axioms one_correlated24_rows
#print axioms one_low25_ports
end P196.Research.SeventeenOneColumn24
