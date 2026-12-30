import SeventeenColumn24Scalar

open P196.Research.SeventeenColumn24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

example
    (p z e f v : Nat) (hpLo : 4 ≤ p) (hpHi : p ≤ 9)
    (he : e ≤ 1) (hf : f ≤ 1)
    (hv : v = (z + e) % 10 + (p - 3 + 9 * e + f) % 10) :
    p ≤ v + 4 ∧ v ≤ p + 7 :=
  same_ancestor24_bounds p z e f v hpLo hpHi he hf hv

#print axioms same_ancestor24_bounds

example
    (p v k n u : Nat) (hpLo : 5 ≤ p) (hpHi : p ≤ 8)
    (hvLo : p ≤ v + 4) (hvHi : v ≤ p + 7)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + (p + k) % 10) :
    p + 1 ≤ u ∧ u ≤ p + 10 :=
  same_ancestor24_output_bounds p v k n u hpLo hpHi hvLo hvHi hk hn hHigh hu

#print axioms same_ancestor24_output_bounds

example
    (u t r a b c : Nat) (hu : u ≤ 14)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10) : False :=
  forward_upper_fourteen_impossible u t r a b c hu ha hb hc hU ht hT hr hR

#print axioms forward_upper_fourteen_impossible

example
    (u t r q a b c : Nat) (hu : 6 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 :=
  forward_low_low_high u t r q a b c hu ha hb hc hU ht hT hr hR hq

#print axioms forward_low_low_high

example
    (u t r q a b c : Nat) (hu : 6 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 0 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    q = 0 ∨ q = 1 ∨ (14 ≤ q ∧ q ≤ 18) :=
  forward_low_high_low u t r q a b c hu ha hb hc hU ht hT hr hR hq

#print axioms forward_low_high_low

example
    (u t r q a b c : Nat) (hu : 7 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    2 ≤ q ∧ q ≤ 17 :=
  forward_low_high_high u t r q a b c hu ha hb hc hU ht hT hr hR hq

#print axioms forward_low_high_high

example
    (u t r q a b c : Nat) (hu : 8 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 0 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 18 ∧ a = 0 ∧ b = 0 ∧ c = 0 :=
  forward_low_low_low u t r q a b c hu ha hb hc hU ht hT hr hR hq

#print axioms forward_low_low_low

example
    (b c23 c24 e f : Nat)
    (hbLo : 3 ≤ b) (hbHi : b ≤ 18) (he : e ≤ 1) (hf : f ≤ 1)
    (hc23 : c23 = 12 % 10 + (12 + (b + e) / 10) % 10)
    (hc24 : c24 = (b + 1) % 10 + (b + e) % 10)
    (hd23 : (c23 + 1) % 10 + (c23 + (c24 + f) / 10) % 10 ≤ 9)
    (hd24 : (c24 + (c23 + 1) / 10) % 10 + (c24 + f) % 10 ≤ 9) :
    False :=
  future_twelve_lower_three_impossible b c23 c24 e f hbLo hbHi he hf hc23 hc24 hd23 hd24

#print axioms future_twelve_lower_three_impossible

example
    (d e f b c : Nat) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : b = 9 + (3 + (9 + d) / 10) % 10)
    (hc : c = (b + 1) % 10 + (b + e) % 10)
    (hsmall : c % 10 + (c + f) % 10 ≤ 9) : False :=
  future_three_nine_impossible d e f b c hd he hf hb hc hsmall

#print axioms future_three_nine_impossible

example
    (d e f b c23 c24 : Nat) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : b = (18 + 1) % 10 + (18 + (18 + d) / 10) % 10)
    (hc23 : c23 = 17 % 10 + (17 + (b + e) / 10) % 10)
    (hc24 : c24 = (b + 1) % 10 + (b + e) % 10)
    (hsmall : (c23 + 1) % 10 +
      (c23 + (c24 + f) / 10) % 10 ≤ 9) : False :=
  future_eighteen_eighteen_impossible d e f b c23 c24 hd he hf hb hc23 hc24 hsmall

#print axioms future_eighteen_eighteen_impossible
