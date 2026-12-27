import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenColumn24
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem same_ancestor24_bounds
    (p z e f v : Nat) (hpLo : 4 ≤ p) (hpHi : p ≤ 9)
    (he : e ≤ 1) (hf : f ≤ 1)
    (hv : v = (z + e) % 10 + (p - 3 + 9 * e + f) % 10) :
    p ≤ v + 4 ∧ v ≤ p + 7 := by
  have hz : (z + e) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hE with hE | hE <;> rcases hF with hF | hF <;>
    subst e f <;> omega

theorem same_ancestor24_output_bounds
    (p v k n u : Nat) (hpLo : 5 ≤ p) (hpHi : p ≤ 8)
    (hvLo : p ≤ v + 4) (hvHi : v ≤ p + 7)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + (p + k) % 10) :
    p + 1 ≤ u ∧ u ≤ p + 10 := by
  have hSmall : p + k < 10 := by
    have hSum : p + k ≤ 8 + 1 := Nat.add_le_add hpHi hk
    omega
  rw [Nat.mod_eq_of_lt hSmall] at hu
  have hVL : 1 ≤ v := by omega
  have hVH : v ≤ 15 := by omega
  omega

theorem forward_upper_fourteen_impossible
    (u t r a b c : Nat) (hu : u ≤ 14)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10) : False := by
  have hU : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU | hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r <;> omega

theorem forward_low_low_high
    (u t r q a b c : Nat) (hu : 6 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
  have hU : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

theorem forward_low_high_low
    (u t r q a b c : Nat) (hu : 6 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 0 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    q = 0 ∨ q = 1 ∨ (14 ≤ q ∧ q ≤ 18) := by
  have hU : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

theorem forward_low_high_high
    (u t r q a b c : Nat) (hu : 7 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    2 ≤ q ∧ q ≤ 17 := by
  have hU : u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

theorem forward_low_low_low
    (u t r q a b c : Nat) (hu : 8 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 0 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 18 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hU : u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

theorem future_twelve_lower_three_impossible
    (b c23 c24 e f : Nat)
    (hbLo : 3 ≤ b) (hbHi : b ≤ 18) (he : e ≤ 1) (hf : f ≤ 1)
    (hc23 : c23 = 12 % 10 + (12 + (b + e) / 10) % 10)
    (hc24 : c24 = (b + 1) % 10 + (b + e) % 10)
    (hd23 : (c23 + 1) % 10 + (c23 + (c24 + f) / 10) % 10 ≤ 9)
    (hd24 : (c24 + (c23 + 1) / 10) % 10 + (c24 + f) % 10 ≤ 9) :
    False := by
  have hB : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hB with hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    subst b e f <;> subst c23 c24 <;> omega

theorem future_three_nine_impossible
    (d e f b c : Nat) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : b = 9 + (3 + (9 + d) / 10) % 10)
    (hc : c = (b + 1) % 10 + (b + e) % 10)
    (hsmall : c % 10 + (c + f) % 10 ≤ 9) : False := by
  have hD : d = 0 ∨ d = 1 := by omega
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hD with hD | hD <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    subst d e f <;> subst b c <;> omega

theorem future_eighteen_eighteen_impossible
    (d e f b c23 c24 : Nat) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : b = (18 + 1) % 10 + (18 + (18 + d) / 10) % 10)
    (hc23 : c23 = 17 % 10 + (17 + (b + e) / 10) % 10)
    (hc24 : c24 = (b + 1) % 10 + (b + e) % 10)
    (hsmall : (c23 + 1) % 10 +
      (c23 + (c24 + f) / 10) % 10 ≤ 9) : False := by
  have hD : d = 0 ∨ d = 1 := by omega
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hD with hD | hD <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    subst d e f <;> subst b c23 c24 <;> omega

#print axioms same_ancestor24_bounds
#print axioms same_ancestor24_output_bounds
#print axioms forward_upper_fourteen_impossible
#print axioms forward_low_low_high
#print axioms forward_low_high_low
#print axioms forward_low_high_high
#print axioms forward_low_low_low
#print axioms future_twelve_lower_three_impossible
#print axioms future_three_nine_impossible
#print axioms future_eighteen_eighteen_impossible
end P196.Research.SeventeenColumn24
