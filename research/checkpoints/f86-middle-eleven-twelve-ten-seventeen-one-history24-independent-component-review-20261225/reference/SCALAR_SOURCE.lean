import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenOneColumn24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem bit_cases (n : Nat) (h : n ≤ 1) : n = 0 ∨ n = 1 := by
  omega

private theorem predecessor_cases (p : Nat) (hLo : 5 ≤ p) (hHi : p ≤ 9) :
    p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by
  omega

theorem one_future24_filter
    (q e b : Nat) (hq : q ≤ 13) (he : e ≤ 1)
    (hb : b = q % 10 + 1 + (q + e) / 10) (hLower : 9 ≤ b) :
    q = 8 ∨ q = 9 := by
  omega

theorem one_correlated24_rows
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
    (p = 8 ∧ u = 18 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) := by
  have hpCases := predecessor_cases p hpLo hpHi
  have haCases := bit_cases a ha
  have hbCases := bit_cases b hb
  have hcCases := bit_cases c hc
  rcases hpCases with hpCases | hpCases | hpCases | hpCases | hpCases <;>
    rcases haCases with haCases | haCases <;>
    rcases hbCases with hbCases | hbCases <;>
    rcases hcCases with hcCases | hcCases <;>
    subst p a b c <;> subst u t r q z <;> omega

theorem one_low25_ports
    (p v k n u : Nat) (hp : p = 7 ∨ p = 8)
    (hvLo : p ≤ v + 7) (hvHi : v ≤ p + 4)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + p + k) (hUpper : u ≤ 9) :
    (p = 7 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 10 ∨ v = 11) ∧
    (p = 8 → v = 1 ∨ v = 10) := by
  by_cases hv : v < 10
  · rw [Nat.mod_eq_of_lt hv] at hu
    rcases hp with hp | hp <;> subst p <;> omega
  · have hvLo10 : 10 ≤ v := by omega
    have hvHi12 : v ≤ 12 := by
      rcases hp with hp | hp <;> omega
    have hvCases : v = 10 ∨ v = 11 ∨ v = 12 := by omega
    rcases hp with hp | hp <;>
      rcases hvCases with hvCases | hvCases | hvCases <;>
      subst p v <;> omega

#print axioms one_future24_filter
#print axioms one_correlated24_rows
#print axioms one_low25_ports
end P196.Research.SeventeenOneColumn24
