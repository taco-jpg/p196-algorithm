import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

namespace P196.Research.MirrorEighteen

theorem eighteen_future_exclusions_scalar
    (q a b c x y : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = (q + 1) % 10 + (18 + (q + a) / 10) % 10)
    (hy : y = (x + 1) % 10 + (x + b) % 10)
    (hd : y % 10 + (y + c) % 10 ≤ 9) :
    q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 8 ∧ q ≠ 12 ∧ q ≠ 13 ∧
      (q = 9 → a = 1) := by
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hq
  all_goals subst q
  all_goals
    rcases hA with hA | hA <;>
      rcases hB with hB | hB <;>
      rcases hC with hC | hC <;>
      subst a b c <;> subst x y <;> simp_all

theorem eighteen_successor_scalar
    (p u v w q a b c : Nat)
    (hpLow : 2 ≤ p) (hpHigh : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : 1 = (u + a) / 10)
    (hvHigh : 1 = (v + b) / 10)
    (hwHigh : 1 = (w + c) / 10)
    (hv : v = u % 10 + (u + a) % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hq : q = w % 10 + (w + c) % 10)
    (h3 : q ≠ 3) (h4 : q ≠ 4) (h8 : q ≠ 8)
    (h12 : q ≠ 12) (h13 : q ≠ 13) :
    ((p = 7 ∧ u = 17) ∨ (p = 8 ∧ u = 18)) ∧
    ((p = 7 ∧ u = 17 ∧ v = 14 ∧ w = 9 ∧ q = 9 ∧
      a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 7 ∧ u = 17 ∧ v = 14 ∧ w = 10 ∧ q = 0 ∧
      a = 0 ∧ b = 1 ∧ c = 0) ∨
    (p = 7 ∧ u = 17 ∧ v = 14 ∧ w = 10 ∧ q = 1 ∧
      a = 0 ∧ b = 1 ∧ c = 1) ∨
    (p = 7 ∧ u = 17 ∧ v = 15 ∧ w = 11 ∧ q = 2 ∧
      a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 7 ∧ u = 17 ∧ v = 15 ∧ w = 12 ∧ q = 5 ∧
      a = 1 ∧ b = 1 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ v = 16 ∧ w = 13 ∧ q = 6 ∧
      a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 8 ∧ u = 18 ∧ v = 16 ∧ w = 13 ∧ q = 7 ∧
      a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ v = 16 ∧ w = 14 ∧ q = 9 ∧
      a = 0 ∧ b = 1 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ v = 17 ∧ w = 15 ∧ q = 10 ∧
      a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 8 ∧ u = 18 ∧ v = 17 ∧ w = 15 ∧ q = 11 ∧
      a = 1 ∧ b = 0 ∧ c = 1)) := by
  have hp : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
      p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst p a b c <;> subst u v w q <;> simp_all

theorem eighteen_ancestor24_scalar
    (p z e f k n v u : Nat)
    (hp : p = 7 ∨ p = 8)
    (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 1) (hn : n ≤ 1)
    (hv : v = (z + e) % 10 + (p - 3 + 9 * e + f) % 10)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + (p + k) % 10) :
    p ≤ v + 4 ∧ v ≤ p + 7 ∧ p + 1 ≤ u ∧ u ≤ p + 10 := by
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  have hK : k = 0 ∨ k = 1 := by omega
  have hN : n = 0 ∨ n = 1 := by omega
  rcases hp with hp | hp <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    rcases hK with hK | hK <;>
    rcases hN with hN | hN <;>
    subst p e f k n <;> subst v u <;> omega

#print axioms eighteen_future_exclusions_scalar
#print axioms eighteen_successor_scalar
#print axioms eighteen_ancestor24_scalar

end P196.Research.MirrorEighteen
