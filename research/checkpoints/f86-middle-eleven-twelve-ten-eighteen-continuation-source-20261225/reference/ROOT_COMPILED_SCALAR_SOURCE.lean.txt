import Lean.Elab.Tactic.Omega

namespace P196.Research.Mirror23

theorem same_predecessor_lower_bound
    (a h ah p : Nat)
    (hh : h ≤ 1) (hah : ah ≤ 1)
    (hp : p = (a + h) % 10 + (3 + 9 * h + ah) % 10) :
    2 ≤ p := by
  have hc : h = 0 ∨ h = 1 := by omega
  rcases hc with hc | hc <;> subst h <;> omega

theorem fifteen_successor_forces_eighteen
    (p u v w q a b c : Nat)
    (hpLow : 2 ≤ p) (hpHigh : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : 1 = (u + a) / 10)
    (hvHigh : 0 = (v + b) / 10)
    (hwHigh : 0 = (w + c) / 10)
    (hv : v = u % 10 + (u + a) % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hq : q = w % 10 + (w + c) % 10) : q = 18 := by
  have hp : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
      p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst p a b c <;> omega

theorem fifteen_future_forbids_eighteen
    (q ah bh ch b21 b22 b23 c21 c22 : Nat)
    (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (hb21 : b21 = 4) (hb22 : b22 = 7)
    (hb23 : b23 = (q + 1) % 10 + (15 + (q + ah) / 10) % 10)
    (hc21 : c21 = (b21 + 1) % 10 +
      (b21 + (b22 + (b23 + bh) / 10) / 10) % 10)
    (hc22 : c22 = b22 % 10 + (b22 + (b23 + bh) / 10) % 10)
    (hd22 : (c22 + c21 / 10) % 10 + (c22 + ch) % 10 ≤ 9) :
    q ≠ 18 := by
  intro hq
  subst q
  have hA : ah = 0 ∨ ah = 1 := by omega
  have hB : bh = 0 ∨ bh = 1 := by omega
  have hC : ch = 0 ∨ ch = 1 := by omega
  rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst ah bh ch <;> omega

#print axioms same_predecessor_lower_bound
#print axioms fifteen_successor_forces_eighteen
#print axioms fifteen_future_forbids_eighteen

end P196.Research.Mirror23
