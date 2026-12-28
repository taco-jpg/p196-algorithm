import P196.Foundations.LychrelDigitSums

namespace P196.Research.Return40TwelveRows50Scalars
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

-- Fresh replacement for the sole scalar interface used by the recovered
-- SAME-history wrapper. The former local draft remains unrecovered.
theorem six_next_two_rows
    (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 1)
    (hT : (t + b) / 10 = 0)
    (hR : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (hvalues : q = 3 ∨ q = 12) :
    (u = 10 ∧ t = 0 ∧ r = 1 ∧ q = 3 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (u = 11 ∧ t = 2 ∧ r = 5 ∧ q = 12 ∧ a = 0 ∧ b = 0 ∧ c = 1) := by
  have values : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 := by
    clear hb hc hT hR et er eq hvalues
    omega
  have abits : a = 0 ∨ a = 1 := by omega
  have bbits : b = 0 ∨ b = 1 := by omega
  have cbits : c = 0 ∨ c = 1 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases abits with rfl | rfl <;>
    rcases bbits with rfl | rfl <;>
    rcases cbits with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at eq <;> subst q <;>
    simp at hU hT hR hvalues ⊢

#print axioms six_next_two_rows
end P196.Research.Return40TwelveRows50Scalars
