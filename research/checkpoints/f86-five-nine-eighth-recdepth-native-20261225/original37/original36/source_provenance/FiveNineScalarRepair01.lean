import Std

namespace FiveNineScalarRepair01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def labelClass (x : Nat) : Nat :=
  if x = 2 ∨ x = 7 then 1
  else if x = 9 then 2
  else if x = 10 ∨ x = 11 ∨ x = 14 ∨ x = 15 ∨ x = 16 then 3
  else if x = 12 ∨ x = 17 then 4
  else 0

def Compatible (x y : Nat) : Prop :=
  x < 19 ∧ y < 19 ∧ x % 5 ≠ 3 ∧ y % 5 ≠ 3 ∧
  (if labelClass x = 0 then True
   else if labelClass x = 1 then labelClass y = 0 ∨ labelClass y = 1
   else if labelClass x = 2 then labelClass y ≠ 1
   else if labelClass x = 3 then
     labelClass y = 0 ∨ labelClass y = 2 ∨ labelClass y = 3
   else labelClass y = 0 ∨ labelClass y = 2)

instance (x y : Nat) : Decidable (Compatible x y) := by
  unfold Compatible
  infer_instance

theorem fourteen_compatible_lower (b p : Nat)
    (hp : 14 ≤ p) (he : b + 2 = p) (hc : Compatible 14 b) :
    16 ≤ p := by
  by_cases hp16 : 16 ≤ p
  · exact hp16
  · have hb : b = 12 ∨ b = 13 := by omega
    rcases hb with rfl | rfl
    · exact False.elim ((by decide : ¬ Compatible 14 12) hc)
    · exact False.elim ((by decide : ¬ Compatible 14 13) hc)

theorem tail_support (x a b c y z w : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (x + a) / 10)
    (hT : y = x % 10 + (x + a) % 10)
    (hThigh : 1 = (y + b) / 10)
    (hR : z = (y + 1) % 10 + (y + b) % 10)
    (hRhigh : w = (z + c) / 10) :
    (w = 0 → 4 ≤ x ∧ x ≤ 7) ∧
    (w = 1 → 7 ≤ x ∧ x ≤ 9) := by
  have hx : x < 10 := by omega
  have hxa : x + a < 10 := by omega
  have hy : y = 2 * x + a := by
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxa] at hT
    omega
  have hylo : 9 ≤ y := by omega
  have hyhi : y ≤ 18 := by omega
  have hy1 : (y + 1) / 10 = 1 := by omega
  have hz : z + 20 = 2 * y + 1 + b := by omega
  constructor
  · intro hw
    omega
  · intro hw
    omega

#print axioms fourteen_compatible_lower
#print axioms tail_support
end FiveNineScalarRepair01
