import Std

/-! Exact scalar support requested by researcher92 for three SAME nongrowth rows.
This module proves a finite arithmetic classification only.
It does not assert that any tuple is realized by a complete decimal word.
Status at handoff: complete excluded source, pending researcher92's native gate. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def emit (x incoming : Nat) : Nat := x % 10 + (x + incoming) % 10

def Allowed (z : Nat) : Prop :=
  z ∈ [0,2,3,4,5,9,11,12,13,14]

instance (z : Nat) : Decidable (Allowed z) := by
  unfold Allowed
  infer_instance

/-- The original second-column equations with all three actual high carries. -/
def ScalarData (a b c z h k j : Nat) : Prop :=
  a ≤ 18 ∧ b ≤ 18 ∧ c ≤ 18 ∧
  h ≤ 1 ∧ k ≤ 1 ∧ j ≤ 1 ∧
  (a+h)/10 = 0 ∧ b = emit a h ∧
  (b+k)/10 = 1 ∧ c = emit b k ∧
  (c+j)/10 = 1 ∧ z = emit c j ∧ Allowed z

instance (a b c z h k j : Nat) : Decidable (ScalarData a b c z h k j) := by
  unfold ScalarData
  infer_instance

/-- All twelve tuples, preserving the carry witnesses for the next column. -/
def Support (a b c z h k j : Nat) : Prop :=
  (a = 4 ∧ b = 9 ∧ c = 9 ∧ z = 9 ∧ h = 1 ∧ k = 1 ∧ j = 1) ∨
  (a = 7 ∧ b = 14 ∧ c = 9 ∧ z = 9 ∧ h = 0 ∧ k = 1 ∧ j = 1) ∨
  (a = 7 ∧ b = 15 ∧ c = 10 ∧ z = 0 ∧ h = 1 ∧ k = 0 ∧ j = 0) ∨
  (a = 7 ∧ b = 15 ∧ c = 11 ∧ z = 2 ∧ h = 1 ∧ k = 1 ∧ j = 0) ∨
  (a = 7 ∧ b = 15 ∧ c = 11 ∧ z = 3 ∧ h = 1 ∧ k = 1 ∧ j = 1) ∨
  (a = 8 ∧ b = 16 ∧ c = 12 ∧ z = 4 ∧ h = 0 ∧ k = 0 ∧ j = 0) ∨
  (a = 8 ∧ b = 16 ∧ c = 12 ∧ z = 5 ∧ h = 0 ∧ k = 0 ∧ j = 1) ∨
  (a = 8 ∧ b = 17 ∧ c = 14 ∧ z = 9 ∧ h = 1 ∧ k = 0 ∧ j = 1) ∨
  (a = 8 ∧ b = 17 ∧ c = 15 ∧ z = 11 ∧ h = 1 ∧ k = 1 ∧ j = 1) ∨
  (a = 9 ∧ b = 18 ∧ c = 16 ∧ z = 12 ∧ h = 0 ∧ k = 0 ∧ j = 0) ∨
  (a = 9 ∧ b = 18 ∧ c = 16 ∧ z = 13 ∧ h = 0 ∧ k = 0 ∧ j = 1) ∨
  (a = 9 ∧ b = 18 ∧ c = 17 ∧ z = 14 ∧ h = 0 ∧ k = 1 ∧ j = 0)

set_option synthInstance.maxSize 4096 in
instance (a b c z h k j : Nat) : Decidable (Support a b c z h k j) := by
  unfold Support
  infer_instance

/-- Only eighty scalar inputs are tested; b,c,z are computed from the same row. -/
private theorem finite_forward :
    ∀ a : Fin 10, ∀ h k j : Fin 2,
      ScalarData a.val (emit a.val h.val)
        (emit (emit a.val h.val) k.val)
        (emit (emit (emit a.val h.val) k.val) j.val) h.val k.val j.val →
      Support a.val (emit a.val h.val)
        (emit (emit a.val h.val) k.val)
        (emit (emit (emit a.val h.val) k.val) j.val) h.val k.val j.val := by
  decide +kernel

/-- Exact necessity and sufficiency for the stated scalar equations. -/
theorem scalar_support_iff (a b c z h k j : Nat) :
    ScalarData a b c z h k j ↔ Support a b c z h k j := by
  constructor
  · intro hd
    rcases hd with ⟨ha, hb, hc, hh, hk, hj, hU, hT, hR0, hR, hQ0, hQ, hZ⟩
    have ha10 : a < 10 := by omega
    subst b
    subst c
    subst z
    exact finite_forward ⟨a, ha10⟩ ⟨h, by omega⟩ ⟨k, by omega⟩ ⟨j, by omega⟩
      ⟨ha, hb, hc, hh, hk, hj, hU, rfl, hR0, rfl, hQ0, rfl, hZ⟩
  · intro hs
    rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals decide +kernel

/-- The exact output classes requested for the original outer11 continuation. -/
theorem first_coefficient_cases (a b c z h k j : Nat)
    (hd : ScalarData a b c z h k j) :
    ((z = 0 ∨ z = 2 ∨ z = 3) → a = 7) ∧
    ((z = 4 ∨ z = 5 ∨ z = 11) → a = 8) ∧
    ((z = 12 ∨ z = 13 ∨ z = 14) → a = 9) ∧
    (z = 9 → a = 4 ∨ a = 7 ∨ a = 8) := by
  have hs := (scalar_support_iff a b c z h k j).mp hd
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals decide +kernel

#print axioms scalar_support_iff
#print axioms first_coefficient_cases
end P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
