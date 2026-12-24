import Std

/-! Exact scalar support. Physical realization is in the next module.
The lower inequality agrees with researcher10's IncomingPredecessorPrefix. -/
namespace P196.Direct196Nongrowth.OuterOneSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def Support (a b : Nat) : Prop :=
  (a = 0 ∧ 9 ≤ b ∧ b ≤ 18) ∨
  (1 ≤ a ∧ a ≤ 10 ∧ a ≤ b + 2 ∧ b ≤ 18 ∧ b ≤ a + 9)

def scalarFirst (x c : Nat) : Nat := (x + 1) % 10 + (x + c) / 10
def scalarSecond (x c u : Nat) : Nat := u + (x + c) % 10

theorem scalar_sound (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hu : u < 10) :
    Support (scalarFirst x c) (scalarSecond x c u) := by
  unfold Support scalarFirst scalarSecond
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · by_cases hsmall : x < 9
    · right
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · by_cases hnine : x = 9
      · left
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · right
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right
    by_cases hsmall : x < 9
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · by_cases hnine : x = 9
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem scalar_complete (a b : Nat) (h : Support a b) :
    ∃ x c u : Nat, x ≤ 18 ∧ c ≤ 1 ∧ u < 10 ∧
      a = scalarFirst x c ∧ b = scalarSecond x c u := by
  unfold scalarFirst scalarSecond
  rcases h with ⟨ha0, hb9, hb18⟩ | ⟨ha1, ha10, hab2, hb18, hba9⟩
  · refine ⟨9, 0, b - 9, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · by_cases haten : a = 10
    · by_cases hbelow : b < 9
      · refine ⟨18, 0, b - 8, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨18, 1, b - 9, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · have ha9 : a ≤ 9 := by omega
      by_cases hab : a ≤ b
      · refine ⟨a - 1, 1, b - a, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · by_cases haone : a = 1
        · refine ⟨9, 1, b, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        · have ha2 : 2 ≤ a := by omega
          refine ⟨a + 8, 0, b + 2 - a, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

instance supportDecidable (a b : Nat) : Decidable (Support a b) := by
  unfold Support
  infer_instance

def supportedPairs : List (Nat × Nat) :=
  (List.range 19).flatMap fun a =>
    ((List.range 19).filter fun b => decide (Support a b)).map fun b => (a,b)

theorem supportedPairs_count : supportedPairs.length = 128 := by decide

#print axioms supportedPairs_count
#print axioms scalar_sound
#print axioms scalar_complete
end P196.Direct196Nongrowth.OuterOneSupport
