import Std

/-! Local exact carry arithmetic for the selected Opp9 contact. The physical
finite family and true-center adapter are stated and proved separately in
the accompanying paper; strict Lean replay is pending. -/
namespace Opp9DelayedPulseContact

def carry (q c : Nat) : Nat := (q + c) / 10
def emit (q c : Nat) : Nat := (q + c) % 10

theorem strict_low_reset (q c : Nat) (hq : q ≤ 8) (hc : c ≤ 1) :
    carry q c = 0 := by
  unfold carry
  omega

theorem strict_high_reset (q c : Nat) (hq : 10 ≤ q)
    (hq' : q ≤ 18) (hc : c ≤ 1) :
    carry q c = 1 := by
  unfold carry
  omega

theorem nine_through (c : Nat) (hc : c ≤ 1) :
    carry 9 c = c ∧ emit 9 c = 9 - 9*c := by
  have h : c = 0 ∨ c = 1 := by omega
  rcases h with h | h <;> subst c <;> decide

theorem opposite_nine_output (a b : Nat) (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a+b=1) :
    emit 9 a + emit 9 b = 9 := by
  have h₁ := nine_through a ha
  have h₂ := nine_through b hb
  omega

theorem first_contact :
    carry 14 1 = 1 ∧ carry 3 1 = 0 ∧
    emit 9 1 + emit 14 0 = 4 ∧
    emit 3 1 + emit 9 0 = 13 := by decide

theorem flat_rebirth :
    carry 4 0 = 0 ∧ carry 13 0 = 1 ∧
    emit 4 0 + emit 4 1 = 9 ∧
    emit 13 0 + emit 13 0 = 6 := by decide

-- The old raw5 immediately before raw4 has both incoming bits0, so it
-- becomes the new strict10.
theorem left_rebirth_tip :
    emit 5 0 + emit 5 0 = 10 := by decide

theorem recontact :
    emit 9 1 + emit 10 0 = 0 ∧
    emit 6 1 + emit 9 0 = 16 := by decide

theorem final_flat_contact :
    emit 0 1 + emit 0 1 = 2 ∧
    emit 16 0 + emit 16 1 = 13 ∧
    emit 2 0 + emit 2 1 = 5 ∧
    emit 13 0 + emit 13 1 = 7 := by decide

#print axioms strict_low_reset
#print axioms strict_high_reset
#print axioms nine_through
#print axioms opposite_nine_output
#print axioms first_contact
#print axioms flat_rebirth
#print axioms left_rebirth_tip
#print axioms recontact
#print axioms final_flat_contact

end Opp9DelayedPulseContact
