import Init.Omega

namespace UniformSixRelaxationProbe.PredecessorPortInversion
set_option autoImplicit false

/-- The observed even equation gives the predecessor digit d; the
actual low quotient determines its coefficient, including the 9 exception. -/
theorem even_port_value (v k h l d : Nat)
    (hv : v < 19) (hk : k < 2) (hh : h < 2)
    (hl : l = (v+k)/10) (hd : d = (v+h)%10) :
    v = if (d+10-h)%10 = 9 then 9 else (d+10-h)%10 + 10*l := by
  have hs : (d+10-h)%10 = v%10 := by omega
  rw [hs]
  by_cases h9 : v%10 = 9
  · simp only [h9, if_pos]
    omega
  · simp only [if_neg h9]
    have hr : v%10 ≤ 8 := by omega
    have hq : (v+k)/10 = v/10 := by omega
    omega

/-- The odd update has one ordinary residue class and one exceptional
coefficient 9. For fixed output y and ports l,h, each branch has at
most one pair (v,k). -/
theorem odd_port_cases (v k h l y : Nat)
    (hv : v < 19) (hk : k < 2) (hh : h < 2)
    (hl : l = (v+k)/10)
    (hy : y = (v+k)%10 + (v+h)%10) :
    (∃ s : Nat, s ≤ 8 ∧ v = s+10*l ∧ y = 2*s+k+h) ∨
    (v = 9 ∧ k = l ∧ y+9*(k+h) = 18) := by
  by_cases h9 : v = 9
  · right
    have hk01 : k = 0 ∨ k = 1 := by omega
    have hh01 : h = 0 ∨ h = 1 := by omega
    rcases hk01 with hk0|hk1 <;> rcases hh01 with hh0|hh1 <;> omega
  · left
    have hs : v%10 ≤ 8 := by omega
    have hq : (v+k)/10 = v/10 := by omega
    have hm0 : (v+k)%10 = v%10+k := by omega
    have hm1 : (v+h)%10 = v%10+h := by omega
    exact ⟨v%10, hs, by omega, by omega⟩

#print axioms even_port_value
#print axioms odd_port_cases
end UniformSixRelaxationProbe.PredecessorPortInversion
