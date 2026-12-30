import P196.Boundaries.Seam76.EarlyAncestry.PhaseThreeEntry

namespace N76FlexibleCaps.PhaseTwoEntryLimit
set_option Elab.async false

private theorem final_zero_two (c k : Nat) (hc : c≤18) (hk : k≤1)
    (hz : (c+k)%10=0) (hb : (c+k)/10+(c+1)%10=2) :
    c=10 ∧ k=0 := by
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl <;> omega

/-- The three actual right-window equations force the terminal source
coefficients2,9,10. No quotient or carry is an independent variable. -/
theorem phase2_tail_scalar (a b c l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hl : l≤1)
    (h1 : (b+(a+l)/10)%10+(a+(b+(c+1)/10)/10)%10=12)
    (h2 : (c+(b+(a+l)/10)/10)%10+(b+(c+1)/10)%10=0)
    (h3 : (c+(b+(a+l)/10)/10)/10+(c+1)%10=2) :
    a=2 ∧ b=9 ∧ c=10 := by
  let k := (b+(a+l)/10)/10
  have hk : k≤1 := by dsimp [k]; omega
  have hz : (c+k)%10=0 := by change (c+k)%10+_=0 at h2; omega
  obtain ⟨hc10,hk0⟩ := final_zero_two c k hc hk hz h3
  subst c
  have hbm : (b+1)%10=0 := by simpa only [show (10+1)/10=1 from rfl] using
    (show (b+(10+1)/10)%10=0 by omega)
  have hb9 : b=9 := by omega
  subst b
  have halow : (a+l)/10=0 := by
    change (9+(a+l)/10)/10=0 at hk0
    omega
  have ha2 : a=2 := by
    simp only [halow] at h1
    omega
  exact ⟨ha2,rfl,rfl⟩

#print axioms phase2_tail_scalar
end N76FlexibleCaps.PhaseTwoEntryLimit
