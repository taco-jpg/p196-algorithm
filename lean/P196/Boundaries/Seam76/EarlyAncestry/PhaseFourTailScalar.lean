import P196.Boundaries.Seam76.EarlyAncestry.PhaseThreeOldTailInverse

namespace N76FlexibleCaps.PhaseFourAncestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

/-- The three actual phase4 suffix rows retain the discarded coefficient5.
Their source coefficients are forced; the last coefficient has two choices. -/
theorem phase4_tail_scalar (a b c l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hl : l≤1)
    (h1 : (b+(a+l)/10)%10+(a+(b+c/10)/10)%10=15)
    (h2 : (c+(b+(a+l)/10)/10)%10+(b+c/10)%10=6)
    (h3 : (4+(c+(b+(a+l)/10)/10)/10)+c%10=5) :
    a=9 ∧ b=5 ∧ (c=1 ∨ c=10) ∧ l=1 := by
  let u := (a+l)/10
  let v := (b+u)/10
  have hu : u≤1 := by dsimp [u]; omega
  have hv : v≤1 := by dsimp [v]; omega
  change (b+u)%10+(a+(b+c/10)/10)%10=15 at h1
  change (c+v)%10+(b+c/10)%10=6 at h2
  change (4+(c+v)/10)+c%10=5 at h3
  have hcSplit : c=1 ∨ c=10 := by
    by_cases hc9 : c≤9
    · have hcm : c%10=c := by omega
      rw [hcm] at h3
      omega
    · have hcd : c/10=1 := by omega
      have hce : (c+v)/10=1 := by omega
      rw [hce] at h3
      omega
  have hbSplit : b=5 ∨ b=14 := by
    rcases (show b≤8 ∨ b=9 ∨ 10≤b by omega) with hb8 | hb9 | hb10
    · have hv0 : v=0 := by dsimp [v]; omega
      rw [hv0] at h2
      rcases hcSplit with rfl | rfl <;> omega
    · subst b
      rcases hcSplit with rfl | rfl <;> omega
    · have hv1 : v=1 := by dsimp [v]; omega
      have hbd : b/10=1 := by omega
      have hbd1 : (b+1)/10=1 := by omega
      rw [hv1] at h2
      rcases hcSplit with rfl | rfl <;> omega
  have hb5 : b=5 := by
    rcases hbSplit with h5 | h14
    · exact h5
    · subst b
      have hbk : (14+c/10)/10=1 := by omega
      have hlb : (14+u)%10=4+u := by omega
      rw [hbk,hlb] at h1
      omega
  subst b
  have hbk : (5+c/10)/10=0 := by omega
  have hlb : (5+u)%10=5+u := by omega
  rw [hbk,hlb,Nat.add_zero] at h1
  have ham : a%10=9 := by omega
  have had : a/10=0 := by omega
  have ha9 : a=9 := by omega
  have hl1 : l=1 := by dsimp [u] at h1; omega
  exact ⟨ha9,rfl,hcSplit,hl1⟩

#print axioms phase4_tail_scalar
end N76FlexibleCaps.PhaseFourAncestry
