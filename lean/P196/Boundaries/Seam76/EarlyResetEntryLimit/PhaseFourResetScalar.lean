import P196.Boundaries.Seam76.EarlyAncestry.OriginalPhaseFive

namespace N76FlexibleCaps.EarlyRepairLimits
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

/-- The actual phase4 suffix rows11,0,2,5 force the source coefficient
immediately before them to1, bounding the preceding retained output. -/
theorem phase4_reset_tail_scalar (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (h1 : (b+(a+l)/10)%10+(a+(b+(c+d/10)/10)/10)%10=11)
    (h2 : (c+(b+(a+l)/10)/10)%10+(b+(c+d/10)/10)%10=0)
    (h3 : (d+(c+(b+(a+l)/10)/10)/10)%10+(c+d/10)%10=2)
    (h4 : (4+(d+(c+(b+(a+l)/10)/10)/10)/10)+d%10=5) :
    a=1 ∧ b=9 ∧ c=10 ∧ (d=1 ∨ d=10) := by
  let u := (a+l)/10
  let v := (b+u)/10
  let w := (c+v)/10
  have hu : u≤1 := by dsimp [u]; omega
  have hv : v≤1 := by dsimp [v]; omega
  have hw : w≤1 := by dsimp [w]; omega
  change (b+u)%10+(a+(b+(c+d/10)/10)/10)%10=11 at h1
  change (c+v)%10+(b+(c+d/10)/10)%10=0 at h2
  change (d+w)%10+(c+d/10)%10=2 at h3
  change (4+(d+w)/10)+d%10=5 at h4
  have hdChoice : d=1 ∨ d=10 := by
    by_cases hd9 : d≤9
    · have hdm : d%10=d := by omega
      rw [hdm] at h4
      omega
    · have hdd : d/10=1 := by omega
      have hde : (d+w)/10=1 := by omega
      rw [hde] at h4
      omega
  have hcZero : (c+v)%10=0 := by omega
  have hcChoice : c=0 ∨ c=9 ∨ c=10 := by omega
  have hc10 : c=10 := by
    rcases hcChoice with rfl | rfl | h10
    · have hw0 : w=0 := by dsimp [w]; omega
      rw [hw0] at h3
      rcases hdChoice with rfl | rfl <;> omega
    · have hv1 : v=1 := by omega
      have hw1 : w=1 := by dsimp [w]; omega
      rw [hw1] at h3
      rcases hdChoice with rfl | rfl <;> omega
    · exact h10
  subst c
  have hv0 : v=0 := by omega
  have hkc : (10+d/10)/10=1 := by omega
  rw [hkc,hv0] at h2
  have hb9 : b=9 := by omega
  subst b
  have hu0 : u=0 := by dsimp [v] at hv0; omega
  rw [hkc,hu0] at h1
  have ha1 : a=1 := by dsimp [u] at hu0; omega
  exact ⟨ha1,rfl,rfl,hdChoice⟩

#print axioms phase4_reset_tail_scalar
end N76FlexibleCaps.EarlyRepairLimits
