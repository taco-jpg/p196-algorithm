import P196.Boundaries.Seam76.ResetEntryLimits.PrefixCarry

namespace N76FlexibleCaps.Reset9Ancestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

private theorem ports_of_required_digit (a b l k : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hk : k ≤ 1)
    (hn : (a+l)%10=9)
    (hsum : (b+(a+l)/10)%10+(a+k)%10=3) :
    a=9 ∧ l=0 ∧ (a+k)/10=1 := by
  have hcases : (a=9 ∧ l=0) ∨ (a=8 ∧ l=1) ∨ (a=18 ∧ l=1) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
    all_goals simp_all
    all_goals omega

/-- The previously checked suffix equations force actual low inlet0 and
reverse outlet1 immediately before the four source coefficients. This
extends, rather than reproves, the imported required-low-digit9 result. -/
theorem tail_scalar_ports (a b c d l : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18)
    (hl : l ≤ 1)
    (h1 : (b+(a+l)/10)%10+(a+(b+(c+(d+1)/10)/10)/10)%10=3)
    (h2 : (c+(b+(a+l)/10)/10)%10+(b+(c+(d+1)/10)/10)%10=7)
    (h3 : (d+(c+(b+(a+l)/10)/10)/10)%10+(c+(d+1)/10)%10=7)
    (h4 : (d+(c+(b+(a+l)/10)/10)/10)/10+(d+1)%10=5) :
    a=9 ∧ l=0 ∧ (a+(b+(c+(d+1)/10)/10)/10)/10=1 := by
  have hn := Reset037Backward.tail_scalar_nine a b c d l ha hb hc hd hl h1 h2 h3 h4
  let k := (b+(c+(d+1)/10)/10)/10
  have hk : k ≤ 1 := by dsimp [k]; omega
  change (b+(a+l)/10)%10+(a+k)%10=3 at h1
  change a=9 ∧ l=0 ∧ (a+k)/10=1
  exact ports_of_required_digit a b l k ha hl hk hn h1

/-- The exact prefix that would be needed at s9 cannot have actual exit0.
Both premises concern the same bounded physical source prefix. -/
theorem nine_prefix_not_zero (P A : List Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hzero : (norm 10 P 0).2=0)
    (hprefix : ninePrefix P=A ++ [9]) :
    (norm 10 A 0).2≠0 := by
  intro hz
  have hpos := nine_prefix_positive P hP hzero
  rw [hprefix,norm_append] at hpos
  simpa [hz,norm] using hpos

#print axioms tail_scalar_ports
#print axioms nine_prefix_not_zero
end N76FlexibleCaps.Reset9Ancestry
