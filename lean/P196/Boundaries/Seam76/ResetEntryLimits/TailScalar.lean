import P196.Boundaries.Seam76.AdjustableEntry.PhaseSixAdjustable

namespace N76FlexibleCaps.Reset037Backward
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact phase6 right-window arithmetic excludes the target suffix0377.
The variables are four bounded source coefficients, the actual incoming
low carry, and the actual preceding high digit. -/
theorem tail_scalar_nine (a b c d l : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18)
    (hl : l ≤ 1)
    (h1 : (b+(a+l)/10)%10+(a+(b+(c+(d+1)/10)/10)/10)%10=3)
    (h2 : (c+(b+(a+l)/10)/10)%10+(b+(c+(d+1)/10)/10)%10=7)
    (h3 : (d+(c+(b+(a+l)/10)/10)/10)%10+(c+(d+1)/10)%10=7)
    (h4 : (d+(c+(b+(a+l)/10)/10)/10)/10+(d+1)%10=5) :
    (a+l)%10=9 := by
  generalize ela : (a+l)/10=la at *
  generalize elb : (b+la)/10=lb at *
  generalize elc : (c+lb)/10=lc at *
  generalize eld : (d+lc)/10=ld at *
  generalize ehd : (d+1)/10=hd0 at *
  generalize ehc : (c+hd0)/10=hc0 at *
  generalize ehb : (b+hc0)/10=hb0 at *
  generalize eha : (a+hb0)/10=ha0 at *
  have bla : la≤1 := by omega
  have blb : lb≤1 := by omega
  have blc : lc≤1 := by omega
  have bld : ld≤1 := by omega
  have bhd : hd0≤1 := by omega
  have bhc : hc0≤1 := by omega
  have bhb : hb0≤1 := by omega
  have bha : ha0≤1 := by omega
  have hdcase : d=4 ∨ d=13 := by omega
  rcases hdcase with rfl | rfl
  all_goals
    have hccase : c=3 ∨ c=12 := by
      rcases (show lc=0 ∨ lc=1 by omega) with he | he <;> omega
    rcases hccase with rfl | rfl
    all_goals
      have hbcase : b=4 ∨ b=13 := by
        rcases (show lb=0 ∨ lb=1 by omega) with he | he <;> omega
      rcases hbcase with rfl | rfl
      all_goals
        rcases (show ha0=0 ∨ ha0=1 by omega) with he | he <;> omega

theorem tail_scalar_impossible (a b c d l h : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18)
    (hl : l ≤ 1) (hh : h < 10)
    (h0 : (a+l)%10+h≤8)
    (h1 : (b+(a+l)/10)%10+(a+(b+(c+(d+1)/10)/10)/10)%10=3)
    (h2 : (c+(b+(a+l)/10)/10)%10+(b+(c+(d+1)/10)/10)%10=7)
    (h3 : (d+(c+(b+(a+l)/10)/10)/10)%10+(c+(d+1)/10)%10=7)
    (h4 : (d+(c+(b+(a+l)/10)/10)/10)/10+(d+1)%10=5) : False := by
  have hn := tail_scalar_nine a b c d l ha hb hc hd hl h1 h2 h3 h4
  omega

#print axioms tail_scalar_nine
#print axioms tail_scalar_impossible
end N76FlexibleCaps.Reset037Backward
