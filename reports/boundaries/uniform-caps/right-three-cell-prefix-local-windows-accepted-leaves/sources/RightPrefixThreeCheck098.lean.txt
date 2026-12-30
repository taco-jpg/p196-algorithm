import P196.UniformCapGluing.RightPrefixThreeRowReflection
import P196.UniformCapGluing.RightPrefixThreeMovingHead
import P196.UniformCapGluing.RightPrefixThreeCheck098A05
import P196.UniformCapGluing.RightPrefixThreeCheck098A14
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original full KindChecked; impossible heads are discharged by the proved raw guard. -/
theorem check098 : KindChecked (kinds.getD 98 default) := by
  intro a b q e beta
  have hsmall : smallKindStepB (kinds.getD 98 default) a b q e beta = true := by
    by_cases hn : arithmeticStep3 true true 14 a b q e beta = none
    · have hn' : arithmeticStep3 (kinds.getD 98 default).high
          (kinds.getD 98 default).moving (kinds.getD 98 default).value
          a b q e beta = none := hn
      simp only [smallKindStepB, hn']
    · have hh := moving_raw_head true 14 a b q e beta
        (by decide +kernel) a.isLt b.isLt q.isLt e.isLt beta.isLt hn
      change (a.val=14 ∨ a.val+9=14 ∨ a.val=14+9) ∧ a.val≠9 at hh
      have ha : a.val=5 ∨ a.val=14 := by omega
      rcases ha with ha|ha
      · change smallKindStepB (kinds.getD 98 default) a.val b.val q.val e.val beta.val = true
        rw [ha]
        exact valid098_a05 q b e beta
      · change smallKindStepB (kinds.getD 98 default) a.val b.val q.val e.val beta.val = true
        rw [ha]
        exact valid098_a14 q b e beta
  exact (kindStep_iff_div (kinds.getD 98 default) a b q e beta).mpr
    ((smallKindStepB_eq_true_iff (kinds.getD 98 default) a b q e beta
      (by decide +kernel) (by decide +kernel) a.isLt b.isLt q.isLt).mp hsmall)
#print axioms check098
end N76RightPrefixThree.Table
