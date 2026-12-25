import P196.UniformCapGluing.RightPrefixThreeSmallReflection
import P196.UniformCapGluing.RightPrefixThreeCheck102Q00To06
import P196.UniformCapGluing.RightPrefixThreeCheck102Q07To12
import P196.UniformCapGluing.RightPrefixThreeCheck102Q13To18
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact exhaustion of all19 q values; every original port is retained. -/
theorem check102 : KindChecked (kinds.getD 102 default) := by
  have h : ∀ (q : Fin 19) (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 102 default) a b q e beta = true :=
    (Fin.cases check102_q00 (Fin.cases check102_q01 (Fin.cases check102_q02 (Fin.cases check102_q03 (Fin.cases check102_q04 (Fin.cases check102_q05 (Fin.cases check102_q06 (Fin.cases check102_q07 (Fin.cases check102_q08 (Fin.cases check102_q09 (Fin.cases check102_q10 (Fin.cases check102_q11 (Fin.cases check102_q12 (Fin.cases check102_q13 (Fin.cases check102_q14 (Fin.cases check102_q15 (Fin.cases check102_q16 (Fin.cases check102_q17 (Fin.cases check102_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))
  intro a b q e beta
  exact (kindStep_iff_div (kinds.getD 102 default) a b q e beta).mpr
    ((smallKindStepB_eq_true_iff (kinds.getD 102 default) a b q e beta
      (by decide +kernel) (by decide +kernel) a.isLt b.isLt q.isLt).mp
      (h q a b e beta))
#print axioms check102
end N76RightPrefixThree.Table
