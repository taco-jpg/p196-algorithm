import P196.UniformCapGluing.RightPrefixThreeSmallReflection
import P196.UniformCapGluing.RightPrefixThreeCheck100Q00To06
import P196.UniformCapGluing.RightPrefixThreeCheck100Q07To12
import P196.UniformCapGluing.RightPrefixThreeCheck100Q13To18
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact exhaustion of all19 q values; every original port is retained. -/
theorem check100 : KindChecked (kinds.getD 100 default) := by
  have h : ∀ (q : Fin 19) (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 100 default) a b q e beta = true :=
    (Fin.cases check100_q00 (Fin.cases check100_q01 (Fin.cases check100_q02 (Fin.cases check100_q03 (Fin.cases check100_q04 (Fin.cases check100_q05 (Fin.cases check100_q06 (Fin.cases check100_q07 (Fin.cases check100_q08 (Fin.cases check100_q09 (Fin.cases check100_q10 (Fin.cases check100_q11 (Fin.cases check100_q12 (Fin.cases check100_q13 (Fin.cases check100_q14 (Fin.cases check100_q15 (Fin.cases check100_q16 (Fin.cases check100_q17 (Fin.cases check100_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))
  intro a b q e beta
  exact (kindStep_iff_div (kinds.getD 100 default) a b q e beta).mpr
    ((smallKindStepB_eq_true_iff (kinds.getD 100 default) a b q e beta
      (by decide +kernel) (by decide +kernel) a.isLt b.isLt q.isLt).mp
      (h q a b e beta))
#print axioms check100
end N76RightPrefixThree.Table
