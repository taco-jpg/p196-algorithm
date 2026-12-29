import P196.UniformCapGluing.RightPrefixThreeSmallReflection
import P196.UniformCapGluing.RightPrefixThreeCheck103Q00To06
import P196.UniformCapGluing.RightPrefixThreeCheck103Q07To12
import P196.UniformCapGluing.RightPrefixThreeCheck103Q13To18
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact exhaustion of all19 q values; every original port is retained. -/
theorem check103 : KindChecked (kinds.getD 103 default) := by
  have h : ∀ (q : Fin 19) (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 103 default) a b q e beta = true :=
    (Fin.cases check103_q00 (Fin.cases check103_q01 (Fin.cases check103_q02 (Fin.cases check103_q03 (Fin.cases check103_q04 (Fin.cases check103_q05 (Fin.cases check103_q06 (Fin.cases check103_q07 (Fin.cases check103_q08 (Fin.cases check103_q09 (Fin.cases check103_q10 (Fin.cases check103_q11 (Fin.cases check103_q12 (Fin.cases check103_q13 (Fin.cases check103_q14 (Fin.cases check103_q15 (Fin.cases check103_q16 (Fin.cases check103_q17 (Fin.cases check103_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))
  intro a b q e beta
  exact (kindStep_iff_div (kinds.getD 103 default) a b q e beta).mpr
    ((smallKindStepB_eq_true_iff (kinds.getD 103 default) a b q e beta
      (by decide +kernel) (by decide +kernel) a.isLt b.isLt q.isLt).mp
      (h q a b e beta))
#print axioms check103
end N76RightPrefixThree.Table
