import P196.UniformCapGluing.RightPrefixThreeSmallReflection
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem check009_q00 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 0 e beta = true := by
  decide +kernel

private theorem check009_q01 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 1 e beta = true := by
  decide +kernel

private theorem check009_q02 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 2 e beta = true := by
  decide +kernel

private theorem check009_q03 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 3 e beta = true := by
  decide +kernel

private theorem check009_q04 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 4 e beta = true := by
  decide +kernel

private theorem check009_q05 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 5 e beta = true := by
  decide +kernel

private theorem check009_q06 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 6 e beta = true := by
  decide +kernel

private theorem check009_q07 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 7 e beta = true := by
  decide +kernel

private theorem check009_q08 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 8 e beta = true := by
  decide +kernel

private theorem check009_q09 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 9 e beta = true := by
  decide +kernel

private theorem check009_q10 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 10 e beta = true := by
  decide +kernel

private theorem check009_q11 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 11 e beta = true := by
  decide +kernel

private theorem check009_q12 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 12 e beta = true := by
  decide +kernel

private theorem check009_q13 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 13 e beta = true := by
  decide +kernel

private theorem check009_q14 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 14 e beta = true := by
  decide +kernel

private theorem check009_q15 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 15 e beta = true := by
  decide +kernel

private theorem check009_q16 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 16 e beta = true := by
  decide +kernel

private theorem check009_q17 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 17 e beta = true := by
  decide +kernel

private theorem check009_q18 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b 18 e beta = true := by
  decide +kernel

/-- Exact exhaustion of all19 q values; every original port is retained. -/
theorem check009 : KindChecked (kinds.getD 9 default) := by
  have h : ∀ (q : Fin 19) (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      smallKindStepB (kinds.getD 9 default) a b q e beta = true :=
    (Fin.cases check009_q00 (Fin.cases check009_q01 (Fin.cases check009_q02 (Fin.cases check009_q03 (Fin.cases check009_q04 (Fin.cases check009_q05 (Fin.cases check009_q06 (Fin.cases check009_q07 (Fin.cases check009_q08 (Fin.cases check009_q09 (Fin.cases check009_q10 (Fin.cases check009_q11 (Fin.cases check009_q12 (Fin.cases check009_q13 (Fin.cases check009_q14 (Fin.cases check009_q15 (Fin.cases check009_q16 (Fin.cases check009_q17 (Fin.cases check009_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))
  intro a b q e beta
  exact (kindStep_iff_div (kinds.getD 9 default) a b q e beta).mpr
    ((smallKindStepB_eq_true_iff (kinds.getD 9 default) a b q e beta
      (by decide +kernel) (by decide +kernel) a.isLt b.isLt q.isLt).mp
      (h q a b e beta))
#print axioms check009
end N76RightPrefixThree.Table
