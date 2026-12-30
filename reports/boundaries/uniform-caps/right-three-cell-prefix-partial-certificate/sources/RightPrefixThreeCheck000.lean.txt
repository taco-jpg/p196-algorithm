import P196.UniformCapGluing.RightPrefixThreeCheck000Q00
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem check000_q01 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 1 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 1 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 1 e beta).mpr (h a b e beta)

private theorem check000_q02 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 2 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 2 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 2 e beta).mpr (h a b e beta)

private theorem check000_q03 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 3 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 3 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 3 e beta).mpr (h a b e beta)

private theorem check000_q04 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 4 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 4 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 4 e beta).mpr (h a b e beta)

private theorem check000_q05 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 5 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 5 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 5 e beta).mpr (h a b e beta)

private theorem check000_q06 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 6 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 6 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 6 e beta).mpr (h a b e beta)

private theorem check000_q07 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 7 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 7 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 7 e beta).mpr (h a b e beta)

private theorem check000_q08 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 8 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 8 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 8 e beta).mpr (h a b e beta)

private theorem check000_q09 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 9 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 9 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 9 e beta).mpr (h a b e beta)

private theorem check000_q10 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 10 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 10 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 10 e beta).mpr (h a b e beta)

private theorem check000_q11 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 11 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 11 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 11 e beta).mpr (h a b e beta)

private theorem check000_q12 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 12 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 12 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 12 e beta).mpr (h a b e beta)

private theorem check000_q13 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 13 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 13 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 13 e beta).mpr (h a b e beta)

private theorem check000_q14 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 14 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 14 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 14 e beta).mpr (h a b e beta)

private theorem check000_q15 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 15 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 15 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 15 e beta).mpr (h a b e beta)

private theorem check000_q16 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 16 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 16 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 16 e beta).mpr (h a b e beta)

private theorem check000_q17 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 17 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 17 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 17 e beta).mpr (h a b e beta)

private theorem check000_q18 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 18 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 18 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 18 e beta).mpr (h a b e beta)

/-- All19 third-coefficient slices, retaining the accepted q0 proof. -/
theorem check000 : KindChecked (kinds.getD 0 default) := by
  have h : ∀ (q : Fin 19) (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b q e beta :=
    (Fin.cases check000_q00 (Fin.cases check000_q01 (Fin.cases check000_q02 (Fin.cases check000_q03 (Fin.cases check000_q04 (Fin.cases check000_q05 (Fin.cases check000_q06 (Fin.cases check000_q07 (Fin.cases check000_q08 (Fin.cases check000_q09 (Fin.cases check000_q10 (Fin.cases check000_q11 (Fin.cases check000_q12 (Fin.cases check000_q13 (Fin.cases check000_q14 (Fin.cases check000_q15 (Fin.cases check000_q16 (Fin.cases check000_q17 (Fin.cases check000_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))
  intro a b q e beta
  exact h q a b e beta
#print axioms check000
end N76RightPrefixThree.Table
